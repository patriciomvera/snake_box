import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s40897 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1648378493627318318) (lf 130851279847436) (lf 57349)) (node (lf 1253401) (lf 3309933) (lf 1062963873080770640) (lf 1253401)) (node (lf 9002857885867424759956) (lf 7895981161854204739600) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 130855843971214) (lf 7084369473998944649260) (lf 130855843971214) (lf 130855843971214))) (node (node (lf 1122313) (lf 16443547829) (lf 8707800032884510294036) (lf 1122313)) (node (lf 125906229502117) (lf 918817891968114712) (lf 1153056760912593012) (lf 125906229502117)) (node (lf 1564851) (lf 6641602569237720039448) (lf 1564851) (lf 1564851)) (node (lf 65426780905495) (lf 8855337975369133785142) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 112710479093893) (lf 3547567) (lf 13289062470) (lf 112710479093893)) (node (lf 3020251147) (lf 1008893184392585246) (lf 3020251147) (lf 3020251147)) (node (lf 1728707) (lf 900814493943660588) (lf 1728707) (lf 1728707)) (node (lf 12986944728738600517712) (lf 1441947) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 12013707411) (lf 3506487) (lf 1107982276363206692) (lf 12013707411)) (node (lf 7010555477762724118670) (lf 1080969474624847936) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128106595147913) (lf 7084369466302363254814) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 118756383326216) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 1597579) (lf 1974385) (lf 972874285931233292) (lf 1597579)) (node (lf 119309428007049) (lf 3424633) (lf 1044943977549987910) (lf 119309428007049)) (node (lf 105015777091751) (lf 7527091316375616405520) (lf 105015777091751) (lf 105015777091751)) (node (lf 12396716473473078722576) (lf 8855401020266358947884) (lf 12396716473473078722576) (lf 12396716473473078722576))) (node (node (lf 92919001325703) (lf 1112522164304265398) (lf 135249997512726) (lf 92919001325703)) (node (lf 127005338443943) (lf 107214464581684) (lf 127005338443943) (lf 127005338443943)) (node (lf 12685058205) (lf 7527082313574408159256) (lf 12685058205) (lf 12685058205)) (node (lf 1108004270019068102) (lf 8855446067257749012544) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 25840603750407) (lf 3522833) (lf 17181474884) (lf 25840603750407)) (node (lf 59926403915789) (lf 1080956280485314600) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630279) (lf 918833290499686452) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 16375832692) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10537345173) (lf 3195205) (lf 7969885242734605287460) (lf 10537345173)) (node (lf 106114751766697) (lf 1008923975214694486) (lf 106114751766697) (lf 106114751766697)) (node (lf 8560262142083443753096) (lf 8855355976573503766558) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789388457) (lf 972874285662797832) (lf 132506789388457) (lf 132506789388457)))) (node (node (node (lf 10000343173) (lf 141303419363505) (lf 130851414065166) (lf 10000343173)) (node (lf 103364630364300) (lf 756694357259911184) (lf 8560262135479863541828) (lf 103364630364300)) (node (lf 106115288719541) (lf 8855446040869469945872) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709085524113) (lf 8265042160611307880494) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 1006739467) (lf 140753864851644) (lf 108862657576996) (lf 1006739467)) (node (lf 57727112224777) (lf 117660831678550) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819292335) (lf 8855337958876459368472) (lf 12819292335) (lf 12819292335)) (node (lf 15101272279) (lf 882790748243132424) (lf 15101272279) (lf 15101272279))) (node (node (lf 10671480967) (lf 3440927) (lf 135254426697816) (lf 10671480967)) (node (lf 130304812884133) (lf 900827139535339566) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120453701) (lf 963880281889751112) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852597349) (lf 107764488822852) (lf 7852597349) (lf 7852597349))) (node (node (lf 47832447000599) (lf 3457357) (lf 936849888703545382) (lf 47832447000599)) (node (lf 1466419) (lf 8264825971336519286800) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947140) (lf 8855220874082240544808) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 1153029265873731592) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 2617368583) (lf 1990771) (lf 1153040261392826382) (lf 2617368583)) (node (lf 1351843) (lf 1080971122617221136) (lf 8560262142076933308496) (lf 1351843)) (node (lf 516157) (lf 6715326495137909162008) (lf 516157) (lf 516157)) (node (lf 16443400341) (lf 8855301945472603127860) (lf 16443400341) (lf 16443400341))) (node (node (lf 42334217674757) (lf 17248952545) (lf 129753513033766) (lf 42334217674757)) (node (lf 128104984289445) (lf 810734798842003486) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197728441) (lf 1008893188419354654) (lf 141300197728441) (lf 141300197728441)) (node (lf 778315) (lf 101165472792590) (lf 778315) (lf 778315))) (node (node (lf 97316511015049) (lf 3424553) (lf 7231871364596804927524) (lf 97316511015049)) (node (lf 11142328842320922066958) (lf 1008906383028650038) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 57730333810761) (lf 7379472335485979164702) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547813) (lf 76974940848136) (lf 16443547813) (lf 16443547813))) (node (node (lf 100615582834823) (lf 3440993) (lf 936856486444400708) (lf 100615582834823)) (node (lf 11363716799950764785700) (lf 7084261372214724771856) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1062963875027697804) (lf 7896125290236420390952) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175177957) (lf 1153051256106614792) (lf 16175177957) (lf 16175177957))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16175194343) (lf 6125057699778824273932) (lf 77978150488493595035746308)) (node (lf 48929945329673) (lf 3285391) (lf 140751448440912) (lf 48929945329673)) (node (lf 1499191) (lf 7084333429808762830864) (lf 1499191) (lf 1499191)) (node (lf 62127843418185) (lf 8855256905078282829868) (lf 62127843418185) (lf 62127843418185))) (node (node (lf 40133852274697) (lf 7986896983) (lf 90170020102166) (lf 40133852274697)) (node (lf 8412490009117514285188) (lf 1080947480969371672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1466523) (lf 7527046284777389129752) (lf 1466523) (lf 1466523)) (node (lf 103367511432038939215052822) (lf 8265105215404137693238) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 7526974222789667537028) (lf 3293449) (lf 15839199340) (lf 7526974222789667537028)) (node (lf 11745468587) (lf 774711505823563816) (lf 11745468587) (lf 11745468587)) (node (lf 97926681079912863791333380) (lf 1080958479038808108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 1507451) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1220629) (lf 3440955) (lf 972878685588357156) (lf 1220629)) (node (lf 8781505959783715618958) (lf 963880277192015939) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107668906181) (lf 8855256897381701435422) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 135249057988616) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 1089541) (lf 62129722695761) (lf 1153040261258608652) (lf 1089541)) (node (lf 7969822186296669536392) (lf 3187075) (lf 140751985377368) (lf 7969822186296669536392)) (node (lf 135802102669479) (lf 7527136352371890192400) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027432081) (lf 8855247898978539700270) (lf 14027432081) (lf 14027432081))) (node (node (lf 110512261111941) (lf 7852597337) (lf 828752501456273430) (lf 110512261111941)) (node (lf 100617059360903) (lf 105564056289344) (lf 100617059360903) (lf 100617059360903)) (node (lf 1548445) (lf 7084369463003828371480) (lf 1548445) (lf 1548445)) (node (lf 1108003719927611542) (lf 8855401035659521736776) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 96216999387275) (lf 3162391) (lf 130855172161606) (lf 96216999387275)) (node (lf 11068532865973856059404) (lf 864785697394393132) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 98531217821732469624815622) (lf 864791194482769974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876163) (lf 2097179) (lf 1876163) (lf 1876163))) (node (node (lf 99516339626117) (lf 3342661) (lf 8560262117887677497380) (lf 99516339626117)) (node (lf 132504104607917) (lf 1080987063388209219) (lf 132504104607917) (lf 132504104607917)) (node (lf 15772262603) (lf 6641602578033813061672) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461608) (lf 1098975075229401096) (lf 1080992019110461608) (lf 1080992019110461608)))) (node (node (node (lf 11074117765) (lf 141303419347153) (lf 828752500919402510) (lf 11074117765)) (node (lf 10551816850382935736334) (lf 864770297789153296) (lf 1153049061109858372) (lf 10551816850382935736334)) (node (lf 106115288719513) (lf 783712107270357016) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728595) (lf 8855355985369596788782) (lf 1728595) (lf 1728595))) (node (node (lf 13624254603) (lf 17249001711) (lf 129753378816036) (lf 13624254603)) (node (lf 97318121824421) (lf 123158389817440) (lf 97318121824421) (lf 97318121824421)) (node (lf 1564847) (lf 8265105198911463276568) (lf 1564847) (lf 1564847)) (node (lf 123709622509721) (lf 140747891343368) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 1187857) (lf 3178789) (lf 135255500439656) (lf 1187857)) (node (lf 8707655931444491223180) (lf 1008901984982138926) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933703852103) (lf 1008918477186793548) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693605) (lf 936856485035114564) (lf 7315693605) (lf 7315693605))) (node (node (lf 30238650327047) (lf 3244369) (lf 8707836071577133973542) (lf 30238650327047)) (node (lf 7717937171) (lf 783712106733486096) (lf 7717937171) (lf 7717937171)) (node (lf 100344827939109294114897932) (lf 7084369471799921393704) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722662989) (lf 8707754990291166740488) (lf 62129722662989) (lf 62129722662989)))) (node (node (node (lf 4765048839) (lf 16443662547) (lf 11812372500) (lf 4765048839)) (node (lf 1351717) (lf 734173610880778264) (lf 9003074071839315427408) (lf 1351717)) (node (lf 1007677) (lf 7895918115857467949080) (lf 1007677) (lf 1007677)) (node (lf 16443285653) (lf 8265060178308352278580) (lf 16443285653) (lf 16443285653))) (node (node (lf 95117487743115) (lf 17248952513) (lf 1507504) (lf 95117487743115)) (node (lf 101716705222793) (lf 864780749256523806) (lf 101716705222793) (lf 101716705222793)) (node (lf 9445602264933595545776) (lf 810740302372831272) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1007699) (lf 10403102742) (lf 1007699) (lf 1007699))) (node (node (lf 114908697043081) (lf 3440941) (lf 8707610890496253411364) (lf 114908697043081)) (node (lf 97318524510351) (lf 900825483422752832) (lf 97318524510351) (lf 97318524510351)) (node (lf 99135754527527676485877828) (lf 8855211861385427648542) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274567) (lf 8707502788712033533960) (lf 7047274567) (lf 7047274567))) (node (node (lf 118208171532435) (lf 3539297) (lf 1107993272284790852) (lf 118208171532435)) (node (lf 134702591025331) (lf 8264852992934283558928) (lf 134702591025331) (lf 134702591025331)) (node (lf 16040730827) (lf 8855401018067335692328) (lf 16040730827) (lf 16040730827)) (node (lf 16175177901) (lf 81373255860236) (lf 16175177901) (lf 16175177901))))) (node (node (node (node (lf 1335429) (lf 16175194287) (lf 7305649320498383061004) (lf 1335429)) (node (lf 1261056275853246472) (lf 3441009) (lf 1098997068146311256) (lf 1261056275853246472)) (node (lf 11437260579116744491030) (lf 8855220860888101011472) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 62127843418129) (lf 8265006130714777223212) (lf 62127843418129) (lf 62127843418129))) (node (node (lf 79791760533807327459983364) (lf 13798700558169410289718) (lf 107762206408726) (lf 79791760533807327459983364)) (node (lf 30239724216359) (lf 92369916756008) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575925) (lf 6715398552731947221016) (lf 4362575925) (lf 4362575925)) (node (lf 119311441748119) (lf 7896107289032050409536) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 7527046286980976582788) (lf 3162383) (lf 2097336) (lf 7527046286980976582788)) (node (lf 15772016811) (lf 864783498371137576) (lf 15772016811) (lf 15772016811)) (node (lf 125907840344261) (lf 900815593455288366) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101264080) (lf 13959913552) (lf 15101264080) (lf 15101264080))) (node (node (lf 86321931657363) (lf 3375425) (lf 1098979475154960420) (lf 86321931657363)) (node (lf 97318524526737) (lf 963882481382768716) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311039013001) (lf 8265006123018195828766) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274537) (lf 1153011673687425032) (lf 7047274537) (lf 7047274537)))) (node (node (node (lf 4630585349) (lf 1657386792527921232) (lf 91268994875406) (lf 4630585349)) (node (lf 253979) (lf 131952334995523) (lf 7674737355146901635140) (lf 253979)) (node (lf 135802505322663) (lf 7527172381168909221904) (lf 135802505322663) (lf 135802505322663)) (node (lf 16175079633) (lf 8264961095818015064110) (lf 16175079633) (lf 16175079633))) (node (node (lf 110512261243017) (lf 206715971502168) (lf 140749837615126) (lf 110512261243017)) (node (lf 8486322024707362447522) (lf 109961632350275) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362592287) (lf 7379562404179991855128) (lf 4362592287) (lf 4362592287)) (node (lf 5973401673) (lf 8855446073854818779212) (lf 5973401673) (lf 5973401673))) (node (node (lf 9731956871) (lf 3326231) (lf 118761215164496) (lf 9731956871)) (node (lf 130304007577771) (lf 963864889196724268) (lf 130304007577771) (lf 130304007577771)) (node (lf 13490512007) (lf 1008906382558887990) (lf 13490512007) (lf 13490512007)) (node (lf 1892515) (lf 101166076878884) (lf 1892515) (lf 1892515))) (node (node (lf 6641530511650192507012) (lf 3260743) (lf 1153049058962374692) (lf 6641530511650192507012)) (node (lf 132503030800529) (lf 6198790635077291409424) (lf 132503030800529) (lf 132503030800529)) (node (lf 15772246155) (lf 7895981175048344272936) (lf 15772246155) (lf 15772246155)) (node (lf 1080992018976014504) (lf 891813890416492552) (lf 1080992018976014504) (lf 1080992018976014504)))) (node (node (node (lf 13221798021) (lf 141303419314353) (lf 882802293517877262) (lf 13221798021)) (node (lf 855771350710796430) (lf 918841536031588368) (lf 8707800060372300988486) (lf 855771350710796430)) (node (lf 101716973658265) (lf 900805697582202904) (lf 101716973658265) (lf 101716973658265)) (node (lf 1728659) (lf 7084369478396991160372) (lf 1728659) (lf 1728659))) (node (node (lf 7453250302387237781643) (lf 17181884654) (lf 17181212708) (lf 7453250302387237781643)) (node (lf 101716705222823) (lf 131954482839664) (lf 101716705222823) (lf 101716705222823)) (node (lf 175926223028284) (lf 774706007795662878) (lf 175926223028284) (lf 175926223028284)) (node (lf 14564270233) (lf 738675560435449868) (lf 14564270233) (lf 14564270233))) (node (node (lf 44531361882121) (lf 3309861) (lf 17181802604) (lf 44531361882121)) (node (lf 1433647) (lf 819754092724666420) (lf 1433647) (lf 1433647)) (node (lf 48933166964745) (lf 1080987066341130336) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 1044949473161969744) (lf 15906709733) (lf 15906709733))) (node (node (lf 84023517438318590189256710) (lf 3490135) (lf 114361558761552) (lf 84023517438318590189256710)) (node (lf 12282388627) (lf 900805697045331984) (lf 12282388627) (lf 12282388627)) (node (lf 112713566560397) (lf 7527136365566029725736) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429734148749317144652) (lf 8707800026287440527368) (lf 13429734148749317144652) (lf 13429734148749317144652)))) (node (node (node (lf 13355786375) (lf 1108019665060905138) (lf 135249863294996) (lf 13355786375)) (node (lf 88255274414894044227608610) (lf 878297595049787416) (lf 1153052360986968152) (lf 88255274414894044227608610)) (node (lf 1007679) (lf 6715371531134182948888) (lf 1007679) (lf 1007679)) (node (lf 134154513055892) (lf 8855446060660679245876) (lf 134154513055892) (lf 134154513055892))) (node (node (lf 112711552835723) (lf 3219847) (lf 14496956504) (lf 112711552835723)) (node (lf 6789194545579406164104) (lf 900827138461597726) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1153027620096901296) (lf 918826693429919784) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1663131) (lf 96767089795094) (lf 1663131) (lf 1663131))) (node (node (lf 936828446616682632) (lf 3457327) (lf 101166882258980) (lf 936828446616682632)) (node (lf 131403519221927) (lf 918841539252813888) (lf 131403519221927) (lf 131403519221927)) (node (lf 119310502125765) (lf 7895990176750040891422) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798663) (lf 1153003977105915912) (lf 7986798663) (lf 7986798663))) (node (node (lf 118209782210711) (lf 3342691) (lf 1044943977013116998) (lf 118209782210711)) (node (lf 103916265447589) (lf 7527028265980833103888) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040730767) (lf 7527055302971760164908) (lf 16040730767) (lf 16040730767)) (node (lf 15906480301) (lf 11812306956) (lf 15906480301) (lf 15906480301))))) (node (node (node (node (lf 1335431) (lf 1958119) (lf 792724803277864972) (lf 1335431)) (node (lf 119307280507017) (lf 3162487) (lf 891820490707484740) (lf 119307280507017)) (node (lf 11437512784544503480342) (lf 8264952072126085890064) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 62128917192721) (lf 7896125292435443646508) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 79791760605869320014209028) (lf 16577781975) (lf 127553416003606) (lf 79791760605869320014209028)) (node (lf 88859811120682653817520134) (lf 95668451639342) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953559213) (lf 8264925054926368129048) (lf 12953559213) (lf 12953559213)) (node (lf 135804116164807) (lf 8265060184905422045248) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 17043571204103) (lf 3375377) (lf 127556503011396) (lf 17043571204103)) (node (lf 59926403964965) (lf 963862690173468712) (lf 59926403964965) (lf 59926403964965)) (node (lf 125907571875973) (lf 1080959578550435886) (lf 125907571875973) (lf 125907571875973)) (node (lf 843877) (lf 15838961772) (lf 843877) (lf 843877))) (node (node (lf 10537312403) (lf 3506497) (lf 7969876235535350530084) (lf 10537312403)) (node (lf 132503030849705) (lf 1080976071694614604) (lf 132503030849705) (lf 132503030849705)) (node (lf 7969930299079227113608) (lf 8265042151815214858270) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 101166882029576) (lf 62129453998121) (lf 62129453998121)))) (node (node (node (lf 2483200005) (lf 141303419363561) (lf 114358739402766) (lf 2483200005)) (node (lf 1269899) (lf 85771571191824) (lf 1153030369411907652) (lf 1269899)) (node (lf 9076653869361651925142) (lf 7896125277042280857616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 114912724066449) (lf 7896071250339426730030) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 7379454317793297612932) (lf 17248985277) (lf 91270471270436) (lf 7379454317793297612932)) (node (lf 1384489) (lf 112163273539660) (lf 1384489) (lf 1384489)) (node (lf 12953575607) (lf 8855301930079440338968) (lf 12953575607) (lf 12953575607)) (node (lf 53332287234073) (lf 738675560167014408) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 96217938911371) (lf 3490073) (lf 135253889826896) (lf 96217938911371)) (node (lf 97318390243469) (lf 819750800632234030) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430036103) (lf 963875883843240000) (lf 14430036103) (lf 14430036103)) (node (lf 1990819) (lf 12349472795) (lf 1990819) (lf 1990819))) (node (node (lf 17044108140551) (lf 3424585) (lf 936845490657034278) (lf 17044108140551)) (node (lf 8855234388183685070992) (lf 7084234350616960499728) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 59928820162629) (lf 7379481348182792060968) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 7674728314962298044424) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 1543577607) (lf 9445818464107210014896) (lf 140749300678670) (lf 1543577607)) (node (lf 855771350710796430) (lf 1008885487811190800) (lf 8707908146763358076998) (lf 855771350710796430)) (node (lf 864792845495992472) (lf 1080949682677350424) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16443449555) (lf 7379562419573154644020) (lf 16443449555) (lf 16443449555))) (node (node (lf 42334217674763) (lf 16510730430) (lf 108862791794726) (lf 42334217674763)) (node (lf 128105521160359) (lf 878296495940796446) (lf 128105521160359) (lf 128105521160359)) (node (lf 21475369020) (lf 864778000343236638) (lf 21475369020) (lf 21475369020)) (node (lf 761939) (lf 1044920335097200652) (lf 761939) (lf 761939))) (node (node (lf 1225023080250834952) (lf 3227943) (lf 135256305746036) (lf 1225023080250834952)) (node (lf 61027123585063) (lf 1008905279020490804) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535120437257) (lf 7895963155152276619294) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 140751984877656) (lf 16443613413) (lf 16443613413))) (node (node (lf 118207768879251) (lf 3391835) (lf 130854233178222) (lf 118207768879251)) (node (lf 29140480991253) (lf 1080949682140479504) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306155323533) (lf 7527172394363048755240) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873101) (lf 8707908112678497615880) (lf 132507057873101) (lf 132507057873101)))) (node (node (node (lf 11208417415) (lf 1675403390463279156) (lf 7231862348601457147924) (lf 11208417415)) (node (lf 99517413531813) (lf 864780748853870616) (lf 9003074085033454960744) (lf 99517413531813)) (node (lf 1564861) (lf 7895963151853741735960) (lf 1564861) (lf 1564861)) (node (lf 52232775721031) (lf 8265006136212335362102) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 95118293082253) (lf 3350935) (lf 16376004724) (lf 95118293082253)) (node (lf 8560118009301034123400) (lf 963857187447791646) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 680003) (lf 783720903631814700) (lf 680003) (lf 680003)) (node (lf 6510338079) (lf 140747555692566) (lf 6510338079) (lf 6510338079))) (node (node (lf 936845489248239752) (lf 3359031) (lf 1044931881579905060) (lf 936845489248239752)) (node (lf 96218744414351) (lf 1008911876090232867) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035271) (lf 7527082316872943042590) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 12349145096) (lf 16577798375) (lf 16577798375))) (node (node (lf 7896026205551489900690) (lf 3342697) (lf 1107994371796418630) (lf 7896026205551489900690)) (node (lf 134702591025301) (lf 6641602564839673528336) (lf 134702591025301) (lf 134702591025301)) (node (lf 16040648847) (lf 6715425585324827770924) (lf 16040648847) (lf 16040648847)) (node (lf 62129856897071) (lf 114358605185036) (lf 62129856897071) (lf 62129856897071)))))) (node (node (node (node (node (lf 90117) (lf 16175194347) (lf 134149814779916) (lf 90117)) (node (lf 13745439023113) (lf 3162479) (lf 1071971072335528016) (lf 13745439023113)) (node (lf 9002839869819446395028) (lf 8855211853688846254096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 130855441318030) (lf 7379517379178834346028) (lf 130855441318030) (lf 130855441318030))) (node (node (lf 13745036271623) (lf 2007221) (lf 1153040261795479572) (lf 13745036271623)) (node (lf 125905692565637) (lf 963853888912908312) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564843) (lf 6715389545532692463640) (lf 1564843) (lf 1564843)) (node (lf 103367511432038939215151174) (lf 7896125297933001785398) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 112711552835717) (lf 3178761) (lf 13960151120) (lf 112711552835717)) (node (lf 7181017131) (lf 1080953531370700830) (lf 7181017131) (lf 7181017131)) (node (lf 1613893) (lf 918828892453175340) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 1441915) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 12013723795) (lf 3522871) (lf 140749300858916) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 1080971125838446656) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311039013061) (lf 7527091324072197799966) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911015) (lf 127552476479496) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 1335443) (lf 62129856946281) (lf 1044931879969292300) (lf 1335443)) (node (lf 828746454143238280) (lf 3449251) (lf 140750777417798) (lf 828746454143238280)) (node (lf 105015777091735) (lf 8264961079325340647440) (lf 105015777091735) (lf 105015777091735)) (node (lf 14027432137) (lf 8855446056262632734764) (lf 14027432137) (lf 14027432137))) (node (node (lf 110512261111943) (lf 7986913385) (lf 17181098006) (lf 110512261111943)) (node (lf 100616656707719) (lf 100066498150454) (lf 100616656707719) (lf 100616656707719)) (node (lf 1548469) (lf 7896017195049270280216) (lf 1548469) (lf 1548469)) (node (lf 972895731106496662) (lf 8265060189303468556360) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 9961376916589078724614) (lf 3178773) (lf 114362497499206) (lf 9961376916589078724614)) (node (lf 11068316684945203691532) (lf 783720904101576748) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12027736550504451858498) (lf 963869286773473332) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892581) (lf 16509747227) (lf 1892581) (lf 1892581))) (node (node (lf 99516071190661) (lf 3227973) (lf 8560181053094384680996) (lf 99516071190661)) (node (lf 97318390276241) (lf 1008923970718318659) (lf 97318390276241) (lf 97318390276241)) (node (lf 1663051) (lf 8265105202209998159902) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 1044931879700856840) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 11074084997) (lf 141303419347177) (lf 135249460641806) (lf 11074084997)) (node (lf 846763051944411276) (lf 783715955024183312) (lf 8707836088069808390212) (lf 846763051944411276)) (node (lf 101717107974313) (lf 711654513232298008) (lf 101717107974313) (lf 101717107974313)) (node (lf 132505178546321) (lf 8855337970971087274030) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 2885787659) (lf 17181868220) (lf 114360215797796) (lf 2885787659)) (node (lf 1333122667058085924) (lf 123155772080163) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 12819292319) (lf 7896125281440327368728) (lf 12819292319) (lf 12819292319)) (node (lf 14564384969) (lf 891797947497889800) (lf 14564384969) (lf 14564384969))) (node (node (lf 11745222791) (lf 3473695) (lf 17181638744) (lf 11745222791)) (node (lf 130303739076749) (lf 918829992434565166) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166964805) (lf 1008916278163537992) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 118759605100632) (lf 7047258181) (lf 7047258181))) (node (node (lf 30238650327059) (lf 3539277) (lf 1044936279760633894) (lf 30238650327059)) (node (lf 3691421747) (lf 8855121781696298680336) (lf 3691421747) (lf 3691421747)) (node (lf 100344237589254090412032012) (lf 7084360464600666636328) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1071986469458493610) (lf 7674737322161552801800) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 4764852231) (lf 7986913395) (lf 8707908115977032499214) (lf 4764852231)) (node (lf 1368227) (lf 89620667891736) (lf 8707836094666878156880) (lf 1368227)) (node (lf 499763) (lf 7084261376612771282968) (lf 499763) (lf 499763)) (node (lf 16443449541) (lf 8265042163909842763828) (lf 16443449541) (lf 16443449541))) (node (node (lf 9887797105876965343236) (lf 17248952513) (lf 130853024677926) (lf 9887797105876965343236)) (node (lf 101716168319113) (lf 819744752982736926) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197728433) (lf 1080950782457413662) (lf 141300197728433) (lf 141300197728433)) (node (lf 1007711) (lf 1044920335231418382) (lf 1007711) (lf 1007711))) (node (node (lf 114908697059465) (lf 3457321) (lf 7305658340891777351716) (lf 114908697059465)) (node (lf 11142328850567594852366) (lf 1008906378532118582) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933703852041) (lf 7527046288075924013086) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369543845) (lf 792710509358055432) (lf 15369543845) (lf 15369543845))) (node (node (lf 118207768879239) (lf 3473761) (lf 972885283463430212) (lf 118207768879239)) (node (lf 11363716799950764785684) (lf 7379409277394614468624) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1062962225558880396) (lf 8265060171711282511912) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057823949) (lf 1153055654153191432) (lf 132507057823949) (lf 132507057823949))))) (node (node (node (node (lf 1106053) (lf 132507192058031) (lf 792723703766220812) (lf 1106053)) (node (lf 10330573011789929414664) (lf 3342703) (lf 1044953872617767000) (lf 10330573011789929414664)) (node (lf 30239992635415) (lf 7379481334988652527632) (lf 30239992635415) (lf 30239992635415)) (node (lf 44535388905489) (lf 7379562415175108132908) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 40134926016521) (lf 7986896951) (lf 91269531746326) (lf 40134926016521)) (node (lf 8412526037914533249156) (lf 89620802142238) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1400987) (lf 7895981166252251250712) (lf 1400987) (lf 1400987)) (node (lf 103367511432038389123694614) (lf 8855401025763917086774) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 7527046280383705464964) (lf 3326217) (lf 15973417070) (lf 7527046280383705464964)) (node (lf 11611234443) (lf 783718705078321192) (lf 11611234443) (lf 11611234443)) (node (lf 11953940559313576148996) (lf 810743600907714606) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1585320401323098192) (lf 13154607172) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 29138736029715) (lf 3473723) (lf 1044936279626416164) (lf 29138736029715)) (node (lf 8781505959233624260750) (lf 963880284506996808) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119310502109321) (lf 7379562407478526738462) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 17180983304) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 872488965) (lf 1657386792662171752) (lf 82472901722126) (lf 872488965)) (node (lf 972878684850667656) (lf 3219847) (lf 140753327554668) (lf 972878684850667656)) (node (lf 135802102669463) (lf 7896071233846752313360) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101206729) (lf 7084369475098456277038) (lf 15101206729) (lf 15101206729))) (node (node (lf 92919001391241) (lf 206716105818216) (lf 7231862349700968775702) (lf 92919001391241)) (node (lf 127005875364007) (lf 105563585798208) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564735) (lf 7527091320773662916632) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 8855446071655795523656) (lf 1777753) (lf 1777753))) (node (node (lf 9731956875) (lf 3211543) (lf 134153707094086) (lf 9731956875)) (node (lf 11068532865973856010252) (lf 878307491996762156) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12027736550504384708614) (lf 900819991501799478) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876131) (lf 2097307) (lf 1876131) (lf 1876131))) (node (node (lf 10537312389) (lf 3162439) (lf 8707836070477622345764) (lf 10537312389)) (node (lf 132503030833297) (lf 1080987068958376032) (lf 132503030833297) (lf 132503030833297)) (node (lf 13758980235) (lf 6715389554328785485864) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 1107982274484158472) (lf 8855486620552901755048) (lf 8855486620552901755048)))) (node (node (node (lf 13221601413) (lf 141303419347121) (lf 7969732108252646506510) (lf 13221601413)) (node (lf 10551960965571011592206) (lf 900827137522073616) (lf 1153051260133146692) (lf 10551960965571011592206)) (node (lf 101717107875993) (lf 810733705034629144) (lf 101717107875993) (lf 101717107875993)) (node (lf 5839151123) (lf 8265105211006091182126) (lf 5839151123) (lf 5839151123))) (node (node (lf 11476787339) (lf 17249001663) (lf 130852890460196) (lf 11476787339)) (node (lf 101716168335525) (lf 131951865233443) (lf 101716168335525) (lf 101716168335525)) (node (lf 1564831) (lf 8855401009271242670104) (lf 1564831) (lf 1564831)) (node (lf 119311441666201) (lf 9395462156) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 9346855575561) (lf 3195173) (lf 17181769832) (lf 9346855575561)) (node (lf 8707709976289488486540) (lf 1008901980485607470) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874311) (lf 1080976071224852556) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 972885282054144068) (lf 7852564549) (lf 7852564549))) (node (node (lf 47830836371463) (lf 3359063) (lf 1153040263003439142) (lf 47830836371463)) (node (lf 12282405043) (lf 810733704497758224) (lf 12282405043) (lf 12282405043)) (node (lf 114912724082885) (lf 7379517376979811090472) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722662957) (lf 1153030365385375752) (lf 62129722662957) (lf 62129722662957)))) (node (node (node (lf 9597689991) (lf 16443662515) (lf 12349243412) (lf 9597689991)) (node (lf 29140078370853) (lf 711652308504789016) (lf 8707908156658962727000) (lf 29140078370853)) (node (lf 516147) (lf 8264852997332330070040) (lf 516147) (lf 516147)) (node (lf 134154915823812) (lf 8855355988668131672116) (lf 134154915823812) (lf 134154915823812))) (node (node (lf 112709673787531) (lf 3162371) (lf 13154779204) (lf 112709673787531)) (node (lf 128105521225897) (lf 864777994370547742) (lf 128105521225897) (lf 128105521225897)) (node (lf 1153027620231151800) (lf 819747501627588648) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 104576584825608356753915930) (lf 738672804676984854) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 114910844559501) (lf 3457325) (lf 9002758795676143108132) (lf 114910844559501)) (node (lf 131403519221931) (lf 900827140743299136) (lf 131403519221931) (lf 131403519221931)) (node (lf 99135754527527676485877768) (lf 7084333437505344225310) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 8707529810309797806088) (lf 7047274535) (lf 7047274535))) (node (node (lf 118209782145171) (lf 3162467) (lf 140750643134532) (lf 118209782145171)) (node (lf 99517816152213) (lf 8855148803294062952464) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027415695) (lf 8855446054063609479208) (lf 14027415695) (lf 14027415695)) (node (lf 132507057627309) (lf 6051198665889813790732) (lf 132507057627309) (lf 132507057627309))))) (node (node (node (node (lf 1597573) (lf 1958123) (lf 7969732107153134878732) (lf 1597573)) (node (lf 84122774184073) (lf 3457393) (lf 140751985311832) (lf 84122774184073)) (node (lf 11437512784544503578662) (lf 7084360451406527102992) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 62128917192777) (lf 8855301941074556616748) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 79791760605864921497911300) (lf 16577880279) (lf 108861718052886) (lf 79791760605864921497911300)) (node (lf 88858040197222780681601030) (lf 94568940011564) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362575917) (lf 7084333434206809341976) (lf 4362575917) (lf 4362575917)) (node (lf 135804250415303) (lf 8265042170506912530496) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 1171471) (lf 3211535) (lf 108864805060676) (lf 1171471)) (node (lf 8633859947400709554314) (lf 900812295390167080) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713432342661) (lf 918829991964803118) (lf 112713432342661) (lf 112713432342661)) (node (lf 17181712600) (lf 14496784472) (lf 17181712600) (lf 17181712600))) (node (node (lf 99516071190675) (lf 3408193) (lf 1107986674409717796) (lf 99516071190675)) (node (lf 132503030849709) (lf 963882476215304259) (lf 132503030849709) (lf 132503030849709)) (node (lf 128107132035209) (lf 8855301933377975222302) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584161893) (lf 792724803009429512) (lf 7584161893) (lf 7584161893)))) (node (node (node (lf 1409392645) (lf 132507192107241) (lf 11812323342) (lf 1409392645)) (node (lf 1286299) (lf 734170311808974864) (lf 7969885260326791331908) (lf 1286299)) (node (lf 135801968320663) (lf 7896107262643771342864) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101206673) (lf 8855256906177794457646) (lf 15101206673) (lf 15101206673))) (node (node (lf 6198790635083801870468) (lf 1007731) (lf 1153030366324899862) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 109964250284104) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228309039) (lf 7527136356769936703512) (lf 4228309039) (lf 4228309039)) (node (lf 48934106505241) (lf 8855446079352376918102) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 96217938927759) (lf 3375385) (lf 127557308317776) (lf 96217938927759)) (node (lf 130303739125925) (lf 1008900885470511148) (lf 130303739125925) (lf 130303739125925)) (node (lf 127008023060679) (lf 1080963976596946998) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 1044925283906158628) (lf 1990891) (lf 1990891))) (node (node (lf 1237015) (lf 3293511) (lf 101166882275366) (lf 1237015)) (node (lf 132504104607889) (lf 6346364587667236257808) (lf 132504104607889) (lf 132504104607889)) (node (lf 1679437) (lf 8264916056523206393896) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 1044936277747367944) (lf 1925227) (lf 1925227)))) (node (node (node (lf 7231862348606289805445) (lf 132506789224625) (lf 891809492772634638) (lf 7231862348606289805445)) (node (lf 87421510402190) (lf 963849490866397200) (lf 8560262136579375169606) (lf 87421510402190)) (node (lf 106115288604825) (lf 918820096091717656) (lf 106115288604825) (lf 106115288604825)) (node (lf 16309215443) (lf 7527091336166825705524) (lf 16309215443) (lf 16309215443))) (node (node (lf 1155085) (lf 140753999085758) (lf 11812519974) (lf 1155085)) (node (lf 97318121824393) (lf 756694358199435294) (lf 97318121824393) (lf 97318121824393)) (node (lf 175926223028284) (lf 783713207050420254) (lf 175926223028284) (lf 175926223028284)) (node (lf 123709622395033) (lf 101165472776204) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 1224988445433233416) (lf 3326245) (lf 134156391448686) (lf 1224988445433233416)) (node (lf 25841409253391) (lf 864790095440904244) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259986953) (lf 7084306415907579953182) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 140751448268880) (lf 16443580645) (lf 16443580645))) (node (node (lf 84023517546404981246148614) (lf 3539287) (lf 118759605272664) (lf 84023517546404981246148614)) (node (lf 16308953267) (lf 918820095554846736) (lf 16308953267) (lf 16308953267)) (node (lf 130305886871693) (lf 7896071247040891846696) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016382146554406048989228) (lf 8560262102494514708488) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))) (node (node (node (lf 10134610055) (lf 2007157) (lf 17181081620) (lf 10134610055)) (node (lf 88255274378863047984037892) (lf 810731500307120152) (lf 1153055659521900632) (lf 88255274378863047984037892)) (node (lf 417835) (lf 7084306412609045069848) (lf 417835) (lf 417835)) (node (lf 134154915709076) (lf 7379562420672666271798) (lf 134154915709076) (lf 134154915709076))) (node (node (lf 86321394720901) (lf 3227907) (lf 15570698344) (lf 86321394720901)) (node (lf 8560118009301034123428) (lf 918821190502998046) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 565315) (lf 963862689703706664) (lf 565315) (lf 565315)) (node (lf 14094516378) (lf 96767090581526) (lf 14094516378) (lf 14094516378))) (node (node (lf 7674638247921714299016) (lf 3375413) (lf 882802294994272292) (lf 7674638247921714299016)) (node (lf 105015240155279) (lf 963875879145439267) (lf 105015240155279) (lf 105015240155279)) (node (lf 128106595147973) (lf 8264925058224903012382) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 90169080578056) (lf 7986798631) (lf 7986798631))) (node (node (lf 118209782145159) (lf 3178857) (lf 1062958375522631750) (lf 118209782145159)) (node (lf 134702859493557) (lf 7895963147455695224848) (lf 134702859493557) (lf 134702859493557)) (node (lf 16040681671) (lf 7895990184446622285868) (lf 16040681671) (lf 16040681671)) (node (lf 8855504637150434525356) (lf 12349177868) (lf 8855504637150434525356) (lf 8855504637150434525356))))) (node (node (node (node (lf 1597575) (lf 16040911023) (lf 882802293383659532) (lf 1597575)) (node (lf 119309428007063) (lf 3252619) (lf 972885284000301124) (lf 119309428007063)) (node (lf 101717107957927) (lf 8855247882485865283600) (lf 101717107957927) (lf 101717107957927)) (node (lf 12396716473473078755400) (lf 8265060173910305767468) (lf 12396716473473078755400) (lf 12396716473473078755400))) (node (node (lf 84122371432583) (lf 16577781943) (lf 129752439291926) (lf 84122371432583)) (node (lf 88859811120685952352403462) (lf 107214061928494) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559197) (lf 8855220865286147522584) (lf 12953559197) (lf 12953559197)) (node (lf 118211661586583) (lf 8855355995265201438784) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 25839664226311) (lf 3408145) (lf 129755526299716) (lf 25839664226311)) (node (lf 59926403964941) (lf 1008898686447255592) (lf 59926403964941) (lf 59926403964941)) (node (lf 15369609413) (lf 819754098697355316) (lf 15369609413) (lf 15369609413)) (node (lf 942181) (lf 15972810779) (lf 942181) (lf 942181))) (node (node (lf 12147925139) (lf 3522881) (lf 8560172045895129923620) (lf 12147925139)) (node (lf 106114751783057) (lf 1080976068271767619) (lf 106114751783057) (lf 106114751783057)) (node (lf 8560226109437932765320) (lf 8855337962174994251806) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047028777) (lf 882802293115224072) (lf 7047028777) (lf 7047028777)))) (node (node (node (lf 4630683653) (lf 132507192074449) (lf 118756785979406) (lf 4630683653)) (node (lf 103914386137229) (lf 107212853870608) (lf 7969930296323065118788) (lf 103914386137229)) (node (lf 9076626847213796245654) (lf 8855355968876922372112) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132506252353741) (lf 8265006131814288850990) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 7379454317793767399558) (lf 17248919741) (lf 11812503588) (lf 7379454317793767399558)) (node (lf 22542605918217) (lf 117658213859363) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575599) (lf 7527172385566955733016) (lf 12953575599) (lf 12953575599)) (node (lf 6510288921) (lf 747682759421771784) (lf 6510288921) (lf 6510288921))) (node (node (lf 10671480971) (lf 3522841) (lf 17181573200) (lf 10671480971)) (node (lf 130304007577765) (lf 878301994572759086) (lf 130304007577765) (lf 130304007577765)) (node (lf 15503777927) (lf 1008911880117026880) (lf 15503777927) (lf 15503777927)) (node (lf 8929278100447367282850) (lf 12349472891) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 30238650343447) (lf 3457353) (lf 972874287676063782) (lf 30238650343447)) (node (lf 8855301943827497320592) (lf 7379382255796850196496) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 44535388872717) (lf 7527055300772736909352) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 7969876220142187741192) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 2617319431) (lf 9445818464107209818288) (lf 140749837549582) (lf 2617319431)) (node (lf 1335331) (lf 1008913528579162128) (lf 1153049061244076102) (lf 1335331)) (node (lf 833265998702641304) (lf 6346391613663047041048) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14564352149) (lf 7527136372163099492404) (lf 14564352149) (lf 14564352149))) (node (node (lf 24740152582149) (lf 2105585) (lf 114360350015526) (lf 24740152582149)) (node (lf 128104447402121) (lf 783715955963707422) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691389105) (lf 900806797362266142) (lf 106115691389105) (lf 106115691389105)) (node (lf 761931) (lf 10403037198) (lf 761931) (lf 761931))) (node (node (lf 79724190736521) (lf 3309863) (lf 17181884534) (lf 79724190736521)) (node (lf 61026049777679) (lf 864791194952532022) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333745221) (lf 8264898036627138740254) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 1108013062084804712) (lf 15906676933) (lf 15906676933))) (node (node (lf 87421443301511) (lf 3318163) (lf 134152768061556) (lf 87421443301511)) (node (lf 64324987412517) (lf 6346391609265000529936) (lf 64324987412517) (lf 64324987412517)) (node (lf 130305886822541) (lf 7896107275837910876200) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 1153049057083326472) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 13355901063) (lf 2007283) (lf 7969732111551181389844) (lf 13355901063)) (node (lf 99517145063557) (lf 864774695835664408) (lf 1153051262549065832) (lf 99517145063557)) (node (lf 1548467) (lf 8264898033328603856920) (lf 1548467) (lf 1548467)) (node (lf 65426915254343) (lf 8855301946572114755638) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 112710479126669) (lf 3449251) (lf 16510222454) (lf 112710479126669)) (node (lf 8560118009301034107016) (lf 963877533244899358) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1614019) (lf 810742501396086828) (lf 1614019) (lf 1614019)) (node (lf 6376054815) (lf 11007123492) (lf 6376054815) (lf 6376054815))) (node (node (lf 1204243) (lf 3408183) (lf 1062946280089419812) (lf 1204243)) (node (lf 131403384971431) (lf 1008911880586788928) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912455614601) (lf 7896017198347805163550) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 107761266884616) (lf 15638257863) (lf 15638257863))) (node (node (lf 7896026202252887867526) (lf 3359083) (lf 140750777352262) (lf 7896026202252887867526)) (node (lf 134702322458773) (lf 6715389541134645952528) (lf 134702322458773) (lf 134702322458773)) (node (lf 130855844004038) (lf 7084360466799689891884) (lf 130855844004038) (lf 130855844004038)) (node (lf 1648379043718709350) (lf 118756651761676) (lf 1648379043718709350) (lf 1648379043718709350)))))) (node (node (node (node (node (lf 155653) (lf 16175194347) (lf 135249326424076) (lf 155653)) (node (lf 48929945346069) (lf 3211631) (lf 1098992670099800144) (lf 48929945346069)) (node (lf 9002857884217955877012) (lf 6641611572038928285712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1712209) (lf 7527091331768779194412) (lf 1712209) (lf 1712209))) (node (node (lf 13745036271621) (lf 16443547829) (lf 8707908119275567382548) (lf 13745036271621)) (node (lf 6641602578041397330052) (lf 963877532842246168) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564827) (lf 7084324427007554584600) (lf 1564827) (lf 1564827)) (node (lf 103366625961301253300994070) (lf 8265060179407863906358) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 112711552966797) (lf 3211529) (lf 14497022040) (lf 112711552966797)) (node (lf 3154468875) (lf 1080950779504255006) (lf 3154468875) (lf 3154468875)) (node (lf 11953940561512800755778) (lf 963864888726962220) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1585320401457348696) (lf 1507355) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 14161207443) (lf 3359035) (lf 882806693040783396) (lf 14161207443)) (node (lf 8781442908838841073806) (lf 918844280247222339) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107132035269) (lf 7896026205547059920926) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 129751499767816) (lf 16577781959) (lf 16577781959)))) (node (node (node (lf 1597587) (lf 62129856946257) (lf 140749300662284) (lf 1597587)) (node (lf 972861642219094152) (lf 3506553) (lf 972891881070067792) (lf 972861642219094152)) (node (lf 135802505339063) (lf 8855256889685120040976) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101206733) (lf 7084360467899201519662) (lf 15101206733) (lf 15101206733))) (node (node (lf 92919001325701) (lf 7986913369) (lf 6125057705276382412822) (lf 92919001325701)) (node (lf 127005875314855) (lf 100066027659318) (lf 127005875314855) (lf 127005875314855)) (node (lf 12684992669) (lf 8264952076524132401176) (lf 12684992669) (lf 12684992669)) (node (lf 1108004270019068054) (lf 8855355999663247949896) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 9961448974183116652550) (lf 3195157) (lf 118760544075846) (lf 9961448974183116652550)) (node (lf 11068532865973856059428) (lf 810742501865848876) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12027664485213765386246) (lf 1008905283047260212) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925349) (lf 16510050422) (lf 1925349) (lf 1925349))) (node (node (lf 10268876933) (lf 3260741) (lf 9076689887159191650340) (lf 10268876933)) (node (lf 132503030833321) (lf 1080981565829988419) (lf 132503030833321) (lf 132503030833321)) (node (lf 7181279307) (lf 8855401012569777553438) (lf 7181279307) (lf 7181279307)) (node (lf 132506789159081) (lf 1062946278210371592) (lf 132506789159081) (lf 132506789159081)))) (node (node (node (lf 13221568645) (lf 132507057856721) (lf 17181032462) (lf 13221568645)) (node (lf 1302559) (lf 819744752043212816) (lf 1153040265016705092) (lf 1302559)) (node (lf 101717107974297) (lf 756690509506084888) (lf 101717107974297) (lf 101717107974297)) (node (lf 132506252353681) (lf 7896125293534955274286) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 9597722763) (lf 17181802684) (lf 118758262374436) (lf 9597722763)) (node (lf 1333122667058085896) (lf 123156242333792) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1564855) (lf 8265060162915189489688) (lf 1564855) (lf 1564855)) (node (lf 14564384921) (lf 936833943771676680) (lf 14564384921) (lf 14564384921))) (node (node (lf 11745353871) (lf 3490079) (lf 129757942218856) (lf 11745353871)) (node (lf 6936768500368374268044) (lf 918841538044854318) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259987013) (lf 1080973872201597000) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 127555698122856) (lf 7047258149) (lf 7047258149))) (node (node (lf 47830836371475) (lf 3178833) (lf 140749837746214) (lf 47830836371475)) (node (lf 3557187603) (lf 711654512695427088) (lf 3557187603) (lf 3557187603)) (node (lf 100344827885064449117683724) (lf 7527082322370501181480) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 7969885227341442498568) (lf 1941613) (lf 1941613)))) (node (node (node (lf 2617434119) (lf 7852679219) (lf 1153003977911222292) (lf 2617434119)) (node (lf 1400995) (lf 85772108062744) (lf 8707908152260916215888) (lf 1400995)) (node (lf 499755) (lf 7379409281792660979736) (lf 499755) (lf 499755)) (node (lf 14564237461) (lf 8855337974269622157364) (lf 14564237461) (lf 14564237461))) (node (node (lf 81000834017446539126980612) (lf 17248821441) (lf 135251071254566) (lf 81000834017446539126980612)) (node (lf 128105521160357) (lf 819741998096760862) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197695665) (lf 774711505353801768) (lf 141300197695665) (lf 141300197695665)) (node (lf 778267) (lf 10403086356) (lf 778267) (lf 778267))) (node (node (lf 114910844559503) (lf 3375405) (lf 7969741127546529169444) (lf 114910844559503)) (node (lf 11142328850567594819598) (lf 1080963977066709046) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 57729796874249) (lf 7895981169550786134046) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 78074452492296) (lf 7449944167) (lf 7449944167))) (node (node (lf 118209782161559) (lf 3490145) (lf 1044942877501489220) (lf 118209782161559)) (node (lf 101716973740197) (lf 7526983229984559317008) (lf 101716973740197) (lf 101716973740197)) (node (lf 1062963875027648652) (lf 8855355982071061905448) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507057823917) (lf 78074720927756) (lf 132507057823917) (lf 132507057823917))))) (node (node (node (node (lf 1138821) (lf 1974511) (lf 828752500785184780) (lf 1138821)) (node (lf 1261056275853262868) (lf 3375473) (lf 1062968271127281752) (lf 1261056275853262868)) (node (lf 65424633258023) (lf 7895990169053459496976) (lf 65424633258023) (lf 65424633258023)) (node (lf 62128917192781) (lf 7527136367765052981292) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 40134926082057) (lf 7986798679) (lf 11812388886) (lf 40134926082057)) (node (lf 8412526040113556504708) (lf 86871888125982) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 855787295240175770) (lf 8264916047727113371672) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 119311441748167) (lf 8855446061760190873654) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 7527046286980976582794) (lf 3244301) (lf 16376070260) (lf 7527046286980976582794)) (node (lf 15772000427) (lf 878297596123529256) (lf 15772000427) (lf 15772000427)) (node (lf 11953940561512599404548) (lf 819750800162471982) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 141302345441489) (lf 13288824902) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 10182836929063844724740) (lf 3522875) (lf 1062950678135930916) (lf 10182836929063844724740)) (node (lf 97318524526761) (lf 1008916274136809539) (lf 97318524526761) (lf 97318524526761)) (node (lf 128106595131529) (lf 7527136360068471586846) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 792723703497785352) (lf 1908841) (lf 1908841)))) (node (node (node (lf 1409359877) (lf 1657386792662171728) (lf 6051207674188580175886) (lf 1409359877)) (node (lf 972878684850651272) (lf 3416479) (lf 140753461772398) (lf 972878684850651272)) (node (lf 135801968418983) (lf 8265006115321614434320) (lf 135801968418983) (lf 135801968418983)) (node (lf 16174948553) (lf 7379517380278345973806) (lf 16174948553) (lf 16174948553))) (node (node (lf 110511187435657) (lf 206716105818200) (lf 140749300744214) (lf 110511187435657)) (node (lf 127005338427527) (lf 107215269888064) (lf 127005338427527) (lf 127005338427527)) (node (lf 4362592311) (lf 8264961083723387158552) (lf 4362592311) (lf 4362592311)) (node (lf 6510288983) (lf 8265105227498765598796) (lf 6510288983) (lf 6510288983))) (node (node (lf 87420906365063) (lf 3277079) (lf 135253218738246) (lf 87420906365063)) (node (lf 97318390292645) (lf 900827139401121836) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430052551) (lf 918834390011314230) (lf 14430052551) (lf 14430052551)) (node (lf 1925351) (lf 2097275) (lf 1925351) (lf 1925351))) (node (node (lf 12147990677) (lf 3211591) (lf 1153040262869221412) (lf 12147990677)) (node (lf 106114751733905) (lf 702645114417381392) (lf 106114751733905) (lf 106114751733905)) (node (lf 1925323) (lf 7084324435803647606824) (lf 1925323) (lf 1925323)) (node (lf 1049465172316979368) (lf 140749300629512) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 11074183301) (lf 132507057660081) (lf 9002749776382260445198) (lf 11074183301)) (node (lf 10551960982613777399830) (lf 918823943845543952) (lf 7969930297422576746566) (lf 10551960982613777399830)) (node (lf 106115288703145) (lf 819740904289386520) (lf 106115288703145) (lf 106115288703145)) (node (lf 1761491) (lf 8855401021365870575662) (lf 1761491) (lf 1761491))) (node (node (lf 13624270987) (lf 17248936127) (lf 134151425392676) (lf 13624270987)) (node (lf 92919941079177) (lf 131952335356016) (lf 92919941079177) (lf 92919941079177)) (node (lf 1581121) (lf 8855446045267516456984) (lf 1581121) (lf 1581121)) (node (lf 15101272265) (lf 10403020812) (lf 15101272265) (lf 15101272265))) (node (node (lf 44531361898509) (lf 3227941) (lf 130857722298476) (lf 44531361898509)) (node (lf 8707709974640019669132) (lf 1080959579020197934) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535120453641) (lf 1008923974744932438) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 972886381565771846) (lf 7852564517) (lf 7852564517))) (node (node (lf 47832447049751) (lf 3408215) (lf 8707908129171172032550) (lf 47832447049751)) (node (lf 12148170899) (lf 819740903752515600) (lf 12148170899) (lf 12148170899)) (node (lf 114912724082829) (lf 7527091329569755938856) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722466349) (lf 7969930263337716285448) (lf 62129722466349) (lf 62129722466349)))) (node (node (node (lf 10134560903) (lf 16577880275) (lf 127553281785876) (lf 10134560903)) (node (lf 29140078338053) (lf 878288798956634136) (lf 1153049062452035672) (lf 29140078338053)) (node (lf 516139) (lf 8855148807692109463576) (lf 516139) (lf 516139)) (node (lf 118761350267028) (lf 8265105214304626065460) (lf 118761350267028) (lf 118761350267028))) (node (node (lf 95118293049483) (lf 3187075) (lf 13288996934) (lf 95118293049483)) (node (lf 128104984289417) (lf 900806791724818462) (lf 128104984289417) (lf 128104984289417)) (node (lf 1153027620231151792) (lf 864783497901375528) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1728715) (lf 738675561106538518) (lf 1728715) (lf 1728715))) (node (node (lf 114910844559497) (lf 3522861) (lf 9076545771971115532324) (lf 114910844559497)) (node (lf 105015240155303) (lf 918839888039215168) (lf 105015240155303) (lf 105015240155303)) (node (lf 99135754527527676485861384) (lf 7379481342685233922078) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927751) (lf 1153002877594271752) (lf 7449927751) (lf 7449927751))) (node (node (lf 100615985488007) (lf 3195235) (lf 936857585956028486) (lf 100615985488007)) (node (lf 134702322573477) (lf 6346436645261274316816) (lf 134702322573477) (lf 134702322573477)) (node (lf 16040730823) (lf 7084333445201925619756) (lf 16040730823) (lf 16040730823)) (node (lf 15906676941) (lf 90169349013516) (lf 15906676941) (lf 15906676941))))) (node (node (node (node (lf 1138823) (lf 16040943791) (lf 8560027917512914272268) (lf 1138823)) (node (lf 101715094462613) (lf 3482023) (lf 1071986465498316908) (lf 101715094462613)) (node (lf 11437512784544503578646) (lf 7379508356586416799760) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53331750363153) (lf 8265042159511796252716) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 79791760605869319544422404) (lf 16577880247) (lf 114359276273686) (lf 79791760605869319544422404)) (node (lf 88859811120685952419553314) (lf 94568469520428) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4094074925) (lf 7527055291976643887128) (lf 4094074925) (lf 4094074925)) (node (lf 119311441649815) (lf 8855337980866691924032) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 17043571204107) (lf 3244303) (lf 114362363281476) (lf 17043571204107)) (node (lf 1417261) (lf 900812289283219496) (lf 1417261) (lf 1417261)) (node (lf 15369576645) (lf 963865988238589998) (lf 15369576645) (lf 15369576645)) (node (lf 17181712592) (lf 15570526312) (lf 17181712592) (lf 17181712592))) (node (node (lf 10268876947) (lf 3440961) (lf 140749837729828) (lf 10268876947)) (node (lf 106114751783081) (lf 1008918477656555596) (lf 106114751783081) (lf 106114751783081)) (node (lf 128107668906121) (lf 7527172388865490616350) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584161865) (lf 8707610875103090622472) (lf 7584161865) (lf 7584161865)))) (node (node (node (lf 2483134469) (lf 132507192107217) (lf 12349194254) (lf 2483134469)) (node (lf 1302683) (lf 684626312694005776) (lf 8560181070686570725444) (lf 1302683)) (node (lf 7010591510958326464662) (lf 8265042144118633463824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16174948497) (lf 7379562416274619760686) (lf 16174948497) (lf 16174948497))) (node (node (lf 7379382255801213173892) (lf 1007723) (lf 8707800033984021921814) (lf 7379382255801213173892)) (node (lf 8486322021408760414342) (lf 112161126056012) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4228309023) (lf 7896071238244798824472) (lf 4228309023) (lf 4228309023)) (node (lf 5973401625) (lf 1269883) (lf 5973401625) (lf 5973401625))) (node (node (lf 10671497359) (lf 3408153) (lf 129756331606096) (lf 10671497359)) (node (lf 130303739125901) (lf 1008900880973979692) (lf 130303739125901) (lf 130303739125901)) (node (lf 118210990497927) (lf 900825489059938368) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925315) (lf 101166211096614) (lf 1925315) (lf 1925315))) (node (node (lf 17044108140563) (lf 3342663) (lf 882802295128490022) (lf 17044108140563)) (node (lf 7084346957107568115856) (lf 6420151563962208682000) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 44535388921925) (lf 8855211866882985787432) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449976939) (lf 140749837500424) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1105927) (lf 141303419117745) (lf 936845489046421518) (lf 1105927)) (node (lf 104464276209814) (lf 963877532305375248) (lf 8707836089169320017990) (lf 104464276209814)) (node (lf 7084382990303170461848) (lf 963856092365504536) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 14430134419) (lf 8264961099116549947444) (lf 14430134419) (lf 14430134419))) (node (node (lf 24740152582155) (lf 17181884606) (lf 12349390886) (lf 24740152582155)) (node (lf 128104984289447) (lf 756691603313459230) (lf 128104984289447) (lf 128104984289447)) (node (lf 175926223028284) (lf 810734804814692382) (lf 175926223028284) (lf 175926223028284)) (node (lf 1008925627905540248) (lf 882790748511567884) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 1225023080250851340) (lf 3162407) (lf 135255903092846) (lf 1225023080250851340)) (node (lf 61026049810471) (lf 963869282075697204) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933703852101) (lf 7379454321087469649950) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241477) (lf 1044953871208480856) (lf 15638241477) (lf 15638241477))) (node (node (lf 87421443301523) (lf 3211609) (lf 127555698294888) (lf 87421443301523)) (node (lf 8929043885775664726162) (lf 963856091828633616) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306155323589) (lf 8265006128515753967656) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429720636300764741676) (lf 8707836055084459556872) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 11208351879) (lf 7852679221) (lf 792723704303091732) (lf 11208351879)) (node (lf 88255274414891845003001860) (lf 819738699561877528) (lf 1153056759033544792) (lf 88255274414891845003001860)) (node (lf 417819) (lf 7379454317788934766616) (lf 417819) (lf 417819)) (node (lf 1761367) (lf 7527136373262611120182) (lf 1761367) (lf 1761367))) (node (node (lf 95117487743109) (lf 3293443) (lf 15839133804) (lf 95117487743109)) (node (lf 8560081976655523119240) (lf 918841536971112478) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 581699) (lf 1008898685977493544) (lf 581699) (lf 581699)) (node (lf 6510321741) (lf 101165137092630) (lf 6510321741) (lf 6510321741))) (node (node (lf 936845489248256140) (lf 3391797) (lf 891809494249029668) (lf 936845489248256140)) (node (lf 131404458762415) (lf 963875884313002048) (lf 131404458762415) (lf 131404458762415)) (node (lf 110514274869385) (lf 8855220868584682405918) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 91268592222216) (lf 6912794663) (lf 6912794663))) (node (node (lf 6715326495144419672198) (lf 3211625) (lf 1071965574777389126) (lf 6715326495144419672198)) (node (lf 101716973625493) (lf 8264898028930557345808) (lf 101716973625493) (lf 101716973625493)) (node (lf 13624729743) (lf 8264925065921484406828) (lf 13624729743) (lf 13624729743)) (node (lf 1957999) (lf 107761535320076) (lf 1957999) (lf 1957999))))) (node (node (node (node (lf 1204363) (lf 16040911023) (lf 891809492638416908) (lf 1204363)) (node (lf 101715094446217) (lf 3277175) (lf 1044942878038360132) (lf 101715094446217)) (node (lf 101717107957911) (lf 7084369458605781860368) (lf 101717107957911) (lf 101717107957911)) (node (lf 12396644407632368042000) (lf 8855355984270085161004) (lf 12396644407632368042000) (lf 12396644407632368042000))) (node (node (lf 92918464454791) (lf 16577650871) (lf 130851950936086) (lf 92918464454791)) (node (lf 100617059377319) (lf 98966986522676) (lf 100617059377319) (lf 100617059377319)) (node (lf 1581245) (lf 6715425574329711493144) (lf 1581245) (lf 1581245)) (node (lf 135804116164759) (lf 8265105220901695832128) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 25840603766799) (lf 3457297) (lf 130855037943876) (lf 25840603766799)) (node (lf 33538124849165) (lf 1008898681950724136) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758931077) (lf 864790094971142196) (lf 13758931077) (lf 13758931077)) (node (lf 942183) (lf 15973179502) (lf 942183) (lf 942183))) (node (node (lf 86321931657349) (lf 3547567) (lf 9002893903664964468772) (lf 86321931657349)) (node (lf 132504104607919) (lf 1080976073842098252) (lf 132504104607919) (lf 132504104607919)) (node (lf 8560262138234951729288) (lf 7896125284738862252062) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807456308923179341512744) (lf 891809492369981448) (lf 108807456308923179341512744) (lf 108807456308923179341512744)))) (node (node (node (lf 4630814725) (lf 132507192074417) (lf 127552879132686) (lf 4630814725)) (node (lf 86321998758028) (lf 734173610343907344) (lf 8560226106682844512324) (lf 86321998758028)) (node (lf 9076653869361651826838) (lf 8265105194513416765456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709085556881) (lf 8855301942174068244526) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 7379454317793767399556) (lf 16443613373) (lf 12349374500) (lf 7379454317793767399556)) (node (lf 57727112241189) (lf 117658684194902) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575583) (lf 7896107267041817853976) (lf 12953575583) (lf 12953575583)) (node (lf 5973286937) (lf 96767426232328) (lf 5973286937) (lf 5973286937))) (node (node (lf 11745222795) (lf 3359007) (lf 127557845188696) (lf 11745222795)) (node (lf 103915728511117) (lf 864786796906020910) (lf 103915728511117) (lf 103915728511117)) (node (lf 8486466154191170060422) (lf 1080969474155085888) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 107763951951940) (lf 1876069) (lf 1876069))) (node (node (lf 47830836387863) (lf 3539273) (lf 1044931881714122790) (lf 47830836387863)) (node (lf 8855301943827497287824) (lf 7526956208386795044880) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 59928820162573) (lf 7895990182247599030312) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 8560172030501967134728) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 4764803079) (lf 9445818464106941382832) (lf 8707800029585975410702) (lf 4764803079)) (node (lf 303139) (lf 1080953530431176720) (lf 1153051260267364422) (lf 303139)) (node (lf 864792845495894168) (lf 6420178589958019465240) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16443400389) (lf 7896071253637961613364) (lf 16443400389) (lf 16443400389))) (node (node (lf 42332338626565) (lf 2105569) (lf 118758396592166) (lf 42332338626565)) (node (lf 101716705222821) (lf 878297595452440606) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197744817) (lf 918821195871780894) (lf 141300197744817) (lf 141300197744817)) (node (lf 1007709) (lf 9530466318) (lf 1007709) (lf 1007709))) (node (node (lf 97316511015053) (lf 3326247) (lf 792724804888477732) (lf 97316511015053)) (node (lf 11142112669538808283150) (lf 864791188510081078) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933166948361) (lf 8855193846986918133790) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 140753058881640) (lf 15906676901) (lf 15906676901))) (node (node (lf 100615985504407) (lf 3375457) (lf 17181376688) (lf 100615985504407)) (node (lf 64324987297813) (lf 6641539514444890226704) (lf 64324987297813) (lf 64324987297813)) (node (lf 1062963875027697860) (lf 8265042157312772997160) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906726093) (lf 8781713103371979554824) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 13356032135) (lf 16443662517) (lf 8560027921910960783380) (lf 13356032135)) (node (lf 125906229469349) (lf 900803493190197272) (lf 1153055660595642472) (lf 125906229469349)) (node (lf 1548459) (lf 8855193843688383250456) (lf 1548459) (lf 1548459)) (node (lf 48934106488855) (lf 7527172402059630149686) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 112711552868493) (lf 3482023) (lf 2097328) (lf 112711552868493)) (node (lf 1400875) (lf 1008893184392323102) (lf 1400875) (lf 1400875)) (node (lf 1630403) (lf 819749700650844204) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 11141341222) (lf 1843297) (lf 1843297))) (node (node (lf 1543675923) (lf 3424567) (lf 1071953479344177188) (lf 1543675923)) (node (lf 131403384971407) (lf 1008911876090257472) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107668906183) (lf 8264952079822667284510) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 108860778528776) (lf 15638257831) (lf 15638257831))) (node (node (lf 7896026205551489900678) (lf 3195245) (lf 972891880533196880) (lf 7896026205551489900678)) (node (lf 6936804533563976614036) (lf 7084324422609508073488) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 114362766901390) (lf 7527082324569524437036) (lf 114362766901390) (lf 114362766901390)) (node (lf 13503521126143666995246) (lf 127552744914956) (lf 13503521126143666995246) (lf 13503521126143666995246)))))) (node (node (node (node (node (lf 155659) (lf 16175194343) (lf 17181016076) (lf 155659)) (node (lf 48929945346057) (lf 3244399) (lf 1107999869354557520) (lf 48929945346057)) (node (lf 9002857885867424645268) (lf 6715398548333900709904) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750395977) (lf 8264961094718503436332) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 22541666230281) (lf 2023543) (lf 1153049057888632852) (lf 22541666230281)) (node (lf 8412526040113757855906) (lf 1008889885857701912) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1466539) (lf 7379472332187444281368) (lf 1466539) (lf 1466539)) (node (lf 103367511432038939215151126) (lf 8855355989767643299894) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 6346382602072256233604) (lf 3227913) (lf 15570763880) (lf 6346382602072256233604)) (node (lf 7181033515) (lf 1080971123556745246) (lf 7181033515) (lf 7181033515)) (node (lf 11953832472922519257092) (lf 1008900885000749100) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1585320401457348688) (lf 1507483) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7748434236364146507923) (lf 3391803) (lf 891813892295540772) (lf 7748434236364146507923)) (node (lf 8781505959783715651726) (lf 918844288233209928) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912455598217) (lf 8264961087021922041886) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 130851011411976) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 7158066364012550996100) (lf 62129856913489) (lf 8707836057283482812428) (lf 7158066364012550996100)) (node (lf 972878684850667668) (lf 3539321) (lf 140751448506448) (lf 972878684850667668)) (node (lf 101717107859607) (lf 7379562399781945344016) (lf 101717107859607) (lf 101717107859607)) (node (lf 16174948557) (lf 8264952088618760306734) (lf 16174948557) (lf 16174948557))) (node (node (lf 110511187370117) (lf 7986815065) (lf 792723704437309462) (lf 110511187370117)) (node (lf 127004935774343) (lf 107214598799414) (lf 127004935774343) (lf 127004935774343)) (node (lf 1548461) (lf 8855247886883911794712) (lf 1548461) (lf 1548461)) (node (lf 1108004270018969750) (lf 8265105225299742343240) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 87420906365067) (lf 3277077) (lf 127556637229126) (lf 87420906365067)) (node (lf 11068532857727317475340) (lf 864785690750451747) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12027736542807803314182) (lf 1080962877085319220) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990885) (lf 16509788278) (lf 1990885) (lf 1990885))) (node (node (lf 12147957909) (lf 3293509) (lf 1153030367264423972) (lf 12147957909)) (node (lf 106114751766673) (lf 1080987066810892384) (lf 106114751766673) (lf 106114751766673)) (node (lf 1679563) (lf 8855446048566051340318) (lf 1679563) (lf 1679563)) (node (lf 1080992019110461640) (lf 1071953477465128968) (lf 1080992019110461640) (lf 1080992019110461640)))) (node (node (node (lf 10000375941) (lf 132507057856689) (lf 792723703900438542) (lf 10000375941)) (node (lf 52228882882575) (lf 864780748316999696) (lf 8707908145663846449220) (lf 52228882882575)) (node (lf 106115288719529) (lf 774704908015599640) (lf 106115288719529) (lf 106115288719529)) (node (lf 8855446076609772716176) (lf 8265060175009817395246) (lf 8855446076609772716176) (lf 8855446076609772716176))) (node (node (lf 11476770955) (lf 16376496316) (lf 127554355527716) (lf 11476770955)) (node (lf 1333122667058069512) (lf 123155772080195) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 12819226783) (lf 8855355973274968883224) (lf 12819226783) (lf 12819226783)) (node (lf 123709622509769) (lf 1044920334828765192) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 6420178585566483398790) (lf 3522847) (lf 130857453863016) (lf 6420178585566483398790)) (node (lf 8707709976289488486564) (lf 963877534318641198) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 40136939708425) (lf 963882480913006668) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 891820488761327684) (lf 7315693637) (lf 7315693637))) (node (node (lf 47832446984211) (lf 3211601) (lf 8707800042780114944038) (lf 47832446984211)) (node (lf 7717953587) (lf 774704907478728720) (lf 7717953587) (lf 7717953587)) (node (lf 100344827939109294114947084) (lf 8264952085320225423400) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722712141) (lf 8560181037701221892104) (lf 62129722712141) (lf 62129722712141)))) (node (node (node (lf 4764917767) (lf 16577896691) (lf 90169885884436) (lf 4764917767)) (node (lf 1466531) (lf 107212853936152) (lf 8781713142954398154832) (lf 1466531)) (node (lf 499739) (lf 7526983234382605828120) (lf 499739) (lf 499739)) (node (lf 16443449493) (lf 7896125296833490157620) (lf 16443449493) (lf 16443449493))) (node (node (lf 86321394720907) (lf 17248952545) (lf 17181229094) (lf 86321394720907)) (node (lf 128104447385737) (lf 864777994168983582) (lf 128104447385737) (lf 128104447385737)) (node (lf 869299194305118384) (lf 783718704608559144) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 680011) (lf 101165472841748) (lf 680011) (lf 680011))) (node (node (lf 97316510998665) (lf 3391789) (lf 8560036937906308562980) (lf 97316510998665)) (node (lf 97318524510375) (lf 900825489529700416) (lf 97318524510375) (lf 97318524510375)) (node (lf 57730333745161) (lf 8264916051025648255006) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 792711608869699592) (lf 7986815079) (lf 7986815079))) (node (node (lf 100615985488019) (lf 3514795) (lf 1098986073030033476) (lf 100615985488019)) (node (lf 101716973740181) (lf 7895918111459421437968) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027415751) (lf 8265105207707556298792) (lf 14027415751) (lf 14027415751)) (node (lf 16175177933) (lf 792711609138135052) (lf 16175177933) (lf 16175177933))))) (node (node (node (node (lf 1204357) (lf 16175194287) (lf 7231862344203410636812) (lf 1204357)) (node (lf 1261056275853262856) (lf 3408241) (lf 1071975470382039128) (lf 1261056275853262856)) (node (lf 65424633159703) (lf 8264925050528321617936) (lf 65424633159703) (lf 65424633159703)) (node (lf 53331750395921) (lf 7896071249239915102252) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 79790579942186610048679940) (lf 7986667575) (lf 12349259798) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 107212988186654) (lf 1368103) (lf 1368103)) (node (lf 1548349) (lf 6641611576436974796824) (lf 1548349) (lf 1548349)) (node (lf 135804250415315) (lf 7527172407557188288576) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 7527046286980775231620) (lf 3293453) (lf 16510287990) (lf 7527046286980775231620)) (node (lf 11745452171) (lf 810740302842593320) (lf 11745452171) (lf 11745452171)) (node (lf 13758963909) (lf 864786796436258862) (lf 13758963909) (lf 13758963909)) (node (lf 140752589619408) (lf 13288562758) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 10182836929063844724740) (lf 3350935) (lf 1071957877390688292) (lf 10182836929063844724740)) (node (lf 106114751783085) (lf 1080973874818842696) (lf 106114751783085) (lf 106114751783085)) (node (lf 128107668971721) (lf 7896071241543333707806) (lf 128107668971721) (lf 128107668971721)) (node (lf 7584161895) (lf 8707601867903835865096) (lf 7584161895) (lf 7584161895)))) (node (node (node (lf 2483101701) (lf 1657386792662138960) (lf 90169483231246) (lf 2483101701)) (node (lf 1269787) (lf 3383707) (lf 140753864425588) (lf 1269787)) (node (lf 135801968418967) (lf 8855301925681393827856) (lf 135801968418967) (lf 135801968418967)) (node (lf 14027399313) (lf 7527091332868290822190) (lf 14027399313) (lf 14027399313))) (node (node (lf 110512261177481) (lf 206716105719896) (lf 882806692101259286) (lf 110512261177481)) (node (lf 6715398561535624495238) (lf 109962102800456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362592303) (lf 8855256894083166552088) (lf 4362592303) (lf 4362592303)) (node (lf 53332287348761) (lf 8855401037858544992332) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 96216999387271) (lf 3293463) (lf 17181491270) (lf 96216999387271)) (node (lf 97318390292621) (lf 918828892922937388) (lf 97318390292621) (lf 97318390292621)) (node (lf 15503794375) (lf 963870386285101110) (lf 15503794375) (lf 15503794375)) (node (lf 1892547) (lf 747687708499165220) (lf 1892547) (lf 1892547))) (node (node (lf 12147925125) (lf 3227975) (lf 8707908128071660404772) (lf 12147925125)) (node (lf 132504104607913) (lf 5829855753602429288464) (lf 132504104607913) (lf 132504104607913)) (node (lf 1663115) (lf 7527046293573482151976) (lf 1663115) (lf 1663115)) (node (lf 1080992019110232232) (lf 882806691161735176) (lf 1080992019110232232) (lf 1080992019110232232)))) (node (node (node (lf 13221666949) (lf 141303419314385) (lf 9076536752677232869390) (lf 13221666949)) (node (lf 10551960982613777399822) (lf 918813493921603600) (lf 8560226107782356140102) (lf 10551960982613777399822)) (node (lf 106115288703129) (lf 864776900563173400) (lf 106115288703129) (lf 106115288703129)) (node (lf 1990867) (lf 8855446057362144362542) (lf 1990867) (lf 1990867))) (node (node (lf 13624500363) (lf 16577847487) (lf 135250937036836) (lf 13624500363)) (node (lf 128104447402149) (lf 131951865233475) (lf 128104447402149) (lf 128104447402149)) (node (lf 175926223028284) (lf 756691609286148126) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101272217) (lf 9396248588) (lf 15101272217) (lf 15101272217))) (node (node (lf 44531361898505) (lf 3260709) (lf 135255768875116) (lf 44531361898505)) (node (lf 8707709976289488437388) (lf 1080971124630487086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333745223) (lf 1080981568782991446) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 1044943975603830854) (lf 6778560549) (lf 6778560549))) (node (node (lf 84022336846697872777953286) (lf 3424599) (lf 1153049059096592422) (lf 84022336846697872777953286)) (node (lf 16308936883) (lf 864776900026302480) (lf 16308936883) (lf 16308936883)) (node (lf 130305886871749) (lf 8264961092519480180776) (lf 130305886871749) (lf 130305886871749)) (node (lf 59930162339885) (lf 8560226073697495678984) (lf 59930162339885) (lf 59930162339885)))) (node (node (node (lf 11208302727) (lf 16577880243) (lf 129752305074196) (lf 11208302727)) (node (lf 55528894341157) (lf 774708756306296856) (lf 8781713147352444665944) (lf 55528894341157)) (node (lf 516123) (lf 6420223625954293252120) (lf 516123) (lf 516123)) (node (lf 134154915823764) (lf 8855401024664405458996) (lf 134154915823764) (lf 134154915823764))) (node (node (lf 112710479093899) (lf 3195139) (lf 13960085584) (lf 112710479093899)) (node (lf 128105521160329) (lf 900806791725080606) (lf 128105521160329) (lf 128105521160329)) (node (lf 1153027620231119024) (lf 900812294920405032) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1728667) (lf 738672810515529750) (lf 1728667) (lf 1728667))) (node (node (lf 792713258540826760) (lf 3359023) (lf 1153012775078117412) (lf 792713258540826760)) (node (lf 97318524477583) (lf 918839882200670272) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455614661) (lf 7527055295275178770462) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 82472499068936) (lf 7449927719) (lf 7449927719))) (node (node (lf 118208171532423) (lf 3309923) (lf 972886382975057990) (lf 118208171532423)) (node (lf 134702322573461) (lf 7379454313390888255504) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027382927) (lf 7379481350381815316524) (lf 14027382927) (lf 14027382927)) (node (lf 15906676909) (lf 91268860657676) (lf 15906676909) (lf 15906676909))))) (node (node (node (node (lf 1204359) (lf 16040943791) (lf 1153011673955860492) (lf 1204359)) (node (lf 101715094462601) (lf 3277173) (lf 140753461706862) (lf 101715094462601)) (node (lf 11437512780695877238806) (lf 7527082309176361648144) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 62127843385361) (lf 8855337969871575646252) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 79791760605869320014209030) (lf 135805995245751) (lf 118757322850326) (lf 79791760605869320014209030)) (node (lf 88859811084653856798556166) (lf 107213927710764) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559221) (lf 7895990173451506008088) (lf 12953559221) (lf 12953559221)) (node (lf 135804250415255) (lf 7896125303430559924288) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 25839664226315) (lf 3293455) (lf 118760409858116) (lf 25839664226315)) (node (lf 24741897609229) (lf 918826693899681832) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490495621) (lf 1008901984512376878) (lf 13490495621) (lf 13490495621)) (node (lf 140752589619408) (lf 15570264168) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 99516339626131) (lf 3473729) (lf 7305793448880598712356) (lf 99516339626131)) (node (lf 97318524493969) (lf 1008918479804039244) (lf 97318524493969) (lf 97318524493969)) (node (lf 8560262142083443769540) (lf 7896107270340352737310) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584161833) (lf 1153012773199069192) (lf 7584161833) (lf 7584161833)))) (node (node (node (lf 4630618117) (lf 132507192107185) (lf 108861181181966) (lf 4630618117)) (node (lf 1269907) (lf 89620667826192) (lf 8707755023276515573828) (lf 1269907)) (node (lf 9076653869361651925158) (lf 8855337954478412857360) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178579145) (lf 7527136368864564609070) (lf 132505178579145) (lf 132505178579145))) (node (node (lf 7379454313395251101828) (lf 17248985325) (lf 1153040261929697302) (lf 7379454313395251101828)) (node (lf 8486322024707295297670) (lf 112160655638595) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228243487) (lf 8265006119719660945432) (lf 4228243487) (lf 4228243487)) (node (lf 6510288969) (lf 10402988040) (lf 6510288969) (lf 6510288969))) (node (node (lf 11745239183) (lf 3424537) (lf 130855843250256) (lf 11745239183)) (node (lf 103915728511141) (lf 1080958479508570156) (lf 103915728511141) (lf 103915728511141)) (node (lf 15503909063) (lf 918839887569453120) (lf 15503909063) (lf 15503909063)) (node (lf 1925283) (lf 1044926383417786406) (lf 1925283) (lf 1925283))) (node (node (lf 47830433718291) (lf 3375433) (lf 891809494383247398) (lf 47830433718291)) (node (lf 8855301943827497320616) (lf 6641512492847125954576) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 51132727140421) (lf 7084333443002902364200) (lf 51132727140421) (lf 51132727140421)) (node (lf 109412288176133265261412394) (lf 7305793433487435923464) (lf 109412288176133265261412394) (lf 109412288176133265261412394)))) (node (node (node (lf 1006706695) (lf 9445818464107210014928) (lf 972874286065451022) (lf 1006706695)) (node (lf 104464276209806) (lf 1008895936393117712) (lf 1153040265150922822) (lf 104464276209806)) (node (lf 864792845495992488) (lf 1008892088639291416) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14564352197) (lf 8855256909476329340980) (lf 14564352197) (lf 14564352197))) (node (node (lf 42332338626571) (lf 17181819070) (lf 107763280150566) (lf 42332338626571)) (node (lf 101716168335497) (lf 774708756708950046) (lf 101716168335497) (lf 101716168335497)) (node (lf 21475369022) (lf 819742004069449758) (lf 21475369022) (lf 21475369022)) (node (lf 778333) (lf 936833944040112140) (lf 778333) (lf 778333))) (node (node (lf 1225023080250851336) (lf 3211559) (lf 17181818990) (lf 1225023080250851336)) (node (lf 61026049810447) (lf 1008905283517022260) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729796874309) (lf 7527028273677414498334) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 140751985139800) (lf 15638241445) (lf 15638241445))) (node (node (lf 100615582834835) (lf 3359067) (lf 129754721550444) (lf 100615582834835)) (node (lf 1482805) (lf 1008892088102420496) (lf 1482805) (lf 1482805)) (node (lf 114912724033677) (lf 8855301938875533361192) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177963) (lf 1153040260990173192) (lf 16175177963) (lf 16175177963)))) (node (node (node (lf 13355835527) (lf 7852564533) (lf 828752501322055700) (lf 13355835527)) (node (lf 88255274414894044026257412) (lf 864774695634100248) (lf 8781713156148537688168) (lf 88255274414894044026257412)) (node (lf 94905178124558540946620442) (lf 7527028270378879615000) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 48934106587207) (lf 7896071254737473241142) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 112709673787525) (lf 3326211) (lf 15973351534) (lf 112709673787525)) (node (lf 8560118005452542083208) (lf 963859941058854942) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 614467) (lf 1080956280015552552) (lf 614467) (lf 614467)) (node (lf 6510338135) (lf 1044920335768289302) (lf 6510338135) (lf 6510338135))) (node (node (lf 936845489248256136) (lf 3424565) (lf 972874287541846052) (lf 936845489248256136)) (node (lf 131403519221903) (lf 963875879145463872) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311039013063) (lf 7084360459103108497438) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040927463) (lf 11812274184) (lf 16040927463) (lf 16040927463))) (node (node (lf 7895918115861830975622) (lf 3309929) (lf 1098987172541661254) (lf 7895918115861830975622)) (node (lf 134702591025317) (lf 8855193839290336739344) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040681615) (lf 8855220876281263800364) (lf 16040681615) (lf 16040681615)) (node (lf 62129856929839) (lf 108861046964236) (lf 62129856929839) (lf 62129856929839))))) (node (node (node (node (lf 1335435) (lf 1958063) (lf 936845488912203788) (lf 1335435)) (node (lf 119307280490633) (lf 3375481) (lf 140750643200068) (lf 119307280490633)) (node (lf 135802102669491) (lf 7379517363785671557136) (lf 135802102669491) (lf 135802102669491)) (node (lf 12396716465226405969936) (lf 8265105209906579554348) (lf 12396716465226405969936) (lf 12396716465226405969936))) (node (node (lf 110510650499207) (lf 135805189939383) (lf 134150485868566) (lf 110510650499207)) (node (lf 96218610196615) (lf 98966516031540) (lf 96218610196615) (lf 96218610196615)) (node (lf 12685058221) (lf 7084360455804573614104) (lf 12685058221) (lf 12685058221)) (node (lf 135804116066455) (lf 8855401031261475225664) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 25840603750411) (lf 3490065) (lf 135253084520516) (lf 25840603750411)) (node (lf 59927477723173) (lf 1008913530189774888) (lf 59927477723173) (lf 59927477723173)) (node (lf 8412634141899923931268) (lf 900818891990171700) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942187) (lf 15972917358) (lf 942187) (lf 942187))) (node (node (lf 99516339658901) (lf 3178821) (lf 9076680879959936892964) (lf 99516339658901)) (node (lf 132503030849681) (lf 1008923970718318627) (lf 132503030849681) (lf 132503030849681)) (node (lf 8560262142083443769480) (lf 8265060166213724373022) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404873) (lf 936845488643768328) (lf 132506789404873) (lf 132506789404873)))) (node (node (node (lf 9463472261) (lf 141303419363537) (lf 129751902421006) (lf 9463472261)) (node (lf 103364630364308) (lf 711647910458277904) (lf 8707800059272789360708) (lf 103364630364308)) (node (lf 9076653868811560468630) (lf 8855401004873196158992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132505178579089) (lf 7896107279136445759534) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 1138699) (lf 17181868268) (lf 107763145932836) (lf 1138699)) (node (lf 57727112241161) (lf 117658213859395) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581247) (lf 8265042148516679974936) (lf 1581247) (lf 1581247)) (node (lf 12691792317210438467608) (lf 101165472743432) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 96217938911367) (lf 3408159) (lf 129756868477016) (lf 96217938911367)) (node (lf 130304007577741) (lf 864786790463569966) (lf 130304007577741) (lf 130304007577741)) (node (lf 1646665) (lf 918844285615964232) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 114361021718608) (lf 7315726437) (lf 7315726437))) (node (node (lf 47830433718279) (lf 3391821) (lf 140749300875302) (lf 47830433718279)) (node (lf 8855301943827363070096) (lf 7895891089861657165840) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 59928551661581) (lf 8264925063722461151272) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 8707745983091911983112) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 1543626759) (lf 9445818463007429755056) (lf 8707836058382994440206) (lf 1543626759)) (node (lf 319523) (lf 1080943082922860560) (lf 1153056757825585222) (lf 319523)) (node (lf 864792845361676440) (lf 6641539518842936737816) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14161584277) (lf 8265006135112823734324) (lf 14161584277) (lf 14161584277))) (node (node (lf 42334217707533) (lf 2105537) (lf 127554489745446) (lf 42334217707533)) (node (lf 97318121808009) (lf 810737553727979550) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115557171377) (lf 963857192145567774) (lf 106115557171377) (lf 106115557171377)) (node (lf 761883) (lf 738675560569667598) (lf 761883) (lf 761883))) (node (node (lf 114908697059469) (lf 3375401) (lf 828753601907441700) (lf 114908697059469)) (node (lf 11142328850567594852390) (lf 918834384642531382) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57729259970569) (lf 7084324430306089467934) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 140753461272686) (lf 16443547845) (lf 16443547845))) (node (node (lf 118208171548823) (lf 3408225) (lf 891820490170613828) (lf 118208171548823)) (node (lf 11363464594523139899412) (lf 6715326490739862650896) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 936861435992506508) (lf 8855337967672552390696) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15906726061) (lf 9003074032256896827400) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 7305658333200028598407) (lf 2007269) (lf 972878684514615316) (lf 7305658333200028598407)) (node (lf 99517413499013) (lf 900827138058944536) (lf 1153056760107286632) (lf 99517413499013)) (node (lf 1548443) (lf 6420241640352802766872) (lf 1548443) (lf 1548443)) (node (lf 65426915254295) (lf 8265042165009354391606) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 95118293049477) (lf 3514795) (lf 13154844740) (lf 95118293049477)) (node (lf 3154485291) (lf 1008895937332641822) (lf 3154485291) (lf 3154485291)) (node (lf 1663171) (lf 864785696924631084) (lf 1663171) (lf 1663171)) (node (lf 53332555800657) (lf 1441819) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 10134659219) (lf 3473719) (lf 1098975077108449316) (lf 10134659219)) (node (lf 131403384938639) (lf 1080969471201902627) (lf 131403384938639) (lf 131403384938639)) (node (lf 119310502125705) (lf 8855247890182446678046) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577847527) (lf 114358336749576) (lf 16577847527) (lf 16577847527))) (node (node (lf 7896026205551422750854) (lf 3244397) (lf 1044949474571255888) (lf 7896026205551422750854)) (node (lf 9002857885867424759972) (lf 7527046280379342618640) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 130855844003982) (lf 8264952087519248678956) (lf 130855844003982) (lf 130855844003982)) (node (lf 1648379043718676526) (lf 129751768203276) (lf 1648379043718676526) (lf 1648379043718676526)))))))
set_option maxRecDepth 524288 in
private def p40897 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14a29fcc9f7012a24264ed8908a7ef086403680b8887b1e14038853c887710ec240843ca7eb1d4c3d653ed84be4fb29f9c959122b286c48a53f1801607da9f7d39101294fb63b58065053124b6504892ca7d70bbc2ca80baa7d318cc388440784f606bc201c40708f6100a9f3c52d0d414bb603e92eca7cb068433753e38c621c529f0c80d11a14bee26492faa7bf16143aa87a6a7bb131446a53db807e02cc00a810a83fb41ac104910483f307f400b81f8a7b309840248284a7af12c437c934ca7ab169c2fe53d382fe06c29e8c6cd0e214f3e4738714a79b11e446e88d692d728544b553cb8c0217ec066814692db26744b653c985fe0d8a9e3c76305194f1632f86f2a7870314083425788fe11e412b53c18276009a9dfc1e70306101422c53bd884a107c24653bb898210d29dcc17f03ed4ede06f8d4893f3263c4fc53b591da27ca139c25d006a0c8413953b3835a10029d8c0c5028d4ebe062810aa75b4b4c246886f07a94b0611a92c10de54eae0cc84d8a7530e84276498d88ee26744c6497d944625f29d3c66909b14bf626392fc848308cc12053a5818a04229c2c2650616009a4d5c05d270923b647689ab0a4d4e8e3278870a743006439d539f8eea149e27a8526a73b087422f539b89ea01a429453998e9a09dc9cbc879129e285e5048a16a72b0f2c246539384c61e0c39d5391a54a240a9c7c6510de54d76035935c9297252c9c6ca2b12094e2e95289f2a713195c3795387a6e627129c2c4f50a4e024c9c1c9ab270328a4481537f914643ea9bec81f028e17f29bdc73b10da1bca9bcc7770f514dde0048949145223aa9bac4af09a1288645688fb91f62882284c4f30a11148e27a8522a6e728a44d55371a17643cc15e90d2a6df1bc42ef536d84ba09ca9b5c06d0169196632c86f2a6d301f42fe53679e4a3c4c4538f14a6cb13cc3a185570a114d8e486894ca6c3169c2ef535f86621232434c8690de54d7618480cb028d4d6e44188c284b3077c12c41118996235a086c10d001a04429acc60f02a94aae26192aaa69b4d3438253578a1e177a9aac89d11a94d4e11884b5037609329a8c87f10f61cea9a7c707269b13549a5c9e513ce26629a4c23504a91b6e25f88e511aa1dfc24e85c9918a1ee427845c58b8a1b6c2e4534791ca4d1625f88d6a6871bec11881bd04964d06343933f939e250299ec5ad1026235c24187c289e3230c46288670eb21cea277c26100861d841fb82e3051502f6278847909dd02ee05e800b017523c648288ef801223c4477533b8192173408544e7871e139a49bca23126d436626488d8a06f098c21382d9056940ae02c805b00ba015c02a902b206e424c87690d906de098c88082d1084e0aba993c74504e540ae0a8805900ae4c9c84a85ef20554c9e0a8805b00aa4c9c87790db0f124cec881532782a2016c02e805700aa4c0c9938789267617bc81a533b84c60b4421382b4a673131446953378c9a1a9299ac65d0de54cce131877d05aa0aca998c785265f219c21588a0a65b0f4c246532b879610da994c17f03f54c9e2f79030a64b229c81e532389f609840288026a643193437949259456249298fca2914051a6e2f3869b0de54c763b180510a3d269e4ed89a6a553214c954531b9456252a4a9c867114123e60c0848c86db23e44a940d1847203421b3c36d06ce1232984c5a70c4a177a480c9470e0e24044f4493da61224f298cc75d0fe50ade15b87830f0e236298bc78705694c5613182b6a627060c0fa531182fe07d2987c309071a0e1a97fc5a725fd4c3640f8145070d4c2e252823ea61328bc4ee41a5835606640134195832a0694013530786120e1a982c5f10bf2448a981d0ef206617bc87653018c4643ba97fc6230bfd4bf611a814504ad4bee40f88d6a5f3098c3c482b6a5ef1934338490d9436243297ac49d09d94bce0d08672a5d708cc97552f191ba236c75842438466090a493ca09124d27fe50d89fea5df28ac4d052ed8f120ad24e5ca2f1395259e5168966939f23ec4e749d193a2279c4c052e584664b92975c49b04814ba64d389db12a127564d08a2b13a94b9e4d08a2b13e94b962548240a5c71e5c1359178a5c30e5496c52df91f625f420a52dd86120e0a96dc7790f4d1ec688388a922091ebe3d787230f61284e0d7851d0ce523f647e8a1289cf126427352d988a6139a949c44f25254b5e243838aa5ab040412052d384ca099c24652d186120d2a967c28f02260e2a966c5ab0de54b2e25387f1118d4b263cb882ea58f12b495652c591fa24740aa491f822623fe4cc815511fe247a961c279093e0d12960c18504a94afe4c98975945a25d295ec4ff0a021bca95dc5cd0de54ae6081827f06994ade1e592b58612127c24652b38942067c26c52b186c611cc20a52af8522434a956c3c308294aae11a81dd04a94aa617583bca54f2524952ca2912a94a8e08e9032a5432644268499b9202266a4f5c8ed13d61c824b8ca1512e125be517896ea53f05fc013529d846a095a94dc64d0cdd4a6611884b109aa093c94bc991252b28bc49e494593ce2512949c49709cd4a4624f8346a51f08cc082928d894a0902945c4a9047f08cc0d0823e89b308cc11f44d789b2118426b528984621be4258824c8e1716a42ee47098e161b5c3845287895a135a942c7c309161bca941c5ad0bf5) (ReplayFast.packedGroup 6 0x536e8c494d9a326229c8c554d78b764d92a6ac2ed2175534e2dd8506a95352a49cf54d18eb6147aa67c17f264d533637685fca997431c2a590c0a99343142a490c0a98f21041db54c181ce009aa5cc12527e60a5aa57c5af0bf952a64da895d052d514e41c87aea87f1804a0ec371280b1e0c15953fda7fa46842a09198a7fb15542a49196a7f74bbca549172a77f00ec285539989964a72993c1f703f628be261929c945b1e2429e4a2b8ef614f2514c20528a5288e0bf93be856b0b4415a4a1d80ce4ff250dc25d273128563b6941c856f098c15b47b18f624432504c4fb298127ee01f94b893e301aca5749ef8eee28aa4f3c751287d27960ae940493b701a49fd49d984ba4c9a36dc6db268d09261188248849f08c4127427184ba09c213bc25d04ed09d612e82748a0b13cc282450789e6141a286c4f30a190936118824c849708c4125429b84be0a6a149c25f052514a627a8528852f097c14b429584be0a52295c4f50a5526762ad94a8930726744c14947933a251a49dc99d127524864ce8920931f279c4f2493993ce24e247bc98f11ed242e4c7890a91eb276c47a49b393b626ca497c9db125d245e4ed8916921f276c48749c1942a27024ddca151375258e50a8962923b285448e49b9944626e24bbca2312ed25865118960931328b44c448f3945a23ca4dfca2d137d1ede51787b68dd728bc3754979945e25e24ebca091439272650d89c891d728a447547b793f61eda390c9f10e41262e4f787208dd7275c375498993b21baa23bc98908ed261e4c5847691e7261c23b400991e60022475c8eb001123d647a800891ef23dc00454c580d2149a9c0c0632701530e3608710a7d708849f5541f80d2507a21ec4fd087951062a89440a78f09849e342738e9209ca9cfc069273d096611a825889cf12ec273528d84664a320c3c237030d0c4e13283128567098c15942b184c60ac211ec23304790a36130828c85170984145428784c20a1a144c26105110abe13182ae8a7b13f429e43d584ce0f52142c2610509094e11a825284a308d4128451f89f6147a98bc079262d51de3c29476a06f01e481b544384ca510a999c07526654d562629354a5f301f497c531d89f64c72a60c5d70a3d52fe2438483086d52f632686a0a977075401354b985d252de0b380b2a96b049c01354b385ae4bb21a7c06f04c60b4c1b782b286930d2423e834ea9631974a3954af85d2058405954ad82c2051aa42c55b290952ae0b09412a95300eca4246938afe13f4349843ca8931d6ca2452b789824adaa53c18303f5529603782d7285d25764c7895ca947139422f54a18182048aa4fc41b091952762d385e0a7174e2c3ce53f7808a162c9fb52838f724a0a9dac7692769526e3bf87b90e754c5e1318433262d501ea03879ca9331bb4354549784c610a43c382b0a92b169c2fd42b584c60ad4159841b06cd50be131942ea9270b44976548789ea521aa48c25f06b60a5a285c4f30a150a6612f8298a8871ef4a21548f85a2109c22e541d84be4e041ad941ca91b052c049548b8ed2149a976c26325d952260168209012904f609e8026a90f19f4294548589e61d0c28552ed884e4bb2a41c0c90de55206332859a92ab28a44aa93eca85f1e1ca1749f9921627e43ce547f93f2242aa3ec81f21b151ee9c68094a8f305f410281d2a8df0874a37465b8cb61bcaa3bc4fd00f61a7c29e4a2b85da28aaa15c2ed2855001e0038124945720f43d549fd945627f2a3ac83d0c0151ce2d386f2a8e309140fb491194522442503ca1b140d087e10f946f808202e2a36c7fd28d725744c78a0a930b28bc4c28476a8631deca185469897e238c27654678e5a1ea2a32c32f02e1518e12f8409084a110414d83510769515ea2b9380a8c351740484931931e24c2a2fc7510f7220cc3f947198e32149aa2ec90b131e26d4292c4f50a4950660349419283d516e13192eca83350644ae54598ea620e49bc5457824a24544d754338ef21ea24d0c9a1145601a4a1954558efa0b6ca1bc58d286d514e01d817d0a16074c4cf8929945224a2a28c6ed0d41512627d804b2891506e02e941b0129513e2d385fe884b107c212832ea89b21bc246425584aa4ec2a25c17d03a54cce1b79332a8171cbc3988026a7f713d420793fb283e502c4d954498bb6147aa23c5d10de550c63aa9430a88b1a6437953818eda149a501d3811405510e1b4833101960c4aa20c05d282d50fe16a88470f5110c62168431091950f62b987aa93db28ac4f68720a877098c15a4a1994522862a1cc77b0ae650de3aa87aca86b4e340485433935a4e7a04cd41b0121025e3dc87f28003025c0008098a86315cc3d3542f88520ad2994c215265150b63ba89aaa84b13cca12542b907a1ebaa14c31109194e369c689a0a84f00c4a0154258062142aa11c25f0ee6103c14c54218efa0b5442887a8a83f097c3ba8298a06f1df481b541d9366502c14b541b921650664c789b5273d505e27a87710cf614a2a0ac3712665504e11082e9017550462659348a81f1b54464833d8c9a1aa2197c33d065e1232a06d2ef1359502e4ed895a91db23b44cf5409867e176c08546918d221bcaa03d37313e5501619e823b2785500e279874b0a1550063629336800b01640e9800501294ffe20793eca7fb13d429481d1125a26c29fdc7710d02)) (q (ReplayFast.packedGroup 6 0x25848afc99509ad41f6036902d202a0304091824503ee4ee40bd907d215700cc47b50a792b60a6a852c8c9219d107620e81faa09f030457780370b76267c4d18911121a272409280e50c3e0d4418a8821076e413627290d0a0970fe4335495589e60304577803712aa267a823d4fd016540b601f94b692ab2444475812302f651c23ffc115039d028ea6a90c70ffe411c86189130ffe028c4aa915d12260ae481650498b16465a816c05f0a7e45d44ed8a15209135568d388c90c01255629f857f0aea45748bb82b9114e22a4855876b22e646048bf94e90f0a254c4f9840912a9028e3ff90472186244c3ff82f31aaa429c8ae853f205a028c15c904b08124ca48ba917720ea4e7c2c593fb1359412e29f941922e940b615c88a7230201848ba9183142a23248be4d5581460ae429f857f0aea42946aa902d2096229c454904f26624132852d0a522ca229c454916d266245aa6aad1770ed6018445388a91aaa1d0c855879d13ea27cc97792a5133a0a6483a94ed214d42ae4139049a2fa460446491829aab42ac8cf933123391ffe174918b05d241246aa82e91226430c3ff915ea30b149c41394068fff017c17482b90a7e1ffc8c389db142a464c8c788c923291ffe3b582b90afe4624a6c88a90f0a46448ca886711422324204918f27da0d6c413946b0ffd35561748d55209142a64f99077a6e64e7a6aac2e921520ba448980a3016202bc05482b90a7e4b9c6aa942b287e457c15c90c329c6461c8c2939f0e8650644d6937308124bbc4f981fb29d200740bf882920ee463401d833f0a1216cc085542b9aaa4b9c48980a3016202bc05482b90a7e50aca1fcf332346459ca0c840903f607e400e818327aa042c265832ea8570ba405180b1015e02a415c853f2186461c8af8769273e50649b9840913e607ec00e9409231a1cfc414879ca5cf0ba448980b1057214fc8618d55230e457c8068061018205349cf9419135e102448a81f9048a048a6aac913014602c42bf85751aa9466e2d393569aab4c9c0bf81850cd9244e489806f2336355405d80b9007e28b4a1f4d55aa3e244a65ec19b030d2bbe01b94d6922742ec489950f28552bb69738504922740bca7094c91226429c8cd950326e22bb2489d0b9218653848cd94c91226540c05d814915de2bb40b390c1197a017c9cf89af122a3554a9781229aab5324861939f135e272486381bd1fda18043cb861f1d5216f441b90c8997b32f433e90c7217243149cf89af0daa27243cb86fd0c412bbea709088922753248cd94e1218601c4a739503017602e40a48029008a00fc020891295db549ca928d549227094c844805f122653fc6cb8aef036e2bb4a97c0c11fd953fe02f90c7217206d40de8fed217e097c5c480c129fd244e02f8a7d21723fb4865951901820d6c48981249aab31d46ed81bd1aa9549e63a8ddb0382372aa81d0bd05d242eaa65c479087d00260048124a993466ca8194cb29921b5485d95270f5d54b6022952b8eaa147aa94d31f0ffd549ea8893e2aa075354a6554e38ed61dd48d154cba186532c0388a2b29ce14f439190c329c60114a8154dd8ef21eb2a64d0c3299201c451594dca337546c8cd542ba8561802a8fc2d32175547624d84d8aa2f12f412854e58076500aa6fc4c12a3d466e81794e129ca537ca8b919b02ce42eaa8bd0c30c021c4412995172a3a0474a8a8e3f1d4e204430c8ea8aa4b130c128551daa2a365aa6fd51b00e228aca6f550590221ebaa72d0c329ca5414a8e90c2aa4720e43d3551faa3e0e2aa90c2db00de02daa8fc48708695396a7287552a3e18044f790baa9cb5394a8fd0c300e228aca8d94dca337546c8cd54ffa9fe535a576c12315da0022a8ed0c10a8242faa82c0711456538a004c9150011466e8cd902ea7fb5034294519ba1864ff4a87950523365334a8e87530cd523b601b94d70ed223b2a7bc2d300de50729fed3fd043a42f29fed50527fa53daa6dc9c913454ff6a8294e100e210f451693fd043a536a9fed089218a017c8639067217e3fb485c899d02fa00cc27980c104be53fa8cdd3fd00e228ac8cd91990aae46a2a82d505205d547686194f92a1e538430089ef02ea545aa82d5052a37088485e55078a3e1d7c3375505aa0a42f410e90c329f2541ca7095170156026c0ba86012a36507485c551ba18213d49cf89ad2a33018412f90671fda42240be8033018223baa1fd43f02e9545e6199515a182431433e9088aa271d6ca4e5505808a01c4a8254df887a537aa88c8510f5d543e0388a2aaa1b1ddc3005507aa1a01c405095070c021ddca1b550daa0e28ac02287550a3e18043bb87a710665272a85c9ef0c01541e861950700e2532aa83d0c32a0e532aa84c5ab01a1541e02295058a7a539c3919503a89e147aa80c8f512b553ee9778506a9eb16ec28447198e321422a70d4e100da53d451594faa9ff23ac4cf54f5a9ea538603694e129fb003c99354f5a9ea53eea70804500820864a7b54f9a05e05347f654f7a99a19b2a7ad4e1001e01b49939477042e0864a6d54f3a5ce53a28cdc5610aaa466aa78d4e90e8600ec4fa94efa5de142aa76c409265153ae35686bb197953a63a1879ca9cf1e0429e54e5a996430aa71d0c70aae42faa70d0bb00da538405c82172179538617490bca9bf431c86288a7219d537686385612189) (q (ReplayFast.packedGroup 6 0x500aa42c02d29124e34a425535829226aaa99c03127f53bae03a8eea92e726144b983e2aa6326144b28328aa4700b4a91552f80920a22a94c9a10a1141362c1904c93a32744343552790764f7aa70c04d29c141263a79048aa471574285486b90d60f528bec76300a245f2a8fc04d0ec20fec14547c18f820c4aa8dc0310129528e1b794a2a91b00ac02b948caa330b741fb828aaa2b00ac3b2815113f3209c4fc8092aa07179ca7fc68d0de546268c48274a9f31394a7c54fd86b6411aa7cc2d1077d53d632b85eb0de546163b29184a2ff1d542c28a08859f01441674a0980962822167c2cf22fd53b63aa9364a9c717d437954e185ca1d5c1fa828aa9b71d4c3d354d98e9e14229c8c76f0056052c9c854d78e9e53d2a6ac8530b0a1eaaa64c8530f5d52de2d487c2a96b1dec3d554a5879610e2a51c1650771528629f87aea90f05fc9a45475a0ee240aa38c7550b121eb2a35c07d0569518e3b7805b029e4e461ad809327220a5a9fdd3fb012950fe0b58853077d50ae2c787aea80f1dec2be87aca80b03041ad8124a7f753bc48253eda70e0ad4391828b05120f941968367091a10841575387866e0fc414253658ae6147a998c78905654ca6196848ca5cf0dcc26d92a8a35300ac0a591a780ae4e049c18090a34b01bc05c421984324daa8d1c7610515468624f92d0a33f1d5c2c0877b0f5946760d3929aa33301b410b80b8a32f0b9c021806f22fd464e3ab8288a32326a41b68274a31f00f43a794eea31b41dc4a450a9a1521e720c3c651030d462e3bb9522a313253c493818ea3031d3c9b692e90a1545fe3be875722fb50ec159828b256e0a228b5c8530f55459e3b18288a2cb0ce4144516380da085c0595161a9de26b2866c043050942fe47b89b50a55429603782d3016541f698d8274a0f701c42c080b6a0cf01142c680b6a09f128426c504d8bae191a824c03d0a15411e3b582bf052d4046482890326364a9413a936d052e0a6424a83d905fe12cc479897b0829402602d82bf2911141e01d850686ff0dfc7f5c78326293bbe0bf94b527713bae1bf94049aab009c0f38146938f019ca434003800640ba33bc7bd0ced1c6601b85bb0e312716382898913bd1c6630f89c7138a4bbc9b98718943b0f2c1fe495587a64e8a489c3110e7518761c38487061e009c0c385b78dda17fa001c0031226187485e94a5219e16dc2ca90c5114a43348688753284242ea2dbc0630a7e529486787710a4e26b497790c70b6e228c86290cd0b1642fc3a186670a1600ec83348338de217f233cd40d27011386290860087e70fcc270845e8cef031c189461d922618747f545b78b6e431a30ec913000618748ba858122f2229c8b894a523011876001806f2a3e507430e860112261604863461d800616de85e88a7294a433a2dac6bb0d5a332a08ac4bd2539028e3bb875110661ea2001d0bb205e42e448980030b2a4314489853f218625549cf89ad25de000c2c680a302ce42fc7f6803729a5028e2db89130a7e25549cf89ad25de000c2c685810b2a028c8238d550b6a42fc8449515022a419c30e90cf0ef251d486187a90e7a1d4428285b92191187645290cd21a20fe4a5141158eea13d4030825f02fa081408a45b5a08e244c2c685950f1a14fc04085b5217d16de48980030b2a431448980ad040214fc4aa939f135a1dd427a806104be000c2c685810b2a1e3405180812012085c10e90bf0b6a419c844951502fa045601d88ef022a28722dac5b50d5a41348b545b5a18618748c685b70b6a0b1c4af90110cfa19e433b8eeb1dde1baa808c7111879402648980030b02028c6aad4751aaa42948684d55914a4644300875326f1255648980030b024302001c0a31aaa000c4aa90092172431486389130b1614fc861939f135a4bbc85f8aef2022059c7f65011922614fc861939f135a4bbc03189b512ba162c85f8aef0eea13d485e90110cce3bec7f690cd1146433c86884e522f9404686192ef2a32419c01d93650b6616e48bf500f8b724d92804d51b21893fae7f590c492ab244c4aa8feb8afe43024aacd55218923b6a6d861e8007355405189130a7e430c036904f205a53e44aa8063201e000c8b388ed2011000e489850300c6430c27a806d205a53e429f825f0eea4e7c4d689af136a4bbc48a895d20fa3fac3a181230006142a807d00f22ca162c8b0500f80c613d4036902d0a7e097c3ba939f135a26bc4da891512ba41f4808858b201e3faca505011a0f646224aac95522c615fc8b24955a092413c036825f00c225542bf901123452556030825f235225548095049a31615fc824518ba34215d48cc504f8432085c8c44d558146462c6aa918f2172431c03090c312261aac281859700e240b4a7c853f217a413c7f6518fa172431c861876b114e42f486790d1043a232483390cb133a0d6c4139529133d4636355871117e9462e29090c721a2229c852d0a50c01355685f89130aea468c4538d55234918769cf93870c39461e41e9378a2ff432419f93daa08f01b4823517d88ba518c22f5173898a123283cd2b708b93fae977806104be09140fb81f9277205ec204829b023e23bc83c900f00763faa83ccaef006641e28b6c4e510820ef2855c4e5077d40464aa9010a0f701b410b89fb20260304091824503ee4ee40bd90ab20f545ae5f98c2b058e) (ReplayFast.packedGroup 6 0x8e4b4540038dde16342c58ed50aea1a8c13196b500055aee23f87f30eb2230ab5cc23704721cd439b8026ad6f01c478089f1209620cab5acefd057a3c52b59c2b92d623c02825d04b02da3c02825d67705721bbc05d859120955ac619d95e4ad5f4e34a4455198ec25462b56c99f06a25ab28c4c74d07ba4622b56d2a5052d038e071890d120d5aae953936cad53122c23f8233047204240868049068d149e2a38526ad4f011c08356a590a60baca15416982d200fc05b56a3846e08e4131807d004d5a86a0e85fead2f0dbc03a941d2d2d5a7e15d8092ad3b01c40228ed50aea1cac28f54b986b61dbca5c569b90220e1a9f7d3ef208d52b611c823500d652b478056998e7e0afc3ce56978de24cc42fd56959e02212c7955693a52e134a7a5c55f0ace3d2a998c07d266154562b28745058254524b5c96b132d5a4642285faad1f1d443d5568d840e19f4aa3568b8e521cac01356778eb601142c39676ace759cc78552e9a5d21422b44c4fd0bf54c8e42187a89dab08dc11c84fb008a009a761c23704723b0c9918ed4ad0f114417856858de25a0e05185faad031df43d4566ba9ba1a9276ac02b00623b527a4c77d1e914d8e78585471e193d2616c87a89e8f4d8c0724ed1acd62542761c02f00563b421fdc04d07f53b062f68ec10abe154c7a34ec19d8615147604ec59d8a157c2b28f489d8b3b142ab8ec0acff24140474f478bda3d1a9e9c04f27a514a602e8528acfb1ee49c9504b8cda08dc11986ef209606c2b3dc75b2ced59e613f8344acef175428f540b846e08e4a0554fb812653ec4825675808a010433656739e1a151478a55278eee549ab38c509271a024ab37c6f92c61512e33a840900b2080ca25566d8efa0acab35c9a70a1959a627e8602accf12c42694ed79dae16f42dc8ed49daf3b5c2df8f48accb06f4125535b89464d6a8bec78900fa45f2b31c3f7050d598614e844b05f1597e0d3845104511f8e3ec87e30e7559763ad87590cd5596e269965992fa26523dfc7bf0de5595e13282630701595606686f2aca74b940239606aca307a40f780268a6718dc3f3864d0d86143c299866b0e164d42b27c64d0d8619b21fdc3fb2c3959361878386ac971f843eb873aac9321f4440873aac8f021c0ac5645898607c49a4564389860774128564183be4d22b1fc4c303da0942b1ec4a90fce189c2d388c72c774cd42ee5639927a1c22b1bc7092c6b0554490c92113d11e7e04581588a671e7c2998596ac6704041215631849e0cae49e8704864f0cac2328326ac5f1b14b075499a932180ab16c627289d20d691e8fcf0a8e493a04bc835012d58ae09885390c0158a6151843aac4f0e5c0bb56258952230ab11c4932b9545a67c791af057e45a2b10c0fb2c29587e3149360ac3b1d84146561b88960a8c1785619853e0e2640f83858712120c1c2561781a658560d0823cabcf1284af35613853a10eab08c8e12c1b203cb06560f834219b2a5fc29d297e0e0ab06c4c911ad582e07d92e4ac13237438a560789521362b02c4a925ca1764462560381a6171ab00c0fb047957fe1c382d1071557f63c382b0abf712ec1dc55f987821232970c4bb25c157de3128710abeb127446255f3893608faaf8c497089e13aaaf7c075055d57b625f95eb91be13aa8edd1d7116e476aaf4c5af01a1579e0cf8242abcb1d7414455cd89765732af1c6670e255786437953cabbf239438a55dd8eba0a1aaedc29106b9576631d93ceabaf11cc1f055d5910e2362ae9c2872ba31d843ae88c6ab9f03ec97555cd87364a4aae5c2ff0651572625488c4ab8f169c2ee55c592ee25a2adfc96712ea56faae1c4d108d60f82ae0c53b0c0156fe194847307c54f8e47393e2ab7b1f1446355bb911e1052ad6c5af2b591f9615493ba8fb71f943ed873aab7318c438b55b7943e22ba512c701131e2892acbc4a711ba131446288d511ae1f7cacb55b5898a56ce40688d6ab23129cac855af81ea56baad8c309072204dc40f84c9070d56be0748026ab5b04ac06855ab874609e417855a9911e4b1aad3c797115d569646e8712ab470a3c20955a192fa2502acfc75f0a3d567615892f910321802acdc783056156663188710ab2f1dfc278559590220e0aac9c3d1030d46f615d91bc944f266c513559191ce55caac7c7971061563625f849911be13b4ac5d2e5067e2312ac4c8b7068d561e13c83feab0b1934351558381f24b92ac0c5370e7555fe1488412aafb1b3c388557b834e1002abcc6cf27d155de03a8026aaeb18cc38a55738fd22312ab8c0fd06955576263955caadf1ab4384556d880a55ae2438346aad312fc47284ecaacf1b842e35565835a1362ab1c39b097613b2ab0c1c10829557e1e18984aabb04cc94e555b8d9e1c4aaacc6c10e25555e3be82b0aaab1d8414345c18a061702aa9c04f29a155460268284aa9f0a741c0554d8eae0a1a9acc0df023a093c9ac954b923a250aaa4c4c1293e0e2aaa3c05b0aa21dd404a93830a51551610993b8aa87010c1445541aa1e16040f280b8aa1f1604a87543d8eaa50f294fc073253d54fe3ba8296aa7b06041ea553b8f8212321bfc07506fd54e63a2802f120a240c98d92a513b209d4823849505fe54da000c09520560002a9bc76b00b6411c14c83c30966261e1b18971130d54a63089528907720ec3d5547ba8f6)))) (q (q (ReplayFast.packedGroup 6 0x93caa58156ad071bec0de824cacf70e9c276566391d24bd2abbc1352539553e260954eaad7132c46a54fb83ba130c21a54ef901a0442a5ac279068d500e1c18387018a55da71ac49f2ad60ffa613c61102a91a2e25f94031d2653bc3458cb10d925692345c68b097e132471a84cb1b16309c08e84c51ce612ac23c81bb0492250c48e94b48d1753bc25f868b1d1e500c7498c270c0a184474a88e10d821c3aa77c4bf0d163a3ca018e93184e53bca7d8611279e3a52a7dc4bf0996362c25584c91c6a309c08e8e910df6093c4a1891d08f252d2a77c4cb097e362c25584c91c6a309c08e8e910df6093c4a1891d08f21814a5ac15501a6090469a468b897e500c74984c91c6a132c6c58c27023a169c312868b26c2502c4668714a817502c2ff468b890a1bcc32484bf098a39cc2658d8b09564c8432b8e910e1e1bec0e688cd049e17ec4a0888f0a42273c3455403899611e437e94b528060902a5ac4bf1a6952a63f888c4a94711e412054419202093aa1ac6272939500e25f8d8b0956132471a8c27023a3a4c37c824f12862474a0184bf184e132430286190c1e3a54747880d2c5a169ca05d3b100ee17eaa01c0d3097e055461353fd8dea1c1a9fdc4ad099d4e8603782d3016d4e2e02182df2d614da602483430519173e2e786f2883300c43a193fb0ed200c43a186b527fa142a20bc41908d6105a435c3dd031d06060c0886aa08f016c82353658af605a2991d50f0b02412ca9652ed8eaa15cc9b2807d1456412e2d39320a05b1df416d95210c7e1eaa7adc6bd0d761ad47534f559d9a052c76d4ebf9e023c641198239067e3afa7a8c3dd04e93d3e03491849e970b742004f45807a53ba7a1d38b052d3d0631193d49e6f17b41c54f2f9e023c640238f2e9e6b1d3c01e8f349ddb01a47764a1580d2285279ad40307ba4642586c23704722c2c58680269e671fac0844f31806253ea77bc01b27413b8e3dc8ee29ddb1dd4a544ee7a54e2762771c47f1dc223242784ee1890a12243778871116e235276fc7430a113b6644e86a89da715bcb3d4007800e3c02763c04920953aee3a89322800f3c6475d80069d7f012c2ed810e9d77211c3a882b9090a50cc05188d8800f3c64003875d05720cec75d96631d8e5ac40288911809a19ca003d6b300063ae475f8007001601d476f89110292052c7978ed892230ae47638ebb00063ae47698eed1d7e3d54003807d1e9e19f42a88f33005e081c02c9460800f0ae47638ebb00063ae47698eed1d7e3ccc0178f55040e0164377942f1eb61a9477080071206024429f8551145a3d3a003c67f040e016415c9373122224a4a208f4f2662516c1a8836f08123b7c00381d29dc3000c75c8ebf04660524a5a8edf0296053c76c8f51067e17640864ed3846e1bbc11a8079262e109c97686a103fd3afe1608efa9d77000c75d8f371d7d3aee0018ebb1d8e0ae4b58833b009a012401480511dc62134a518eb71dc23d1402b8f4b1dce3b4c7a08f43041226740a594349dc73aec15c800b283a3bda763c00305721bc47718ec71e621d74b58833b009201442ef902d1d765a5c79a4ebb9d763afa79ac6f11dc63cc415c96b100165a82798cec700063afc77182b900063b1c79896970de23cdcb35857d0bf93cc67988ebe9d8f3b8c00182b90de23b1ca0593690ea23cd2a05c2b908fe1d7419d9663118642ae42590aaa6d30ae43788eb92d2e5a8437893691d713cbe119823928153b1e15c8ee32d0a5a0c19f82b91d8e002cb588ee300063cbc75c568385723b1c00596b11dc6000cb41968b1d7201f403a93d4ad170ae477196858ea2501cb42568385723b1c00596b11dc6000c1198239021e3cbc75c875120593cbe03a81709d8f3b8c00182b908fe3b1c79796b106760124b31969511861394a33c3b7026e05c2816c84728ce40b2797cec71dc60ae43788f2f1e6b501cb414f2f8572000c75c941d1dc63bde37896970bfd3b1e00187510eba3bda75ccf2f1d723b1a77bd68b1d6d3b8eb48862f1dee5acc42682b91dc61d7419d942b05723c5415f8efd1e0e50bcb318f2511463c82771d6b32d165acc15c8ee29def5acc15c800b2d625a3a771d6a51e693b7e77182c11dbd3bb677b82c11dd95ace0018eb6ad23000c75b884d05725a4419d83bf1e0e1394795569185725a3eb4596a50b1e3cd6b358f319e6a0aec798568b9df60b0478a4f379e8a0b047984f2f9e5e3cdc15d8f329e5f0afc1608f2e9d773d1415f8f349d733aec15e8eb8acd7211c3be968ea96b08e411a836f028d50de10980b2a8170cfc083504b8eba0d0c14449e78efa279a76ac779286d000e78382b9000608848258ed5285e4d9c11082170dde50bc35286f10ea2543c3be87a901465a4276ac003042e088415c86ef1daa502c3a885812cd6543a76ad40b057252d476a8f00a96b0ae42c99684a0970ae4035806f00e2412ca05c2b91e025ad4a058efaa0971bc4825400380063c02825c0a30c05000e15c940b000608dc11a8ee900da07dc0fa842b084e3becb5a88472095502e02196b0a0971ebc37785810b2a1a82001c003008201143778f2b116e19c2816c8470ea21fca76ac8470f5d0ace42387512969000e0d982b90de2412cb598f0113e25adc05c902d0166502cb5c96950006177c76a87f307221ea415c940b05665ad477d4ed5846e) (q (ReplayFast.packedGroup 6 0x1844b7057a18fe20d1c17e97a106b95e663cb92af2aae43cab74c0d302960d1417e835c8fab1f5488856e1add205523ead72d07ae05246a88d311a2e135c4c88997252a25bc4bc891d2fa60ae413c96e119c25e8cbcc90bd049206ccbea87d51a92184488181570c8e04fe040813e8fab0c542d987f122121d24138894d0fa95f5618387f706c55b8613c849f046a132cbea848d07820f34beb8d490c225f6c1a680d302aa044c12c82532dc23532bedcac5159222dcbed57d789962b1456487f12fae0d32beac4cb158a2b24bea57d39a2e34c46a883bd2fa633d2bedc4cb2f2253f4becc3cd2f515f5e08197a8afab121c1fe819303465ea2be9c2910f2e46ccaab91d4afa3236c24f9572af9f4c7c4a45731ae62555c81857cd91064b2abe5c3cb2d715f2646d92faaf8f5a8468357c58fce2312be1c8db26b55f0625197bf8fce5ef644188c6af77221cb8357b9a5f60ef2bdbce41023a3662bdac21b26915ece187848caf6314b4300579f834e0f34bcf57af84ce5d62baec81f2eb95eb6186848caeab08c494a896f2eaa2612a5dc1db29755eae03580b6af534f0494e57a7af32345abb8d7711c9d5e960828242af47338408e8d16af43132cb7452c5a58a250abcfc1d5030d4f060a093c0af3b1becbcdc4cf252e0932bc6c97912de0a44bc6579999c25e3c6a653e58d8a19349f2579781161e6c163579588e60d542095793896e093a09ec143027908ae11b83cd256904fe365822a827304fc09c579184fe068c2015633835258cabc7c11d096e5bd2aced5ef2b395e36abf847306b95e2e9d8800b275d5e26287964eaf0f065c0d48026804b00940fb57858466169cbc1c86d0bf55e0694b8248aeff21cc456577d9ace387c646977b89625a4cb4153b389424ecabbccf0125695dde94b824eaeeb069c20157738f720d1abb8c11d1b4d0ade15b807525395dbe0e0820caedb0bf424650b1838242c2bb5c48708fa122c4895769999207346355767890e11f41ff41398272009abb2c193004d59a627f9668aec74d2496081faaec332b474481bd1b0d21c61e78870aebf0ffc200804d05112eae47e8996927324e44cc4ba7974e2eac39d575d89925c1c18481452d2e4c3c98b838a8687127c0d682430686100abadc5ad0f855d661e68026aeaf127c95a92d3079e1ceabaac35d08160922ba9c0d304855d467638404ae03226cb80574f8dda17eab9ec3832e7a0e1a436d0d90de61e14436869911415d36187838aae97132444d889512255d2689990c3057a436aba3d031205e0af481e4913a5a6244c24657458782121c209828f07155d0e25884ad1b0d5d060249192ae5b12bcb96573f851e105ab9ec07528755cee12084d9008e4ebab9cd0332e6f375471d8e792bde4abab9ac27905e95cce0d3845cae6340bc81e82c1057a3d94b8a9030ae5f3fc4877814d20655cb62568e30ae5705447f8530789924c1ab94c3cf09195c9e0e68248ae4b1c9c39188a0929b27fc4a6568989fe5a22b84c49f2e115c8e03c82b6ae435a4c9a9531fa63e1fea994c49f07ca4ca2b8fc01d03f55c7689d85d904815c6e9538274ae3301ac129571784821764877571580de0abab75d2fb2dd55c4e239835eae230eec87e570f8a1e1772b86c0cb06255c2e28786d10ce55c261a383e509195c1e26588d8ae0b06b4121570390361cea979c6d10a1e4bcab80c8950e755bfe3fa882eadfb193c33556fb861a52dab7cc42b26915bde13a92a70531583e368960eadeb1bec12756f3901a2362b78c62326ad5bbe3fa882caddb1294082834aadd70ef487e56e982264a72b73c11d03760922b72c815296d5b8e261848cadc306ccadd516580924592b6fc6372dbb143cae3556589425592b6dc1cd2db31bec12656d78fea0d7ab6ac5310c015b4e1a4834d06120ef2b68c269064d5b3e1e08400ad9b0d8c4b78990ad932014404873aad4709e417d569986120d1aa94c0df2c8d4d6625b9358a7db185ca9453b58a824ed238cc5410e310b2e16593ecaccb5b1cb6444198a8a1062435c03910d540b62c9902c9e9f152c7a754b980c252e2b2ac76b2d3158f611996549d8b08ccb1e4ec19d823b12a42c55b290951ae3c4946aa8af018ca2b51858a9646129c8c0612721544e2d39512a5db5a8c9764f518e9a3d42293c05d0a4d586e050961aac5f1934b17558b8df65992ac3c4a72b1500060158000a9fb127cac350098ace4022a6ac75529a953ae02d94fca9af00d4a6b5181807a460220ec183083950260259408916b1adca7547b7916a1edab62c38d2d894d960389364a9b300f4a6c566b85aa59aaa9fc0692a7d57b624e95eca87b1deca1e54278aba509aaa2c06d2a894e1e16e938693cb011c4f252d584664b529b4c75d26d106061f78180ad4713f4b51516780a2459aa96c58d2a5928b603e8a2ca78f01449e356cb846612a446387ed0fba1bcc329873aa93712fc9a2949b11a95b26088956b25561dfc45056c7897a5902b62c4c910360a8496e56c38dea183438355d7abae0c8ab60c2412ca6042ab5fc4d9048203140d256bd8356090ab5cc4a3034e220c20056b7853a4eeab59c5a70c4a17fab50c493099d5a5e263814504a15a563c286990a79544ea8985dead231be435681cd0d0e4a2436c832aad1f06ec944568b83e25492b42c6250e1d4d069a0824caa97) (ReplayFast.packedGroup 6 0x12fcc2e5877a93a177402593c2add3052413896e8a7634ec400593c2b0eb16e4a6c58738c2e0562c38c795106161be3e288c491e323c404a586d9e02412ac32d70d091961863ac875310ad202631385ff10121cec3f1875f0bb91f6640187d8b0bb238cad958319ef2435415f9106aeaf06cc1064271aaca09c2a10d58721f9288e3bb983087db0fe4b03427187da50843f787df159209c41c68f0109925d5a138d8631a7650843f48d5111064b2c6a486111592617462b8ac50fbe1fbc3e2814907da09e424f8d17095e09c422184d71a6226444cb929511fa5b9c4168ce10fea132c46c929d308a4d2409d8a2303f61a5c013864d035e19ba138cd5115922b1413c82b9062a0f5ca7e83c1079e0f2c39d8d3109ae443485e91031322265c3a682710c8e25e447e89490a7e14bc41893732202228c9cf8412aeaf5b14bab4a2194422652c07c4c507962204b249701301d61761f6982984f211444419774afaf191c89d53418df64d02b40c309071a0d1a95ac81330b928663c682f687db618c0a483ed14324ad4a1087c50fd20ef4beb92b708ba50ce1f58d3aa74b0aec7f752b5893e581c1fc97f6a0f34ec400593a49433286495a83ed30c63c0483c4a19a56a0fb4c31849f1e02508450c960725ca0f9c19a848d098a117250cd4210fd21fbcc318f01256a0fb424f831507ae0524c1490f908ba0f2c262848d308e0cd485d84051fe21d3401a827712922864b40943319e95a062049331292e109cb4090ed21f6423487987690d02218c4485433a176434c9b882bb28663ddc21f804122c560a6a1088b721f95ce6b0383f9118d508624f97bca56b0fb4c3183eb088a3754a2c94210fde1fa47508797256a43caa10d86307d60fb4222942128b15cdea2d8602a8b339e46ea8e3b2e6e5ce4957811d055e36440ed8252a37b51648bc91bd1f455166c3082bf05824572a10c30930c94c4e29686a287db127c87483ed11065fdc67a43eda1d261b41c983ed0fde0cfc9728d510f2e441c95ac7a90ef251f21f6d0e930da3c1c26492b507da127cb0383ef2fed0fb6c3690e91e0e4c4c1c984c9256a0c2424f8d510f2e441c88884d7132e24744639109093e22041f6945928420d3485e910b21aa034c15d882502b15fde972833f118d4c4ec3692fd30c661b4c378f07256e39e4c148cb71b225fdc0dd908f00da4c4ac37d86307d64acc69d586db0c6052487497d1077961ae15e90d4b0533754c148cb6903b2074a1d8380afef618c0a48dd5196e39e4bfb8d908fcb07843f25869aad604443bf9730b0cf208c8ea5865893e0d1c1fb88c6b0c7237c9ad5847893e0f94c2358619f1a0af47c9585f91ae23544099700b0bb2064b24585b893e22043f788c0afef021c0dd908f2fee3de2c2cc52f0c015d6e3ed975b0e75615e40f838aae7b207ca3e87872e7961562a28fc2b0a717e43535851879610d2c27c443056d613604486bd041d5c660369718b09714d4ac25849840a3db2c23c33309193cce7998344b08b4d24039929cb087127c0d480ff04856106059983d0082090ac1fd0d320660d6c87b583d807e02cac1dd3c104a13f9e7b38fe702a24152c1ccf671ec605347cf58378b4e180ac1ac06d03e960ce9bc87a930631de446c582f852246cac16c52d0bf55fe601f80b49f2f5fe47cb582b80d6051c00689f0b053021c7bc58278f524de43bc88d2abab1fd4aea58258c2e608e3ca882eb0430c34bad57f7893e01b4bfb80b2afd74d24bf5929cafef09fcbfb581f80da07eac0ec0070919606e25f84ea9c6b0a0471a5819ab3657f44695817870e0e043c1981580de50ea7f5c06f1fd5604e1e0981183121012c07c2a5086d5fb626497ecb01b0f04202580b83761052c04c7f506c5601e0d99348b00b034cb82580381121af41085801898a2274b7957ffa92e566c97c82af2bde5ff603c9498aff7533435157f99f220af47ed57f780820ff215bc4cb056d4ac6088956b26924a743fa88870366044c95857f5913a2362bf9c38b05920e1abf8c99109ad5fbe2498d06afb31204bec47d98fb252dabf6c81b102a5d5abf5c1d527810fae95983eaab832074013813d2b815fa63088eac94171e3c400827506da282a3cfc60b0f3d5d3eba786a2afcf16b440987c2afcb206415388d90ef20bdabf1c11109964a742f8913aafc35a844b59622afbf14b42cc57dda52a0474bedd7550dc6093abebc00719e90fae3ea83eaab7b1bec94c47d5888a5f2a1f5d7c30faa0facade935aae634af427855bd894611440a495bd077e354467a879721e651f43bc94331d76220446355bd88a2135c4ca88fb132e23f42518d5119ea1e5ca3e8887115621cc9658d490c2256f4ac743ebaf861f54b9883eb26b55f4e13d83fca7df09ec201506ba21242f41908ff287d743a40d38d51094605241df97a107d622dc20043eb834e0804bd088b708060ae41a883eb27160b24170906b21aa3de4883805b005a1e549f757a189465ef2b98d7310fa95e664559791910e51f2b98d0e9093e0e3444181a72f22100cb5888c68fab5f0c3ea814907765cc42288d511a62345cbcc8cf4ae630524b74c3bb21d15b86441970a8fab5f0c0a487d508a20ef424f972d09ae26444cb896f123a258c6a88d311a2e33d41488797058a0b0c13496e92dc25e8c95795ef2e615b8626597a11a92))) (q (ReplayFast.packedGroup 6 0xd9c1f787c1b0d6441a012c2e30cee13041e584a304e205243e080250882110c1df8f01276e220c87c88c70fda50cc1b490faa867228cc1990f2a76f052433b8025088609c43e08441077e4eda012c2e30cee13041e584a328665c6cb5b829d086e009497483ff04fa3c1c1b452e98796128c43e8881116e227444d88c906d208d437782370de207dc9428ef686d34af4ba540259e0e128c97488c3118a1f7487482e30cee5c6c1e596b728661304969848d06d2603c9cc935500360092974c2e30cee052413884a30796130497498a2ae37052413887c12bda62daa97c883262950cebe58676a5d34ba408398bd047254ba974c049008e0ff23e0c8db04e2128cbe287c102920434803467785c64bf417182712866618c33b92e509924ba46708d3b09625f1c4c892952e3611746988c570376207c2d382490226180caff848b10d95c6e138867725ca0b8ca19986319c234ec25897c71322264c4b389792fde4ba426484a31e0e220c46387c52e36620c6988c57078206eca3e888708295c6e13897ef20965df2974c27130c650cc33b92e505c60d441eb87c1316a3fc422e82dd05a20bac17482b91fda3fbc7fe971b1ec10fbe2d984a306a20f5c1f783fb116e0d9c24690bd221243541b4836b0e9240d488580610f6a1dbc14b895713fa4c6c3e88275104a00f488185d721fd207640f92e88cef5594bdf84a305c609c40a4810d1106231c3e287ed0fba17642e986772f060b7440e84891e5e1012bc1c14904e204342518883118e174c2ec82e31e02207640f97828cef1324c5f86771e0e2074b9492d32786205c39d82a107155efec319433094609c40a497bf08ba62dc87488db319f594c0a495c92f8a21349ed93af22063de40a79034af7f50ccc31827109460524086845d2f7e62dac66c4a311855ece46f92faacc712ec1ce9662a8674acca1984a305c609c425d844f25c24a4c44197b3118e4c5424483cd034e412c20196b10086002c0ff8222af67113c13892b3316954bebd9952eb197124c1924f4b9e961012986c4c726196326301852d0c8d631e2498328b18b1eec30150ad837642b2c61c06b0b354c562519315118d5a9e200804d07fd54beb53952eb1830054005810ab17f00840098106b17b19dc083823909194e8601f93a0a8b3052408687c128b162ee2f186ed0ce11d863b0804307f962e60448f80ae37411c3a2802f2e3562de1df90e8af0b207cbc258b5829204343e08ff2ae6f5cdc1c558b3902258b2c58c1452d2e169c40f947d315f17fcc1b862328ed62b618780ef2a1162ae3ab8753080562a629697fab14f07040dd8da2b14b062412147338e661cb445058a18a1e19b2c1cc78711410dee464837aafa709941318382a6ff04f49bf57038b5a4c823b0c3fd0ec20a221bdc37b086d205e40b9702af7b1934361850f0cd5079e0f681e7004d0fae1f596e980f20e029bfc3852c9a0aa401352e990da180a40ec0470092100a33bc487061e041c02397d287d720741c342e384e20524b7482e30796110422183b51e02128c1f5960725ca0fe4463867722e53b4645190f287d7128c13896e902920b8c2208443076a3c0422283cb098a12341f58ff10f82220c46387dd2e1a0c4c819800d002a052c0598f7687d709c4b74814905c6110422183b509460f2c78084c5091a19dcbde42e384e25ba41eb81490946629c1f598a107764ba49728ff10f8216cc22e82b905c63ddc0a58151005640cc87788831186231c87c87dd0baa43ac3a5970d26fe42ec7688274a6ff3c041f282e5091a43cc465937e85c709c497492e52dd20524c5398a107763fc43e083eb08ba0ae42d984a307ae0b5c17182ef21a642ec87980350e8a09d44a889a71106230c46390f9114622a487d90f111921a4c87b90ed1e9e43bcb3b90eb0a8a5362974d5652dd2629c1f5814904e2117415c98a10776128c1eb810d314a3ddcc1c90bb110600bc2d988c721f2176c2ec874d21d64ba487758398292043425183f704f6231c9e185d930714ba62ac92e904e962960a48271021a5ba4c5383eb08ba62841dd82ef007e43cc9e181072732005400f8021019202d4311940b0bfa4ad42bf90f9115243c2c50c2712dd2052446d98a13149629e25196e904e2052422688df097e629c27656f18b4e5bc27bacf831eea0af47b958a7ab660ee2c52d2e5094609c4be298a38f82401ac50c4a307da5f14086589f8fce50d2c1cd033029e43ba9dbc10d1fe21f069db8d0687db0fb4b1240cb81961f02a2ccff109ca401a1f5d6e904e205241f58451076a51627f3d8391fce052c0a7901eb13b0bd43c68830b13708ccae498690f720442c4cc8c50fba61a2c02c4a13009625eb8c80b4ac671284b195561911e5582c4ac64d0ce219bc3619448b127195437957a9a57a5ea2c48c28f08694ece44193b2adaf0a3cb6b588f928224dc106558181be309a5cbc5ff0c0216b4ac04b95972a2e5c013552f8ec254bc1fe476187fa1d84200588d901a169c313940ab11725ac194588980f607ea404c5a70c4e17fc4028808adc70f2cb715887841a62160c49606b1070ffc246826905fa0c92bafc8a310554c561ff875d2ebd0bee17982fb00de4c5296fc46325bd620633b848cadd3618c9ad88db2dd161fe3f388c6a7df068c9f7587d80e607d2c3dc087042161e60cd8400b0bb) (q (ReplayFast.packedGroup 6 0x9641f782690692040c32893c083174b2c11a85a710d221cc3f8844b03ba0f84c6987531192062a182c80d2e0d07260a990fc8317476cc3391d882a74ea4123802502920e940c58ac3158e349468b8d3b19c25e8c6a884af0922054c6a48611039234c42678991132e4a54bee891d04925b9c1828c2702ae01640e180dd11e214fc323910305d61e5489941c9848e0e946a8818b1a2e5e8c0a98d490c22009469293a91a7612442578ce1062a102426284d5253226444cb86fb252a25bc47e8d4d0492227477388d90be24c143fa913906c220bc3ca89da82a7009469293a91a7612442578247074a35446708ac5158e2b0c56487f1259621cc26a92991322264c4cb86fb252a25d448e8d4d04925bec69883c307de5f74b7381c303920f8c13482fd060a00e41a680d302a55bee262889d11b2204c40c9350a07b4b2c3f888c911325bec9a84ee7a06a410c17482d105d60b747b29031207a40bc02d802f0ee63b9c14c5581823a3b6a48fc01f0032051a1f0d8e106fb1314c6a881311b1062e12383a5275200942658d251a2e34ec6a884af0922133c4c8899712f224740c582b71a6256046a4861107c209640898c2702ae034c06e80d72056020469284cb1a62124425784cf132225e412c8113074a3544100899711fa08d448f88c70f8a0cec1988831091a1e343ca837d05ee350c37994e32f6a17ac2cf491fb1b6124425784cf132a23ec4c8897912de2b1c5618ac9099608d49698873116e0fbc134834d05fa0c341b193510fea5c1c4438899258e22b46a681c70d6223c21f0c491095e133c4c88979099600949cc934903664b1c22c8887220617c4b83418b9a76009469284911a2e12bc267899511f6264c4ba899112de0e946a88ac909960524c6f8d490c22247c06e80d703160774225825331a6044cc4884cb046a4b4c78b81dd04a6636c1f088c6831734ec0128d25092212bc267899711fa639c4ca88fb126e24744c8896f158e2b0c2658c5727324d24b22811303663534bea81570d6a020c106818b11ea23dc43b98dcb1cf1fe43c7882eb1bb22b4458876711121e4c4c55581a5961fc4265823531ba0cbc2d398e482a7054cac08154b1cb1bcc32e85e29e2f1f7c3f7970087c321cc45b887f07c20f8c13481891e2d634e129811331a53c5e44388c92e0222b418687c30d560d340668f170451636e265823525a6636c462589188e60f04c48835cb1c71b4451194dab1c32324b7d9700b1a75c1cc69843ab1bf132c503c235140d63761be9472a75312fc12388df19ea12649d458db8fbe61a2c6cc6f30ba219c2c6bc4b32abd5dbe35a976eb1ab1cecb80881911b1634e14787f506c162d625387f106d24b2ac51c18907bd5fd61e98436af8f0e3414e84c125b95db624493a2adb71fa447495f4ab03185c4784a07a5a6281a96cc64d0d8a538c35143ef87860fba179c26104c60bca967c47307825b6a503c2350b4e1bcc95e92cb0fe2194432e8a070bc53c5e01f8108940f040c07881e730751ece25e92d88b935db44c24247848e341a18dc7c51059091e2e48351004a628cbfa8cf515862b1c6928d3b092a5f1c6708231096213544c88993132e25e44b3891d11fa132446d947d103e354444387b31a620f0c96384130392070c147824701b603544778957052e1dac3b7882b1e3e0c6a123d295234635340128d25078608c424a92cf0226091c1c583851e2e0bf450352cfab0205546a486050c2e169cc168d428f67628c69d80251a4a172467a97c7092a338425884d513224a54a3e8ac515920a7444e8d4d2d06315c22587b284b3094c12c81b32b52353278bc4b5252a25e44c2824f08260bf49674a0786523c2478f82eb10463c5a4acc99112f24b1c69847b3b16a4354204835128fa207c885876f052a256450388010f661ed4b8087ed2211634644e947cb19f06f410648ff91fe135a18dc31b1309247e26b891f273162f622c90e8b147237cbfa58838f8a61ae43988c6b01f176446357f5a5f61722be5c7c52be95f1e97e85c8a8b30aac1c545c99a0e345c2e4945905fe00946708d252f4634ec25b84952532135437d89911a9a25bcbee83631a621fd4bdfc4c52fe913a625c844709d1172624e8ac9158a237c25f88d711aa20642e4487790ea21dc3905459a8b2341a1b2c87306c95e0e3f385a730ed5166a2c96f991b653baa2cd459004a05241dd84cb19ea349468b8d3b05fe12bcb5090e913224e644b7897902260d8c3fa9707110e5be42258d31300e4b1ab7cd6f908b1516624e88df046a12f4969989928b212f424e95ea86f70a74aa78385090e0deaa80c0692a0254fabbec9912d415d2e25896a0ae370f44b5b437d8ca2193c1ea40cb86fa032ab6dc4372cb70a3c1af55a3910e568aad0c1e5113a5002a19c3d109194ede3ab828a86cb09a41f0436186ca11b41b052e9acb64b1a8d1c4b52db519de0e686fb082a568412643ef899e4afc1f0436986960d1c171c049234509c600f8011021100960a4827105c6128c33b83cb098200941199607091a0c3cb6083ef07f2231c3f6836928f90fbe251802505c619dc26083cb04664acc1f7829d086e444497483ff04fa0da2974c4c107960a7421b92e92d6d0fbe0a4827109460094171867709820f2c119848d061e5b0497292b32c0e4c541fd95ed21d242f41df98cf10a2) (ReplayFast.packedGroup 6 0x340058146b25f5c1c265947726915d960239764b25b098c178592b896e38dabc6c4af2f193b5e76b8f18b25342f41909108aadb127cab6592780821012c92c4c5112a5fd2c90d035220605347f94f659eca64847fc814b1efd648e06082bd297164860a6814f1ec1647e0388043016d647649e824c9ecb40e47f281511ec90cae37c832b0499646e06f8cdcb23312c4bbb5917ae022362c8ac8731441644e1e59172b223068c0c993c0b21f18543038bf0b21b1aec35b8c74b21715fc3d8572b890e11f420251d5a1de5cac7bb51b3a3663e667cc82bf23a93b4676890f8b2134a54bf8590783be1b2c351590581be33faa17d42f0709640e32693210bce1a8ac80c3f70ce5288651084d6b1ff4a549a95759894208cc96997590919470614891c0ad0f09e4b4358fd81f609028bbc6f9049d4086810832122ed63ee37c84b1288163e625b966eb1ef183c6ec557f896655fac78c6ad17e558c637c84b12c6163ae3768602b1d3263c38458dd8d7622bac53c6f72699626e35686b71bb5626637b8682ae3f0054b8f5551896e08c4aa858818b4e03f431485e0b0e31824c38587d8bfe1bcc3278816b057132cc4c56278156589ac0dd33d117e23149a884791032235a771c7dd0fda169c9ea85ff0f021cec7718869295263babb0c4c32aed59ee09a9398963f12fcb3d4a5b893a12fc52d93451026206446a981b163e2c6cbb0581da17a5534883581b800e60aab3dc4992cf5606622495eca92f08d4a4b8250af73259c19257b785fe0d7a003d7cb000d460e1359182aee34d444614a5b94b60eb425f92f4aed31ad40de988f2d05296e9a288191026001452d8a572ec312fc46a849d09e15bae0c484d8ab0f12f4abb5551a52a25e44c2824906a61042212c3c326050016ac3800502925baa002c0052aca1092a56d3d92aa2090a216c42d06cd10962128005295a57ccac3845a884b001424d84bf09da001424d84bf04662354ac392fb02920ee421294acae8f08ccb9856c78342090aac3d58721f94eb69d69760ab0f5b1c00281492b0e4bec1dd56c7800a5894ae484a9097e13ac1ca83a1095208cc223960725ca0604c40553b897e2352212c425048152b6002844d8936606a1eac447089a0f52a4bceb909194e969d2987ca75b629cbb4535d897e4e949a288d501964eb2997c01d07a254ea974c4cb046612a4969989a833b03fc0ce8242a0f311648884eb9885e63a20c1c4ad25d1001600290fc81173fc47bb814b2065001600282b902925ee4c6e8eb9065a0ce4c78838f093212fc00282b9004a41e422d88d5057212fc012932f26ba3cac246886f07aa003c1458723004a21bc1ea88a103061954045935f8d964c4a045c017001e0ae40a480b71f16022cbdb9044a6bb12fc0a493a531be4d1424685f11d9a52b478881511d6d4cbe25f8235289a599283cd8dd1d720cb4c788499097e3cac246841f11a93ae6c7898dd071e126425f80050572009412398eb1d72606422d934511aa1dfc409932f2e8e05249d285f120f2637cba4935d0f8a0cc4c0e532f897e23549a2877f093208d49a496c72cca4cbc437935f11813ae625f88d531e2112400282b931d66374123838f093212fca4b841f0856226c9a2934910263ae4ba3d7472ee21e5c78a982ba5a65cc275cc149305617c483c8eb92e921234198935ca74b007400b8146a6bb05241a6935d1eea05449d28feca6f74af49bd58f1800a0ae40a498f12f7163d62fc85f10b2d63ce2f693448007000c1a658f1b1ba1264c0d58ef91aa63b623c88c2a04740647b182bf2045626611a92d3313163ae25f849d304e1d4c3a888c0b1d3060cc6f58e188a209ec05282f0b1bf21bc1ea4677896a19dac6ed2fb000a0ae40a483b921f9634e0a18384b19309ac6ea571385225c4cabf58bd84623382b8dc1d72e3562ee08e97dd184d5e9625297a493b712944ed56bd894a03fcb5e5891897a4d22aa5c11d2a95619eaaa95dd27b24f1caa898baabf757ec275580baaaa577446057dd81a64b92bd3c26b21755e8e1ad91beadf712441f143018602035419456e783664b1ab2cc1131dcd57e619f83baa9531e149bd53a9910e22b2986c60b02b14c0e17f849511e54b061e1980a85f71c8c3ae82faa3b31b8c9a94ee7b19217fa503c395074262024edc1a12f49256625c844709d50f864b388f307b60c9212cc23325a64b542d392c12f5100160028cf4848f129ca544005800a4ea412383e112b20e3469d881f09920c2496e828f28fa009412c974309a626444bc84a7110e276c72a8f012bf2104a4edc887004a09641f78d3092b3207cbe343ef878612b49fd965908250f86123800506120e349864259892234920e4d29727f5062e253848c800b33d412384a70009054e08e95bc800b4ea4012814902a62b0c5638d251a2e34ec2578491039213544c88997252a247447e818b19c25e8cbd38f012f1e092446d8d51209635243088c2731ce43bc0ab930301ba035c323902b0a5614fc4d689b1136a23bc496890b038606d4002418ba75234ec68b80251a4a124425781c909aa054c12384cb11b635440c58d490c224e649a490e921de06cc2f89707110e10ac4ac418b804a132c68b818b140e62f20c5d2cb10e61fc446d8d511a76009469284cb046a124425784d5132225e44b78ac51592169c379818b1a62))))) (q (q (q (ReplayFast.packedGroup 6 0x1564919523b89fa13ec91d85472499678630986191566676c51d59df8df212d48f859d18a7e1cbc39484fd33a2448cc2a912eb3a367442a399df22763e2c394872f22d643f2cefc53f0e5e1ca43d3884f10a243bace8c53f0e5e1ca427d9121222a615642787a69f87674427e84fb1f852d162af985495eb2bd4c7c8b449f873f0c7db85491f713f0e2aa85431f8567462ae99d0b3bb675478892bcb3b718bc27e84ff026a17f2cecc80d0bf5675e32293ceb3ab1c34ce9cf2b2579674627e84fb0ac6154491854c98b265322a4fc421293d673e391872d0fe551be037946e811f052c04759cd80ae053c2b28092b39720a46ef51e58e8a1e727d1d1e51f4555ee441957ab393126cb5f40378e8e00da849d9c9212619fc89659c98cfa19ec8505507aa0e19b29bbc17d26ed26862a089a130e9671e2c6875513dd3aae30286009bd73aac6f587951bb93aae3cb879b1d55671611080b8a86f01b4a1b4f43857e016c7a159c38af605b4c8f59c180c6053438c450980c6522a01bc0370a1166fe0b680bab37b267c9b9852690771ddc41d59bb92ba0a6a807c031201d5176a2e8094b3732414cdbd2ef336b1d0c2af9424a91351d4a44540580b6052ca0259b382ba4ebaa54c4fd295166c60158151012514262df8508aa37157ca8d42cd80de010c16680b6b35f1d7c94d59ad8936090a3d5c77710721eaacd5c75705c20cec14347d3904a1ed419087d2a98f1394a634f438ed63d0acd4cf7505820afc85c59a78bce4c82cd2c4b109220f0c26795511321668e25799a189aa11941b1599f89621be49a759178982645accec1bb311e4d4a171c3f705c5666eccd8fcb2472157492b599bb3363f5c2a39244b337150c2a88fc0b33301ac05a574185c25d02b4fc02f2d3d5d0619c9740a73719d4763516b8b2645aa763c77527350b9e1738ec6a2d70bb48b559978eda27aa295d3730a55665685e90d505763de2cc9c03d04ed66461908f84a2e309ac8b8598f8dda19aa61dd98f186e181c61d598f8c2a183c7524c318c261864618598d893a2302cc5c6bb0e1166260dd84b506554a6e360929ab2a718ac388557b87961114abd582b905a3b8e47e89e2900b60ac5e7880532a63b8c11a904b330a2f52c74c99b2d4163662d3823530360444ab587ed0fba20649bd4ee3b0562f3c5e284b11dc62014ca9862317a263649658bc733125a82c6cd82b179e654c771862317a22f14258880511062f2c248998ab0ef63a4269582b946e28ecca9849d3306237cafa88c310f6526a9aec23520953d4e24e88e92f893b8eca99877179e3b8c5e388df048d3b8eca99877179e1274cc18805146e28ec18a98d91ea6237c25f985f26b660ac77192fb26b93d4e46f8f528b9f195c2e758d9b0ee2f3c24e88df118961deca998d9100a61dc5e392cb0fe2220cae38bcb0a1e12445e8998b89a2662635b98e9b1d22662c6cc4af09622f24c588bc4b0ef2014ca996a11332263cab78bd51e22412a797c7e711b622fa402d9891e5e181451b8a3b32a6169c9ea85fb100a207c4098bd926a2184c9658bd130ee4d5c3f693c327621cec02382350c9e6362402c5a7100a17eacc4cf2f0c0a654c2d3997b903217ea797c60532a665ec797877b0a5e2f443098bd90fce236c42b4f2fb2f6181451b8a3b32a63cbc5e8861317b21f9cae3851b33124b2c43d975ab313169cc3b85fe9e5f169c51b8a3b1e5d65eeca985a70c0a28dc51d8781100a2f643098bd11e5f143c9ab95c70f8a1fb43ee873b26a2193ccbd8f2f0de520162d387e7100a571c9a8851b30fe5b2423d847f26f64e8acc3c8db2f8952de3ee94b6b30b6564ab759838fda21fc46359818922134acbfc8df26a965f637b86ad0e0947968f2855f0aa6477aa1dc285050e002c391943ab2f719c4337857128915fde25397f6adc3069cb70441980ba1062b93c4b52e4d5c6e225971aa743059c9d053ef88a24fbab72c3112dc93d4601c8f50acaf1d4c7a4501180724042a9bc2bf2a6d1876b2b861caa730afca9c5403afa6500aaebc4952bad56fe24a95be9ddf01cc7774d5580e63552514c4f314515a4644796909c6b1d4c71a59798d2a65a2cbbcfbb0aae3f4acbac485209565cec849288b2e33e7c15d91b8b2df1bd4678596d89625a0abc9c11d2f2565ae42788390c0165a603d853cb2cf00540058106a4431adc6a051f1b23a1c1a7d8d3170d413ebe7d785451f6147968f2854723e1487690e854724415d6e39d830d2eb5652e7dd994b1fa53e8e7d18f9b0a8a3e72cb2c5710ce1658e97e83b4b2c3128c463595f8b7e43aacaed4510c05656e3849959a696135acabc01d001e042aca7c261329d61e624f987907fe100c13381af2fb161e624f81410276098413f93c12f5e61e2caac60f0c2a34fab82c4a12e092eee35b8bba997b194465e4bbb8d762eeaca9c6f517a56546044820eb293157c91d56e3846a5b8a929d9492482151c929594f84ca0d1aca6d9491f76652e2a28fc4b293154c2af9232b28f1284bc38242b28b1adc559590f8d6e34fa1f4c4a3046612341f488c6b1ef643cc7b8beeb287128cb2488c6b28312dc195593f89021012c96c261325964f635b8e90b27703dc01359398796131421a4cbd879a32f2c9bc4b71b6d550e3ae9542b26b2264a3e5933910a0ffa3e0c7c121796236c469434b263) (q (ReplayFast.packedGroup 6 0x45d455647298e5245d4b068ad114771864cad47298e5245d451d4a7f9336135a52ac6190e111cd61848391070d1ca6394872f950a2b22394c72f14aa1ca4cec87a70e6a47c47db4735b3b2295453f86bb15661cd439492e50952581cac180fb15721fcc59d913ea49b131446b523b822660fa918c6af2c71485e780848ca39f12fc46c4c31802659a25ced0592f46485a5c7d0e522aa0d6c8214b8b81f20d125c3c1bb33bd2e0e490870296e31104af64b6b931e662a5a7cf9705760b048e74b2da4764342595c41d09192c1e80090cb0642453205ed5fb01792bd646f8013268929563178a5495bb237c9a24ad98d761c1255ccb2d170e1f345c74a85ab4a675452ac0132d11292ecb890c2906b130c9a44013901a004a27fc26b2015008646f92f480270084564801309fe006c8ba8c3089ff20d4009860509fa13fc27d8a54906b008456480130c0a292c35584fd09fe207c2fe967b173a044c41a860d15e920d658398f9169d008600986052c11004e0098add257a11fc462401395ba008441a8a4b0d563f1495e82331e32004c46e8ac90e1227a44cd8a8517062cac3e68b70950b2ae45428b070f9a2b62542c4b12d422a5a009c23300262a145594add94961aac3fa87c533a623748ba8adc95e31894b04402191be45d441a8a4b0d561fd4afa87c500422b765648b4715a100865258add2bea1cd4b5d957509f662fc9844013802613fc27d80210bba178c31c8106906b45d441a4a9bac4a199cb034a7181a605ca41ac83515e243ba41acaf117162b2454d8a4b0d561fd4397872909fa13fc1d183a707221ea42fe811302c248c441a870914e22daa578ca9b14961cbc394924d02da0e8c3d4923115662bc456e524d9e022b745254a9b9496677440f8ad114961fd454d924d11be2b2435597cb168d49365648a3b0d562ab438489dd13d225bc4cd99a3022604749cc8a8ea3e313f427d967315b92e2ecee8a4a968f60ac3844b41b37626d259dc667118d2bc627e84fb26c52b7627f84fb0a02196c32c8670950b1cbc39484fd09f61e9cb394a6d89fa13ec5364a7193d2266c4ee896f33462d02528d2c5049d292e397872914961e9c53892bc949729443118a4a94e33cac530c8c926cd292e5288a4b14e244c2525c72f0e5213f427d8605149616642cb87a9015e3f1400d4a4b8c0a569456484fd09fe13ec5258a558bfa177c95e815d1e012946ad28ac91f6e2954c2a86052b4a2b24397872909fa13ec2cc85970f5202bc00d8a5114c129569be8a550be229c6ad28ac91f6e13f427d86ad227623249268a85171629b6927859894ab4df4ad28ac91f6e13ec280939914aa2bc435d8a6d2c1e2a3a52ac81f2b4a2b245ce937d273229c427f84fd0bfa3edc37c84b715ba1c1c4ee9295049e04743568a5495bb207c9cc8a71096e569456486f909fa140435181b323e129c6ad28ac909fa140456e86ad0d762d1c5388ed90d462cec0d999dea6fb3c4c95e4a55971618bc52a524f8e5e1ca427e84fb0b2e02c43d4523189fa13ec317859a94a318345284c3b892207260e491a2973b45d4cfc401b8c0a006a530cb9d0c1e676c530401b89fa006c27f802126fa17ea525ca4b14c218545c74a4b8c32184c5254c31b3c22b425a2cc3b0c1a30c241ac4fd09f62d1441a85450aa63ee25a2c4fd09f648c45a2924e938327044f159fb8d5e67eccb6569b89925a6ad00c8db2b6556d646d95b4aae7236cab94ed989fa14040f28ed8ac1b236c27e801b09fe0084b06880d0c066764a778146a6c74d8c75b59d98c6a6762cffc2bb218567f63f395c8b3f724f438159d989fa13fccec59f98dea2ae2cfbd35333eb24f4cc5554b896e552a542c6bb0d5a2a12cf3d8fd2b06679acf9d6251096231abe2c4a92b925f147d959f1894e1fa44605573894e55ca90ec8db048d3ece3f496c09f5f3ebc90e8fb2959345d456459ef81f65c12cf6c8df14b567ae3f495f4ad331fa4b4c59e981f6090acf3c7f32b9159062659640a433128c2004faf9f5e154c2af9218b3cb0f0c4478676a8d30ecca3459e38c521772ce8c44f2bd9666e27f84fb0fe203f42f1594d88a61ea214dc7730535652e27d85010cd961565c3860d171d294630c8a50a4a71e5cc6e523b9f160aec87352358c1e4d3a7e2c4ff0a023f128bac23325793f1e31585969f8b08d43794fc3a126425a7ddd1f322ea0c8480e4fb79f6e3f1c2a48fc51f8667447dd4fc39f6e3f1c2a78fc51f8614fc397872909f6615488c4fc789f63f1427e91129f8b3edc2a1855b0aaa13f4ce891269f873edc27e84fb225e150c8904fbb89fa13ec7dd92350ac248c27ddc54f0a9248f27dbcfbb1f6e3f0c17782ed23a53f0e89e8fc30a8a13ec88b437b898a0dea7e1c4fd22493eee27e91250a7e1cbc39487ad09f644f42a291169f6f13ec27e8fb71f7614fc39787290f4e13ec27e8fb71f863eec427999a9f77494c2a885670aba48d27dbcfc31f6e3f1c4278fc51f753f1e27d84fd33353f1627e84fb1f8e150c2a78fbc9f873f0c7e24fbb89fa13ecca54fb78e521cbc29f8fb709f613f4ca687a71fa53ede394872f0a7e13f47db854324753ede27d84fd0a7e1cbc3948fb71f76153c3d38fbca49b13f428086a09f8f3edc2ad8fc6a477156c3d38fc69f8b13f427d923b1f763f142a08fcca47713f427d923b0a9a) (ReplayFast.packedGroup 6 0x38cc2268e7b1d163a341199583251e0c246128e870c1e1bd4264848d31f6060408997f732393a2ead2844d1cf63a2c24895651cad3a2e9a28c25089a39ec36786c10d9a32bc7458e8101125dec6c4956508b23de4c0f9410a68b113473d95831c12124cabc8caf27d21b04745977b2cf63622226c8df089a57cc657444d889a126c9a28e8d2aea309438987150c563a040448f8b282655a29a2c44d3296362424d82330df24d14cc589dd252a526c61295cf2276558c743862f1c665f2c74084b71d161ae412791432ffe455c2f484bf11aa1a3c37957ff86b6439c87e82d12ffd526eca58d890df24d14cc589dd252a5e4c97d8e32a68b652c6c4823316ca1814cd18c250c1e3a1c2d384bf268a206497d88d5102638cc9bd949b2a26041470459a38c0a652c6c486f92b9e3a1c37a86071d02668c94a89dd15b1668eca58d890936558c71984b70df22d941279683049a044c74581b30a5a1804a6697ed0d51666e4908156b32f1abc382549b8df212dc9ac811d2f260bfc7438943252a25c44ee836333161fd430286151d02169cc168e8b29361abcb375971afda2352cafc6250e29624624d824131221362ca5c4bd09362d94c0d59479132224c39d534ba6961c12c0fd81f001e0862c98c2ff096e0d8c3fa8245062a05241a88e7b0776651c12786f91d1a40cc7f89931275e169c312940ab28f4a54bbe5891b122615408a59458df25e4ac61d28f1d0d1976cc1823528e6193c2d385ff27aa630cbec865d118d650e311850f31854b5625492d4b187169c2ff93d52fb21772ae0c5a70c464d5c28794730c9e194439d80272b8214bca058f410eee630aa4dc6f51d0e34cc254998316ca237cb1295c910f6526a39ac4bd04b11cbe184873507220e04968872f068962be2d398aeb27717c4088553b91ca54ea2b5c6810ad5647640f9306af971bd437d99fb037a1abc73d97cb096e5ecc71953d38cde4f4c3354939842224e42695917a52a4a22c88c64d27cd6366258988fb11e0932c66c8dd3199635646a97ed11ad62fe40c88130e755aae2139714868300bc15d805b2d560a62199c33306821232c3ec77910de1ceac3cc00514ad617ea6693e6ace300c42ac805b2ce1615606280470025528ea51929c81c703040a580e3291960ee44198952f4160ae254981b89b20904b29929d2692031400957ed8efe23143dc84f0afd7117c8744fb784063edabecc7b90f021cea047c0570056023a289d1392086053c7c441018a2604042ef41e183ae078454757cb8df2647438157af8b5a204c2ff57ab909e1eba3c1c78306e2527c158415f82be4eba94fd9131141004e009929eaf47004cc8b578780266362badc0132eb55e160099942aee3004cbd7576b802661e2bb2c013328d5d660099910ae03004cbac56cb80265dc2b64c0132ec95afe0099786ad77004cc3e56af8026606a78bc0131e2d40f6009903c83cf004c0f354bb802652eab4fc01331a90df6009837ca6ff004c9bf48178026205a95ac013256920260098808972f004c5cb568980265b22b3ec013307559ce00997eaacd3004cbec56518026617a09ec01302794f0600993c0ab83004cae04139802604e2b25c0132fd9244e0098912ac93004cbb5563980265c02b18c0132d7d500e0099402ac1f004cb3e47db80261f6ab06c0132d95526e009949aabf7004cb28419580260652ad7c0132c9514ce00985328fc7004c3f15597802659220d2c0130349530600995aea8af004cacb461d80261872777c0131ddd35560098d54a70b004c9c2539380264e4a9a8c01326a11b6e00986da89e3004c278473b80261cea013c013004d4fc62ac9874a7db13d4ccb53b5867e66ca9c6c5bd02a2187a9bec05b2a723b629b3c76b23c94d8e2d3931c82c7058cbd552f5808a01c42ba853d2096147a95ec14f135545f6164917ca49f0b7cce151f1ad5e548a8bac77500d24fb49da91e49f8b004cce44fb7805e016404a42db80de0b6c10f4f45a9ae4e34cd84ed980b65a7a755c167282530c6981899296770b5cce24aed95da1e7257dd4e91e8a27d2295c52b12912bd617499be95a31e24cbc4ac98c4a169c40f90d92f0a5acc2fd889b113a050c29e4ac184a61a7c3004ab98c9a1b043354aa7a78a4d821fec48708fa0ff2550c0c128ad2a5e1358326951f004c075993a950b004c07994c094db657c7f8472f80261d74b3e4729801e4fc227ec013324a205a27dc62f0b41006e68387cd1aa1004e7e2801322ea2a3a009c4fb150a2b247e2872f09621be4009801b0e12277494a84fd049d004e8ba801309f62a14564872f2e962a5c27e9631333667e227ec1131861004e5428ac90df21cbc25884fb002613f44c88999252a263c1278aa10e111406258832a89f72a1456487291f8a13f428086ab09f61ab457d86a332964af410a8f0689f71aac39484fb14da0684ca54aa182263aaa536ca8515921ab456044fb950a2b2437c86ab2c1a1ca439784fd0a021a8c0d99289252a277455084fb154e29b430287072dc22ae2553ca85328a2b2227dc72909f658ba550ca8515921cbc28084fd0d4606cc944894112fa1a8444387291db213ecb17872f15424b1c5534ab9950a2b2439484fb0a02583ccfc4aad8d024492533c1332c851cbe8ba8af515591ca6397872922ea1aec5334ab39322599a394caf50e52))) (q (ReplayFast.packedGroup 6 0x52406a829506c22c2400882650032007c204842b323a652c1da8ad7098266ccb8099ba86c30d84584429581aa0a543e08ff29227238458d47c1852a0524398872b00221ce4133801f020e08cc874842b076a1304254891286c3004400f8ff3020e08cc87495e7077e098c13087c110a2444214ac0d502921cc4395826300220064130840906c23fb47f78ecd052a647415e82bb33860efc7fe8f6120f6419c8b588471fee3fd47fc89a11ffd0a5614a83618292004400f810709520524008801f020e10ac11987310e561ce4133840906c2647453783b486c308cc1b087310e561ce41338b0b14df1304489442b8466579a1b0c0d5029200441328267003e0d441b08107046610ac25c849b091910ae0a48011003e03541a88361020e08cc17f826504ce10241da991d1dfe3c0c5888493095e5a844c8898522e6098485d823b094241a41ec8b0e86c33b347f899c30769035606994fb01aa0a569728a9081ab0354069829525ca2a6214ac4c501a6035456492d3052a0524130842b27322c942238361023a29ba1b0c0d302920d8481982e91eca0eea592d399098a034c13180190046099c21b8435206a22740a5811d03ee3de4c208a8a88571314130842b325243a4592849d07752c9642595b28857131400c801f028e4d24130844708562354b83880d077622eccb14ac9829208d448f8f011e0e3d541748eb686c340bc190903e81ab130414a94fb04c6099497d881f31a20e2c1c1811301aa0e5427198c281ab51f444392fd01be034c06a8361164a2b24b0a8a8a95932acc37c86fb17422af45c88ac90da657da592d61515512acec8c84d686c34bf4534836114f2036e37d84932531035697e835101b60354069826304b60064011820103ee0d84559958b037a250484589cf0d6a06f437d934309f2192ca80868895674bf4537d2e515150d869728abc852b53ec58482950886112c2238b2514de2ca4248836125fa2b5c559929532da63445984361a9f62c2414a8447165213142218b250922112c5378409164612bc2678991132a4a544b7893726ce591459886b527324d2408981b30856654410788d902a21fd4982941906c14d9e591814915ae247c08e958b20662cc4c0083ba852b052414a8b2326ce130c56b891f023a40d29b3c29504c6435413090bd1e0e53ec584814904ce102421b843525a65adc4a4931b254a27d4a0f910128ee4d9c87483bb09c644429b3c53f10421e949b39106ad6f00d4cd1429584c242f401a826321aa3c1ca7d8b090e621cac39c826708120d4426096b7122610dc14a89572636668e139936d22121d3445e910c852b507c14a829322021dac8159477220e16047bc5991893a4b4acb1d0f532430c8485d58e99df60c8478c4f65909a3d92c61c0d304822a42c20c26304ce08f4120821308f210d2af3c4b909364b4aa7dc149081264840a4984129f64aacaf354fb8572098c008801904ce0984a7d5841b2c6034cc2092e53185610606f82b901a6052413182612bce11241df98e930820544cc88853109a66a48a28321218d6646131826133fe436ac74c2b90292004400c80b731d2585455a58e98c6e1f9ca4e55e78572052400880190166579ccdd84b909be63a40438eb725a563a606992eb14c5610613182611eea3dcc4239990abcf034cc7484413082579c55459638572052400880193262658c56b99a3336602cc53780871d6e670c59498413375670e25c84df25a566ee15c845eb36705241318265088a112459283b5077e2ca426084b10922133c4c8929510220e2c089824f0df24bec4708b32b3470ae4069814904c6004400c8261332a630cb0a80b2b2c70ae40a48263002200641338261329653eecca94fb0165652e26182350572052496984df32c564c60a48409324343a4c8ec26321a6098485d826326e20ae4008801905763ddc8b193eb016e02cc83d9067211a43c429f821d21da43ac032867d20d21d3c51458c38572034c0a4826300220064130801f0f82665483d9067016e43a487f85933242440c0a385bb06ee525455a5841899a63a415c81490022006405998c2abcf0ae40a480190942579cc2098c3b1863e2ac74c0d304c609840408087332a1114b828a62b187098c1308f771eea21441df581f8fae235c23c88c4a67358e499c57ff91322342bfbc80f11b14676441919caf970a74995560f870e583c1c056edaade33cab49c0251869558e00a800b02113d062968f40a96f073444784b525594d163f896ec9d1712c4b4997929d030c44a5b4e338c525272226c44d25c90d0e44183432f4138260de86af0655309609a825296cb131c0998250889b11346c48b6509964e649a498552c0d11360698e8b1d1a113437c8e331d02309408e9793128624744b881553262183cc618e089d03113473d8e8b1d1a03e470480fb1d0e38ccb0386f5092612a407384b101a6667c9eb97e10c0a181c35587c50b723a0446397cb274e16640b390ea9c6712a471993452ac6309407d8e8701ce113473d8e0909b212c4bfb98e913d15fde7458e8d0dea1be438386050c0e3a0440f81370c025f2e5b2853103494ff630793fcaad31854cc555639c12113473d84931d163a3437c84b10466558c74384d513224a541278113103e169c4369836aac738242268e7b09263a2c746949b8c1e1bd4ccf534589b2) (q (ReplayFast.packedGroup 6 0x12a40a4801f14d25b0455ec8db284129a61388ec514bb09c41b08a6302922a8c534942109ba29742648263123e2b6c466983e94bb09c41b084c904e229a49478b9925ca034c0a48a5c94d32a8c13892e501a60d845348ad7166e186496284c9164529a613883610952001c0a48a6921fa3c74212837306ea2c0a534c27106c212acb508991252a132406a8aa304e20d84119800714c60524131891f0776233446590d3307e43ec5348b39081e4a22551cb4304e1109687e9421077509c621292fd1546109457b8271159a2a2c30c86f91dba2c947f49299132226640899295131e4a2438481b30d563cdc3568abc9e6f098c132904b2b0a121479b8f1094af09941308a569dbb2bdc37c8271159a64a455a4b259546124c549848f084a298c13887310e56098c13082470fe2400c26e96811dba4b4a551c007155110960038aa915ee1094531800704e22a645458149123e099413386f9023a3a2c76d9033208a123c24684dd077510969a18007155209c454c84af0292123c25384a309aa0eec06a8a93153a264c77f8f03084a2a8a57bca63158909c60038149002209941338261003e09c457b810729622cc47668ff107322c94251958189921232a58c27104c22bdc0a48011003e041cc4f4f3384c60994aca4b258292004400f810701aa115c7f94af7894e2b22138c1490022007c57b8f33020e2c9413887e920064b2c42a82352962571a799d58115ee298cc4f8b31156a3fc4562860f1ff22154a774af782923cccb5a958115ee627c5984af782923cccb5a891f1fca2bdc54556b58022007c0838271074a400a799c149123e004400f8f33020e2c941389003108258b2799c149123e001c00880191e6656041da8b312e5e022c31b80b6ab03099413084a70fd20d32799c149123e3f9457b82611fda247c7f282631fde2b6c569835b057a3fc4800883d1ff92bde08e8a98800f0524008826504ce007c24e80071ea62bdc799810921be2cc4766848d09b63fca7aac26304c23fb47f78fe51ffa40041ad82bd16152bde4748f53093a67acb60400795ee001a78ed2e502921cdc395993128425c743f94007800e437c1ca849d09764b4c398872b04c6098476ecefb15221ea4b5a4007897e237c0034b0d9dfa3b6c1ad8f1c800f127496981491dba247c0088019164a001c27684eb1eaa3adc1748b0d2b022b4ac98d5c91649648637685f30d41617e59e92c515d12e5600880190046007c5cc86111729578e2498e8aa07312a4cf950318a5a617a363c6c732a5298e46e8a629fef0fe422c4af7897e0d82531caf711ba298a557c795144d298e38986cf0e2a18ac0a48011003202d45318aaf01123e2a7b2c4a308b13b7611a8ff69687132c1b04af7ac0e578cb124a578fe20d3226ec7b1119a13740a34a4d8922526a0a3c48508f2098c00c801f0992232c262814714d22d0c5268b7b16922d8452b8b8f023a009476e903116ae103ccd24a4d8df22bdc5264b43a51e648257bc6f904ca09845818af7167a2e04ca292c5252a034c4ee834d2d861fc45b64b038c0a513c5cc4af7b2322a6494792e501a62972534c019003e051c5748b03147a2bfc5a1861915ee135c4cc898f0e12662c3558a691eca5002526ca4d148d2e66307861917312d0e00c801f028e098c56d8b03147a2bfc30c903921b60d6c89b4af795fe661457b4a5d8df229349628b4d32522d0a526ca5d149a64a6cac96c2a58b651408e92c4b2432aa454c8a8b158a28dcc8cc6f93217047455947b18e6211e4395826304ca09841d187b1069a03e40b38a910f523dd2c6cc21b08b9630e8a691371052451ac20c26304c2438c86582bd228d1ec61d187b102da61023d8c33f31860e8c46684dd116e1cc4395860102e216dc0088019119613143d487b101721174c8547b18e621cac3d48019015a14f4c6c86c50f61636610b82210d49630e1d1847902c205741328261069a6106ac18a910e62098c1308ebb1ee956562649594a2ef4a548bb57cb88865f2ab80c8e129dd5bdecac997cad6f098c1308f74ad33658c7ff99211fe15856c7e87f2abcf1be49a955018d6a223c4565343846a4d0aa7dca6315162a8c55e845133ca2a72841cfd7216e080c841544786b646e29b3d04b16e94d2e46e9624a687132c9694a2789a6289c45750df897e437a90bc657288d45ce3668b0ea2d718dcb8750df84ca099c24e9216a18f0ae4817c7310e561ea280cc26304c240647b182bb2015400e3f884a7329d3fde25e99909e671264008826504c2007c1d48f33329d3dd6cd48f7521be0aec8634fe9acce2a2a7b2c69b32b92e86055992c97231bec0de98d896632a4c06f8ab4964b004400f8107048e09c2521c3bb04c660fc5214b0f8c561c3a564c3932d3129be2499374852b130c96940d5898a0a5406a81490022007c1b081071fe50d86119826504ce12a424642958292004400f840901aa0a54221844b06c2041c11984a908551f069a584d6885713149694361a5ca098c7f782611fda0ae4008802303623fa401c836107ba400c7f882eb05d23ff47b0876b00b60a644ab895b25de2424cda90091fea198c7fd436184c63fbc1308fed05723fc417582e91ffa3d843a2876b00b65bda14ac0d50292098c008801904c2007c14a8b0906c210ac0838fed1fde64c415d994b1ec22b5ccd980b28857) (ReplayFast.packedGroup 6 0x1f9c5224a5d91b65722522c00711b65aba51ec007147a1274af9998319ee1864ab789dd252a65148d18ce719d6237c46188c510f61f7440b9338947b28f43f88a4513b666146764a458c0a185430c96dd1bbd28f60a483bf14ba12a4cc18a450c0a1bfc30a8619147a377c28786d12b8e22dc9094a45948a001cab789dd252a65148d18a631b9236dc534d47d103e3a04b1c4a6389625d2c26a8dab092255ec6d44a5d99ee290c30c8a459332263cab74a4399ca5d2c6764a3d8c2a186467b8c7d25e6377a518c619331503de302996f152211fc30c8613100a169c67786f326ae143c36880ad0b32194407b80eb0a62009a506c4b1326d259646e98d4929f129c3f895708c8b233c7808644919f129c534464584ca099c179818a8c830994133840b897e12321e4c4a517150d4e398872b0c8a190218ec26321ce0984868835b21fa41141d583b102c205740b28f8b200e44ec15d805b2a2a2c248a58321108e454212dc479000e051c1798a3d04b6233446784252cf613148ad831d06a6452c1e48f8b15220ba488843c984c243443b980190046016c01783c9012626ac481912f254a4ffc45390a322861a540ff43c98aa6159489785ed22750d4e81782eb22210c7613090d10e621cac15c82bd0f52452a12dc25b057240bcc20425b828e0bcc8ab87b104b63e1c0b3900102da44dc20581612082030413090cb006a28f41e489651e3e3c6c00384ab06a6253c45b9153081a0c744c28a4310ca0f6c9cb440d806a10324a7c261160e2cdc58482ed3185102e39b872b1419096e8ab826121960f240a382f30f6228f400384790e6e1cc43958011003e0aec4a7840b04e2034c9728aa901a64b940a382f3147a098486591570f62253c15d835312ca3c7c78d84ab04b5253e13090cb005e0bcc51e82bb22ae0f240a387b1000e1cdc395904102ca057489b9001129e030c506c5b30b7a1fcc8a6494f828e0bcc820815d25ca0dcc4b2896f22ae1ec478f8f1b04e212ac1b18b3d04b7096c49e898481870c5c061840d9e8e4db212dc261219600bc1798a3d0576455c1e4896512de051c3d884ab08f211cc23184d5132e23f412d904106c60dcc0ae8b4d164640041908a4310562524952904684b7098486582bb22ae0f240a380070e6e1cc43958011003e096c205d00102d644dc20587f3021e4534b0388c70cd244742dc9670881705ac89b802f05760f242d98a0d2ce2231c8a6911d0816451cc618565339a51fcb2a440ba9b650c429f942d2251096e089808122ae098486583c9028e034c0b8860504b50f263a4874d081a45321a9c31706a62c241cb8b2284b7030413090cb005e0aec03091570e62096c5218949129e25442058a171212451c417948d146214fc47594db078a0f2443c9152948709cc13a914d07b6103645b915288171dac030894912a24a944848299291a1034205853f0aa6455484e9477225128362d981670bb63e1c88e82bb2ce125960a391570f6209848658a3d04e2001c25584790e6225944c88a0d1486291426a8b81165229743e287cb0f9a2c1c5b6816b02ce44dcc618f87118e0aecb3894db0a1e447252ecf1f1e360984865800710560ca441682bd01a600d43028b1122160ba47c3817100b6159408995390125291613090cb04e2051c39b872b09ae2ca418f8aa92c2a4532521ca0d1322119426a8b8116520bfc18c8b3d10560e5c15e8b10947b098c87388cd21c528ce1308a9308b241aa49ec4931525190632087a685e7132c17944dd8e9e59c2179d0fd04e20bcc46e826321a612ac24288cd0992131446590f7167a2d6c87d835b111e4d9c49e42f3a1fa0bcc13190d30992131446588dd15b62ce487d8b49081e65ca179c26321a643f426e84ab028e131446588dd119a43ec91d90f706aa0bcc5198ad285e73bfc781826321a6006401182f309ae26445198ae3081a103c4c2908d092207d42288ade9467135c4c892951566092437c840f16c124f65c08ae916f62db437c824f127a5b0a48fd35b08b113761308263057240bc9b842f38e621cac179992d015e1e9a212c1470e6e1caccf34147800e051c51b4271893a12fc46f8f2b25a5051e1b084bf000e09c45a183610992247c21288cd028e290a138c007168628f497284a906c2006401188dd09921314c98823f2bf229140fa90ad14650356b9c823f08b1001e1388361098a298c00380d504e20d842548a5d16a6137449f84cb16b62dec57486f926a608fc53c4a5daaca09c226ec97514ba21cc06a84dd000e2d6c1e182712c0e0624564928f165212541f14ac987ae001c5ad8a6316f609c4254814904c6098400f8b6d2d82183c56487e914d20e9459e95c910aa2c4422b91c094bb09c42548149003e231c26e987f1f6513761388a63000e03545bd92e501a60d845c0861909961324c2f40d584e2581c0c483610956298c52e802516ae124426a899312ea035426e903910e62a8c2628b6095470f0cb7d44dd91b643f206ac27106c212ac5318a5d004a2d5c24884d5132e23f448e899325ca034c25487370e621cac39c8ba715462bfc11884dd1e0603549478b9515ae056206ac02516ae12ac06a8b3316c20f0c98184c9169113765318aa3029261e41388361000e137426483ba95af020413182612176434cca782bb0f8a627458d4a698fd2653a52eca5d04e2)))) (q (q (ReplayFast.packedGroup 6 0x46026dcc2e9221d36d60398077212536c6104820720e261548504daf8c9e51ca6d5d6072696199cad24c7787264b425fbc4a9118d2fce3a98751117d2fc628f85cb27112fb6018855d28f52ec6007800b03f52dae386858f0da925362de874904e625343e9472f86b650149f9953e8a67079cb4b42a989820c241c082a9094e14cca608237286514ce25384c106123c040e4d32d0e5d03de25884cd0df21bd429980f732de12a49458c770392231cbd0887308be371435d849133025e6c4ca8999037223ec4c788b10e1213640c486690cce24e490d85651e61072607b86f532de4a2c63b84b103921814b0381ad1b8a66045b58998839303dc37a81c91bca1fa45f68bb113212fb6ba58dae976303dc37a996f251631dc25886f9252a4d4cb418dcd300237820e4c0f70dea65bc2998bf1251631dc1198b1709621be40e48daf0fde03e43ef9705047a37142488d332f3637840d981bb0c9a373499085af034a14e4b1c86a88393208407b86f532de14cc5f884b10df21bf418a96a113224a541279289022606ccce78b1703925ebc9a841c98952230c26c8233162e06b40d08dc518ee34cc6f0864d264216b42d787f3034a5974b1585390d86503a07bc4cd01ee4a3c26680f7095214cc0e48bed17625884cc38bf69763220c22f960b17621aecb03866722092fb626681c9110603dc2548bed08be63f441084cd316d2fb626681c910f603dc25499830a6612c437c81a12c4229045f696a113322acc4c7811317e6184cca18bee97e755bc3848bf30d561adc32698a117dd0fbe24883ee969313045a44b3da6862cf26d4c6c5233934ce248977a8a1b00ec2864cf78df24d6252bc4a714ad33c646d981e99d7099cc3e4ce7808250da672c6c1297931f61b0982a98f31324bfb42db8b2a0b6a16bc2d728dd31c617694c88a13152c2844c6f8e9e664a622c4832c912e9e2268d32973b12cc95843e1892a0f825ccc4b32ea92e56c229762971712ccb89446b88d64b3a5b6c2352f512d86240974496af118c9fd4b4d846e4cba5a4d7d326fd2cf611a986896731324b9e4b37895e5f82599d6892eb5060e2488182964b1314b4f42fb8ea20bea3cfc0df0f3d2c8e2599794960f1d4471a4b03896a4b0257fc4a731b5290e133966889f71314b2841c981ee12a4258853309f6290cba599810391290e2998999131e290c57f962127ca0684c78970b0e12184c5f74aff846614cc8258bb118f203ecab786050c26466c63a4a439332263c4c89295046612c429996832096662c30286131bb6143c5f980fb26c113ee07b84a930fe08cc2998db517ee124cb108c7d2ef6412c6f441c997da36a40d699e881ef12c436b81c9148626444cc9295131e09341278aff022633cc0de8c450a662014b76860511b633dc30980f7289e33bccc193790a1e02b436884fa948712c452192cb110666046744aff8a66201454884b10dae093c0898af78c52412c4198239046e14e454780270a3a4dba571d0d91d02651a51ec5a70c5217fa0e4ca9126b6091c6748ce5092a28f446299830fba290c4c89295039265d4522d94711a9072667981c9234613146754a3d88fe11e41238ce526b633a424a8a4510fe28f2522c24719ca11fc23c935b19d2125445f87ed147b412c0e4ca9119e60724b288cea8a672b8c51e81490dea2bdc2998a451042186457f8ced19e648c4cb64aff840212a494792e52c0e0efc877971721ea175c46390eb2a3e1d1c85d803d0a1a26a41b6827507ae5faa522c533147a2bdc5718a45251e2bfc6eb8de91b6a124cbbd4affaaca581c254820130fe117c33386bb220929165718a4519ed14ce5718aff159214cc67b4aff95c628f430c8ac90402412c7888f010c4666fc67780891d6d2b5e24e8ad695ef12745718f53147a001c36b998315ee33dc30c998b13ba4a549a9994519d629a46734af795c64b54119849d3306001c0a4824520962bdc287862326c2571c07787dd2b812bde24e8ae333063d4c51e82010dae1bf4c8686d516061c244ee929526a6651457b8afe9607185430c8dde95ff1ebc0a48201017637046dc879501123f4a57bc201321a1bf436a81490176001cc5c8a691b952b8e51e81490dea33c457198f71bb21ae438489dd13d24a544cd99451b765ecc6e884b1330255946e24ae38dea33c42548a3d000e1b5c5718dd115af12fc56b4ae3896255946e284912f365dec0d98de115bf19343619312947b1bd436b8a3d15be33c46f08c770c9a58bc9f286c5034257cc3af8883047a37446e2804b0962124428f979b03664c4a56fcadf15c614ce00385332096189c7628cef0c2a3c42571cadf147a3b146794adf947a001c36b8adf18f233cc6f495f3046612a44ed86191ba6660c6d884b12d42124c7458999253236f44c781130b4e1c24c4d86232d752b7e57192cb1106091c25380070292412c242848b15be62d41de903d28f92b8e0a4904b090a11fc56f83bf1e012b7e0038ad791be65c456e4ac98466412a549c4a925961fc408297a52a3e5b4a51ec0070292091437a8a3d19e231dc25481a12be608f45498de511b620349f095c925f6607cba387870fd20ed4bc58b9d1b752a4e37a8cf12be6374453cc6193309298e254971d2b9128f60038a3d188a12a4cc1998718fa1864ab789dd252a65148d18c6f14d231c251eca3d148b) (q (ReplayFast.packedGroup 6 0x44b20c6c05121f60b74b588763051202640199149031a0afc7c4858b2826620498e418da1f601443b182dd05123c94145932909b65ac48a79165200a54648ac809900664524838818d1f12162ca098221337e0eacce59138831b1d048ad818d000224244fb879d104623348aa418d8402080c22e84232141026687d80332292450488782050066452487d818d225a443c12a914101323e24838802d1e463c9c3a282c1084e439402d90092022241448181b326364a94112827505320f5c204845909ca456a213c033229202647c482c10e8a43ec0c6912d221e095483891410412159c016949300fa0b448508225283a31d4998805922aa15bc1b791390a2627e212ac76b0eca43948aa807d05a250720c6d10f00664524838914101323e2487d818d040b433c028951904a9063602e87690a4208242b3802d1e463c9c3a282c1012a2414481915b26364dcc27282750a52271c1eb909320224394168842708ad02668a090fb006645248388db5219e372c04c912d221e456c1748ddf09ca26b44d889b5124a24b44ae818d2142085ca47845d21ca102415e941e831b00e40be8067040a19f4a3c840908ae0f5c0c64ddf806645243b4804521f6271c850919922c6161c0b08ddba27214248214099a28236d48678033229243ec022857500e23c94454910f22b20ba43af80b70a3e4bd40a4816102ce02643c09043200a4394c9191549b97011487d8033229214fc2a78561225a44e4038816d1b9536d601991492282443c27782559152456204cd04b145900ce87d8255006602642e88db52a1a51c26e6d1a722a936d63aa940693df153495e4099ad4a443a019c25520861d548388f25228202647c49323008a1634176952d13de44b48aa84f500c61db44f2917f205a05b480290e5016e00cc060825f00da4284849817d217d279679293230eaa1634a854099a2820954838802d041202642e8883ba0861d544f2885322fe161441d943d200a455489685512351279682180812272144c2b182e1225a50f4428915a85c3015c048890326e64e7c8d390e5282a455204cd0712282082401682552086015c04082e1214201ec03c912d21ca15442e889e50a2602624f2c75522fe161441d900523524552170d071228208240168255010206cc11285d10102450417090cf0b12439403f82bb0ef615cc63a94d50ac644e22c4d04300ae02043be807d29aa44b484985130aa25182170c00b010245048219741200a052c170807f0d4e424c3be8bbf29aa05c2170d7412d621dec2b994ed29aa4d8c2f04255a0e20954005807300d601dc03a90a11f1244b48728203005a279486790fb05c2464c9db8589228236d42a88ddf27063b1a2c4c2e10b120b3ea88915a84ab095486782cf2282162498e86571e4a51ca167cf2504aa433c6ed912d059e439402890711b9a3e2401682090aa243ec1709193276e51d46efd741200a016c7928091221e05240a8932925ce44e26edc0510ae628ac82594ec9b9b0ddc87d4255a0e2095487282b3a66643ea12ad0fb06ee3e2415d8dcd225a15cc2fc85ef22aa44e412a815d200a25348a785d10565373687d83771f1200e47928db1227237346ed855129ea45026edc2bb28353736104910f2d4a45026d8c77521f60ddc7c482bb04aa1534a9a49e5a1f60ddc7c482bb005e01cc03b90a1225a5a348a086650cc641c48ac8203052b05f48c44255a1f609548a482950ba30bac8874477a0ee44b214ac255229217442b98589297a43ec12a914906ee3e2415d802f0ba215cc896858922825a3485084771b9a41c40bf805b1e4a376c48199b1012a40141008db113ca4ee414a81fa9bb743ec12a914906ee3e242e88573225a11dc83b4dcda1f609548a483771f120aec8a0805b2911174612a914921f60ddc7c482bb08ee1d547928bef16260544802804b018a147c01385d1271d27ce33190711ea2456223bc7550a9a158c896940722810dde035816105da419a12ad0fb06ee401402580c502ba50248a7882904aa3e2403584770a7e372a23bc06b21f6057402582bd0ed61d143ce89f320ee3734896425586ee401487d815d018a50248a7882900960af43b5874502263c8c7928f2700b600bc2b296551e86443c4fa89f313ee0d4498d92a51212276413a8299012a0c5418f8319078612cc9d7847711e654dc2e8897d13263d3c95684cf225a06cc10381c100ee09548a084db0ae253fc748437782263c8c79383771f12016c2b281511bb354549be4377857a1d1487d806b02c201146ec912d00d246148aa83771bb6377c4f8910e9bbf0af489680690e8a46148aa90fb0162443c8b6915a9bb701146e590fa9bb3011487d816100d637362ba8dcb9b7202da6e2c5ef225931be8aa87ff8bda44e23c4d049223d188616f90fa87e716e441387650aae1d0c28287b5263e267a1a7d11f0e8613cc8a082b90f1a14fc79287971152456c887915909ca13bc867825d007a0af4872834f20861e242bd94b328b651ac89c90a108120fcc02f8201043a41c48248a2902fa267c4d189a90d5a23dc49489c90ffe18823c4c78d09ca0d3c82194f722aa447c8a0853f225a165c9c0816d10aa26b4a7c92ef26360c544ce8c6f20e20f5c9ce434f82c20d3c1b78789077a21542cb4dc182c236ee6dc88a922b6443c8ac885509ca13bc1df90cf062a) (ReplayFast.packedGroup 6 0x439487d805b00623d149f89005229e011ca2f93b522aa518c821403b80760b5487d403ba21e053487d88530076433c07280b31f12015483890370b16595c85089a522b205f4493886a807743ec01d80b31f124cccba090430296401201dc14d01ca02cc7c48033223e0154838803b21f64ccc429904300ae075c48292ef0132443a0ebc853294202420a6c0b32272075c0a6910e83af0acc289414d81663e2481b90a100b200cc88f855901ca0154838803b0122241497794e522b2053480282e32092433a0a6c03329a6447a072c0b31f1201548388203221e40dc85040b38066447c02a907100763c948cb806f219e59b41a880b3200a0acc82180c102d244e42dd814d21f653dc8aa81d701ca0c848a7966b0a7e1604550912c83af16ec3a7890f121a28044d187d329ae453c29f966a82d331c487d40b38066447c7929197219e1d3c037966d0efa6054260840900aa41c401f8169044e4ccc775837902b6500c83d9521016644b429f859503ae45048508067083505a62c98168844f410c01f806f2cda1df4c0a84c100aa44e416d8227225a16049d095050c39089e850805f0066447c7929197219e1d3c3be9815081201bc02a90710a42150420d91410b2a2cec11380b88837424c514422780aa41c43be8227083616549fa915885b700fc019911f1e4a465c867874f0efa6054037805520e25504896854105b64efa20dc033223e1504a7282db933e4dcc87d938105af53dc8aa40558efa098c02a867505ae3e2416d806f302a0104a8791412cda1304849821319ce5514777929c85af136c019911f05ae44e42ac80810efa3c9488790fb2666410c28985710562108420d89e7229e15bc8aa915b298e51948b642d780aa0ddc2c785792282109c8494055a21e538486780550b123e242c982d68b1300cc88f803d206e428402c858b1352242c2c4942b228215741038091029243ec8ad84e528fa4aa22c5c0990b13213c8ad40998066447ca1596572282509c8ac40558066447c88794e1219e44e404c966d26620154037912d1f12151c29289ad25de43ec9f8914f0ea2211c7a440998066447c88794e1219e1d3c01e9037214202647c482d70a7e1604896806722c2149204cd10f29c2433c04c913921f615c60a78033223e15641b891550ade279c8a7456f8b7261d441288ec86ef0b3c87d428b80ae54ca04cc2b3208500ce019809922920a2c7c4858d0ade43ec1bb89e5337e0874887456f8132452414585299f120bb487d428b806602648a4828b09b7433c170d4e1221d0a2e0198f25051644b432f94e3208602648a4828b225a43ec3bd82e122721744a6a42e18066013c04c9149051644b497690e521f60aec01786652282158ca319155107a1744a1e428b805e00cc04c91490cca4504040855105160ae415d90fb21ca443c999877d206e410ca6a90a10a26081c2c482e0851700cc33291410aa20174290802f05164284849820728b90a2e14590e501324524213d037221d0a2e019828b1e4a109c89c85cb2789109e017803301324524332842722810a2e01780330132452433291410eaa013ca76851f225a161489c828b21ca0aec213d68d0eea42844f7904300e636c2145c033013245243329141221e00bc16c90372142081c87d93330b1220ea112c5af27890266019866922b20264102c8a9228102663328033a21e43ec0199149013206363b482552259026604c90fb006645248388f25031a439416882251f12081401690cf00a21d8c9c3917d05964594144912d00ea01e4802832d0aa6410c85087830296080c6e642058132063487290fb05a208947c4803322921d1416084db283a455414582050ae2160c896913900ba4612145c0332292026487d82d1044a3e2416090710516109c4954205a1f6063487282d1013208947c484db283a45540199149058208148029449229e208c83891e5084e27d226dc03322920b04838809900fa01e489690a10aa63edc4828427a636136a112c0450b1608848d24205840a15bc8ac4205a1f6063487282d1013200cc8a490711ea22524494822505163e240228204851714fc1688553225a524ca2d8a2d28964282112d0711ea22544484825d031a439487d85291f123edc000915b21420804272948e831b00cc8a4907104be063486782bd044a14a47c4805b0516012c802856f22b23d444a48951121266c4a469139208641dc6e2428b84be0634867803322920af411285291f1202642eb9005084e016c0199149057a41c404c8f511292254448499b12272160c14584768baf097c0c690cf0066452415e82250a523e2402d8745013243ec838856f22b23d444a4895126364a9448489f5052e3b643ce8351029220848ad84e52bf2453c41491390e1a41322b7c663013114a68388039013243ec022858b0cc60ba4a55822127ee02e47558b1522b2410c8508055200a3d440609376844b0634867809921f600cc8a482251f1201141748204844b00cc8a482bd051e016c2a98565225a44e42f6852912924a9411282968a5327cc04c44db9ea2109e33191588517026487d8f251da6453c14583150642401450485d702d61c8cc60933b29fe14f2145c03322920af48388039051e27644a492a5052e17b4112c5ef171d063604c8f25031a14fc32b93630de5081629f8221017266fc03891390a96))) (q (ReplayFast.packedGroup 6 0xafc15e8f89029a433a03ac03b229243ec03a90e5057e0af47c4938b219d01d687d82b900764524792910f040a53dc86782c11f1100de87d82b900aa00cc88f803b22921d0c01b90e5057e0af47c490cf221e0d3c02182210afe16444f8912d2272410c41485b90a1267044d6900525de0ce49ec850d07ea41c201bc0550066447c01d9149006e433c1608f89069e53dc2c8915507e644e201bd10f057200cc88f803b22921d0c7928075283a455441187b50596012480280370b7e089a03ac2b90066447c7928015001601d403e9043225a443c9c3823b06720cb4802878302be00da11dd387050a0a241f287230e4a0d9c1588313293d08163ae833b2d620a1c006800b07e20f9415a83670e5a0c4ca4f82ae813300cc88f803b22924ed402394f120e1015602a8f890066447c01d9149336e01547c4803b229200cc88f89ad140a43ec04c82b9057e0b043cb8791221e439486782051e4a4cc4a35835106e20cdc1f891552bba1ff43da914e813343ec4ab890500aa3e24019911f007645243a1809922821064454912d22b2443c8ad825509ca087ca8d91f10402081c83890a107f2524c22c90e508120a6210fc05b00b24394a4990a081332414019911f00aa3e24018915b0132080404a805b00b2017487290a115a244b2102c5272259063601d818d229102664fa89050066447c01d91490e8602643ce87690eca44b410291548133241401d91491e4a1e3c04c912d040a455441391390e1a540c36a42058066447c02a8f89006200ec8a485f9208667343ff4099935a00cc88f80550a4e3e2202ad0fb00aa439416994f7221e236486c84212e29015601d914900aa433c02180990572443c2779159043e44b403880b90442081210fc033223e0154867803b2292026487d938b229e087c8028037133e4dcc15c8043221e4664850876b138e4504a0994ab02da376a10fc055219e00ec8a4910f09de456487d8eab0409026602a90cf0132075e8a7814da71643ea04cc055219e00ec8a4876b0066447c3a180990f3a27d49778037200a05348968621323e059c87d414d8066447c01d91490ed61d0c854809980aa433c021803b229200cc88f882921f644e416f924f02da66fc89680b701324bbc01b90050672659c9598284813301a44d6948a80ab00ec8a4876b0066447c15e8055225a02644fa94e9029a453c414882318dd053601d9149057a43ec02a912d00e205348ac8169916e456a0a6c033223e00ec8a488a91e6a4504838910f05d2087a072c033223e028e8c789ac80ab43ec6dc806921f600cc88f803b2292015489c816d291600f415e876b135a26d44d9931b12ba27dc4ec953f29d20c541a888210771015687d8033223e00f401d9149057a1d0c8ba8bef02ce0584802904315de5034284403b807643940a690cf014601547c48033223e41244cf937301ca160405940e5a1f60394167415f8cf245520a6c14d05c241c20a6c0551f1205340b49138829b01547c480e5233e44b4051803b21ca00cc88f939f135a4bbc28385b90b76453c17390048147028c072c0550a51028e29f837680ab00cc88f910f00aa15742ac914122725a9487d4055a21e00ec8728033223e053402a80a320e20394867875705ca461c87d40e580b61d3c15d91f0814701540a6910f00764394a7090cf21f60bac41e815f01ca028c8a7415f85d61d4c8c340e5a1f60aec019911f0e9e1aac02d80311e4a4564a138bed2302267c4d48201040e0c5419092a512160db485090051db209d40bf804702920f5c0d883b904760d441ba836b0cd60a4c246864f081254f202ad0fb22aa01548a787b50066447c3a3803b21ca1dbc0a6910f00b600c412f84f31e463c9c07294e1219e0aec0af9159284e2fb48c0899f1352081c95289eb06da0a5c14c886504ea0d640b2d30312f64ab20afc03b21ca443c07294e1219e0aec02a914f0066447c3a3805b07f20baca99820108be1394afa40e5807643940a68033223e01548a7874720e2548c4cf937300b647c415d90cf2e82401401882091352242c048814b20860544072913880ab0534355910f0076439401980550576433c87d94e1320266aa02ac14d221e00ec872805b0066447c02a90cf29c241c48f8874b22b20fdccd590fa80ab00ec87291550ede0534887805b0066447c0188f250e9e43ec8f882eb108e41c402a913902be40149c890430bde510c0b2912d2d1a428410a81d7062a46349b641d780e60ee41df835106e6137c14b848d12b610744d9939a82bf211c19f8047287e05ac2ec83b902be12ecba6810a80ab053401d90e500b600cc88f874f23e241c487d8847221e0bac3b780311e8a518c8029043067e057402a96ad07710536887803b21ca016c019911f006245040a690cf057643ec17596a522723d1480281d722aa518c821815d0566501c8968eed13420d448a78847067e0ee2159c033223e1d3c3a8914f27e216e441287b5044f268c4ff87d083af4504887803b21ca053486790fb2d4a44e41758033223e028c41e914f0f5e4fc42be8477133d053688791410eae0b94a03912d21f6443ca70907105ca1d5c01d90e500b600cc88f97412d4a401489c8151230e45549cf8719135a2094977914f22b6539445b915881334bbc04c40e58bde02ce9cf912c813300cc3c440558066447ca6c85b30076) (q (ReplayFast.packedGroup 6 0x1bd4cef4019890a235a001c019013209c4061824700064bec1db40038032030c2d380b30c52000c13182611e56439c86880d5029a03942ee9335117d053606a80190166030c795862902ce099a072d13b0b6605240b88f8b0bb6137489040d5803202cc061862922763ca4796826121a2098c8738149022605840ae8f8b200e016c88882eb229615946ec40c38032000c04c80d5018602cc14987370e561fcc46240d580320264061826121a209c405987370e56004400f8479094e55dc3f9810f22a2401c1908b2f04aa16f456286332275030e2548424803309c406a85a7016618a4061815d003223342ff401981aa02cc061815d0c520394001809902921cc400c814d25a622ecb6e904b0a7a4f520a6c5b30e62098c130847f1066513c77e8efb1e223adc0a684dd1e16176c46394db0cc629820a6c53f04c6098477e8efb1e223adc76c8905120e4bbc4e494d90c3e3c2c75f857310523c52061c0c325ca2aa2061c7310186233424280b301aa18a42d3801926ae412c29e85fa818702cc0b6839701aa38cc45b88bb029a16cc072800306c24b4c49e82351d6e0a7c00c8ec3045e02cc0a4826109aa3b347908efb1d6a26443a680c3130a0f6c432939704e905b605980d5029a18a4072809928cd053607e8a5681ab000c04c80b3044e03541d683a709c60a240a640d58166237404c800302da0354b3d8ac5156a095637a8aa9127a2b34306999f151503561b08731095208cc21580b30132000c1138bf702da09541db80e50292098c13092e5274e03540b582f729b614fc130825b221242f487f856f2205095609b825482db05b4059422781661cdc39587f302db1ec41d1822715210396001809901661cdc39580e502da1fccac1829387462a420b6c2710166059c0b0816d000602640a482610b660a4c9b7944f1df63b6c76699c701823c543a2840d062a02cc0b08255076e0ba478342938166059c0b0816d04cf4f549b087310e564bd2072c0b302ce05b4a4e80b302ce05840b6826504c2039423f88332d3a0d3476b8ecd31d22cba072c0b30132099413380e50f62062a072c2710166059c0b0816d0e621cac97280e525a623342db860125ea0a5cbd08292852f000c54842938166059c972873104c6004401180af05d202ac0d8866d0d2665e421d8a3281cb02cc0b392e504e205840b6800301321cac131801104ce11e425188b901ca0a2405782e90156147c14988c9086e28ca149c011004606c42db867085132c8458b87cd1611039613880990166058412a83b705d24422001c27101660a240b380e500060ac2072c09901ca0a24059816105720a4c14b42b181660a240b082b901320a5e12a83b6852702cc3d8826504ce062a001c26504c211fc00142898132098c13090c71ee9039615c809904c6098481790d122960af487340998166098c1308289013203940b38b2c81cb4b94059839f1532026414480b304c6098487390d1063a0af48ab883d229502661448099016618d41d8839f04c60984420884b10a20a4c0b38e331eaa5d2414b80e4853f12bc2588ada81cb02cc1cf8ab5153216f40724297848211e41b0429390a25adc144c8db01660ec41cf880d0525026605983ab07620e7c130815d05120264584829321a2401c41b832122a10a4e585831d22ad0a2614480b3026a044c1d983ab07620e7c04c8b0915a62834b508991252a093c37c8912851302cc1d983b101322c42143cb4f1f2e45bc15f91b0813302cc0b0826304c2026212ac26304ca1324c2b423ba50e06ecbc0422784661294969421f901a58b2102c6f91d15075e24f9912831b24dc8af41698c564f420afc6d332a5053678c864081cb098c13090c921c240fc15e835b228a20f48a640b3803e001c0a388db2f8a28da04ccf7510a22cb203ac6bb27ad01be8b3891080cf065498840559baa354ccef8dc880770a7cc694037a8b63ec2004c05f01820022019d10f00764524019911f006e157c7c485572272156c8a0853f04422bd487d4037a21e00ec02a803300ce01bc2cd913921f6447c7c48031006e45240c6821f00ea27d44fb92ef12123b7c8078aef012616cc8a790050c220264289407580ce3e2401d8055006601bc2cd90fb043e063489c911f006e4524a74882722aa66e401d80550066019c037859b223e3e240188037012617e4289406f80ce3e24019911f00764524cdc80671f1200dc02a803b229200cc88f806f0aee17bc29685312282410c02b94852a3641c41008207299e4282037c033223e019c7c4803b229244b402e948b336e26b2033d0fb006e00cc88f803b22921d0c033914f00de44e441485b915da00ec8a4876b0eca0b5c872406f806e015401d91490066447c2c8816d1b764502033d38b219e019c8aa94f721ca039401d914900aa05a48ac88a9228215fc05940678066447c9c590cf006e00ec8a487430eca2bec01d91490066447c9c590cf006e015441391390b2215ec8a0912d1b82410c0519380806f015401d9149006600dc8a7807522aa01bc7c48067104e43ec89c8591069d01be0a690e5057200ec8a48f25058243ec8878205219d019e01b914f029a439402a82b900764524019911f00de057c86790fb221e0d3c2bf8591044244b489c89fb200a535cce0899f20864dcc1b7948b2d56019c850415f806e075a0a6c03b2292) (ReplayFast.packedGroup 6 0x1b04355860915122e9432a8b050db7132c63e46d391c24d2cae486938eb21f5c1ba93e08cf31d7c45f465d808a01c405a46099b56182232ac6fb0af24cfccb6463d91ba55d2304d5a50c121b3c53246098caa05a455886092b4a05a455886ab09e613d446e863d096226dc4de929513365a0c55f9355250e2a9232ac6550c8b19149cc4655951a12a441084cd02d213cc46e86212b920904aba94492bf247aa322c8dd32765822320c1df25b118f63ca85688c571f7c1ba462189920dc230fc4a5251a0ecc26c461d8a2e593a158c52d0d465d3cbfd86530caa20e4c7a82b10a320a222edc507139a1a122ebc4a906e117463e28bf68b97143cb8781070fda5bf41bc42a987220aa22ddc6fb32da1ad44a089cf0af116e644e93e68b2b0dd4337875f2c9d164e05681708b1b13cc27a8abf0b1619347a692330d421bcc28a85ad06e9162e2968abe8b132b3cb108b9a8b032394389457f96de2924b058aaa8afb13141b8457989f213d40de86848ae740ec99280328ae323241c5435385820d4a09cc13904a115be43988b08a771aeccad45338e122484b234529af42220cba8452782f219c2289c5a70952660c96a82330de636bc1608e810ca2008c09e98ad306e14ec00f450d87964862284c4b32bb5141e27b84f9131113f626094be89f71f7401144f190f605e4160803a89df01dc51544dd83220daa051c0690a86028ca0b44db871a553a242c84525b5004601e8010864323f44b1891d0f2e021cb23958f06420b1a23bc49b0e6910ae254973a884f203431a83ab0fd2216a212c62527a91086b498e628363007c0d880ed0481106e24092d688331894a4a440d80d22d049cf40678f726312001c00300cd0aa600182a887f3000c56b43f5800629121f9c00315c50fc60018a6887cb000c29943c980062bda1d9c00330a90ec6001865c86fb000c99c41e1800607821bcc0032fb10dde00198be86eb000cca3437380065fb21b8c00312c90dbe001981a86db000cc48436b80062a121b3c003151d0d8600184fc8027000c009435980063f121a9c0032f450d3e0019786869b000c599433980065e1219bc0032ec90cb6001937a863b000cbac430580065b2a179c0032d910b9e00196be85c7000cba342e180065aba16fc00329510b6e0018f1683cf000c0f342d7800652ea167c00316490b2e001837c8583000c40b42bb80064ad215ac00310110ace0018b968563000cb44429f800659f214bc0032ce50a560018b6c8527000c27d413d800604f2144c003278104e6001813884e3000cb1c426780065cc2132c0032c61098e00187da84c3000cb06425b800657ea0cac0030329095600195ae845f000c3f141a58006565a0bcc003034905b600194c0829b000ca2b414780063bba087c0031aa9041e001935081cb000c36d4027800613c2011c0030e75007e0018026802341243a79190800f0194a1140038006008c008800708126474001814701ca008c15c87311d76098439587ad0a7e40bc41c884f029242ec12a90ef21ea43dc2c6856f21d5001e0088271000e008c15c845c8023000c8744007800643a407280230572051c817884f0e623aec0b6800704c2000c13292910022007c08781070e561eb412a858d0bca43d47f8814d14da2cc45ff410f84c2000c01187310e56001c15c81470f5a02b40b6826501ca3aec948902f109e004400f8179021e069c368825a82db4acc00341478006008c131826126e1001e11780230572000c1318261000e40bc8de8645028e09c459480ad17022d4c1358b670f3245e2003c007045e03944748a4702da000c1308267004608bc07288e916a6233c594826b20ea098c8ae82b9000e208410087310e56004400f91bd1f1a3aec42787ad00b600b48bd8a4b0a7e024448389c9271a1b4412d928b021e4062133c21d04a9096e8b586ed314108be11782558046000c13182612176434c15d8f76845f133401182b90006115c204991d02db008c15c80030e621cac1318261015a1eb49b8403980720a520b0c8631435053600182612d31008e01180e511b6000c17983608047000c86f814d00063c04008802302c24b4c25181b121fa128c54e800304c222e485d906907ba43e20b0c00302da0bca0a6c14d02c208bc12a814711ce039212ac00304c6098405582f506a605e2117c0030c8a004400f810f020e18f4b044167823a3f920b0c16704020534001816116f62ba4117844b08a22d6c5a999e516ea1b140038645148e2ca405582610006053413182f52176434c7bb90f104de09b402d86b72a66551c5b390eb21da1e94a18422f80062e840038a4682c3059c0b0814d000608bc5d08007146d08be10080030022007c225845115162b1454e94fb000e191437c8491146e134c0558f0113224a54127811302ee05bc32692bb021d05b646d80e482cf059c0b642278d5a629a0b6d67b028d059e39887392c824aac450830482c3058400190df155105862588a8b095e2a64001955d1e66051a0a6c14d16862a420a6c003029a437c588414d95a612c40038a41029a13544cc898f13224a5407288dd11b62c6c59086f901ee4f5cccf860d049e65f435b8b1702262c647a08b12829b000c132826109262c241e48a9081cb000c87e40d58d764d32061d1690186473415d8fd881870b0415e8f9481674d4c94b92868133)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e94b828b550922134c4cc898f0e121814309919b1711111e8258af28497412c1e48239046e3c2c098872c8417092c0238abf04162b3c10dc8db2b66203423c8cf12ffe0c12105c21b151a12c40b48ac70df2111c38489dd13d24a544cd824f0226082c51d8a388417086c5468169158e12c437c8047157e1354234820b0dea0f2455b4447808e2afc0b48ac70c262ac4361858c8437011c0b48ac704361814b7c8acf0c3218343098a39156e2ac409a858b27a9086e10d8aab02d2656c563421b808e2afc12284f5022a504410d88e3159e13340238abf02d22b1c27a86090c324c148e786970d3e449210dd56b0d2e1a7c92b404782d213e427a8047088e2b1c37b8477151a504495581b3154a1a1410d89d308de11d44c195ba88ef111c25e8aab0462011c10d81cd30322a9210dc447097a2aac23b8169158e1bdc02385db11be57b47ac821b1df112f6223847702d22b1c37b807688ef05a42238ac70dee13e427a84c307f22aac23b81b30d0a274c4a392890e562a3223bc44702d22b1c27c84f5097a62644e9899b08ee50445464477888e0fe423b8aaa897b12f42238047111e2a942bf92ab151915fe0b48447158e0fe45558047098628e437a8589156e0d6437b84f30962599c4c88999252a263c1278709022618143098ab1015a1b4428785a72b8e168490d85ff0fda112c9bc44c3888e130c1254569939e278438444c382d2111c56384f509f25fc44e598990dee1a140d984bd14762b3a25ec887088e05a456386f5156e223ccc38f2f11b62a9423d847908fa21fc43d88d3087e1f649c94477888e05a456386f5156e0d64b334467897a0a5a09cc4c70271111e9458047808e29940b48a87088e1bd4540960b02d22a1c22386f51502119c2548a35098611dc53d44c382d22a1c51d99871511119e535856902d22a1c22384670dea2a0446f8a7b096212a4cc38a89092228ec2698a35133203ec4c7956f0c0a184c8cd8a7c88cf05a454384470dea2a04254998309e613d4ae4962526b61f7443d8a7300464ba45358467111e29d41be878124ae198c91c446782d22a1c27c84f53132274c4c194b714ea226c1be878124bd111e0b48a8709ea13e422388873132273c4f086f70e09111e0b48a870dee111c46f8a7b02d201dc543444782d22a1c37b84f909ea4ba453588d5098a1c9453a412d825a58fa105c4f909ee08c44e24047841606f40238a8d03822a94261980686b312442498a9f2f9a2a5203bc4f909ee1c1422389dd08d2119c3754047841607040de80470dee0d6439b80770d6612a42bf86f515e6582ccc38b05147628fa03bd56503662b845a880772a491cde0d98aeb106a2d7203bc4a92c0e01dc13246558caa51ca2bfc491088f13e427b934d08de11c44e24359893613640de86f709e613dc0d584472b9e0d6457986f525d6034c39b857e86b306cc1ac9516888f06240d981bd093613340e086f706b2545c51f8ae527564bac069878915e603bc00f84470f061c22223c4f909ea27744f089cb126e6264c3d888715aa111cb14478989e613dc37a860f0aff1c144e085c286b30d6403bc07709e613d48898665224915e65ab84148417011c2bc820b0afe13d427c86f70d0a273c4f087090e0a1bd436d878395e62bacae78f53147e1864582457f808e13d427c86f70afe1a1232ac651051115e610586f709ea13e43428579155615fe53f89d28af313d427c86f70d0a273c4f08705099a1bd455b8f53159e28c4304420b89ea13e437b8685139e27844e9893b128e08c432a824d234611c42ed86f50416092e1fc8aaa8417093425b824b041615fca8e81890419082e1058b5d167e2dbc254998307e1082ea8e81890416053c384404782d22b1c36d8b010caa1bec2bc8b7d139a274c975951d128e24ec023818903321e0c52c987b333a5e3c58e8b6316960e5440f8b488f0754740c492eb01a6126c0b4956516b2560c59a88df2c4a231443987c52b7d1d8e0bc823c8e8f06240d58199041a06cc14f4745a71e0a223a0c4c306dd1cde0b48b010c1a6174582472bacf628e2359c1b32821105e1488416831b05a436d8b0082d306343a0816914f6086636795a482d306343a0872b16ee05a45b484f309ea1acc3a28aeb28221cdcb3d8a49011244948898f7d008a08623a2c72b031a1d045bb86fb02d22da4359857913a6251cb4184b7167e1d0e46e92fa8e83239438a8713268e63cc2f484f309ea444c78693888e77179c32d4735aa3a08cc9a388e52bbe1c4c2f4865a8e571b04ad2460994722aacac38a8c8bb713e427a85da8ad35594539418d89ae0634304873b149e1cd43958b9b0c2e1e5427984f5132e26ec2b486ab2b491cae0c6860911c253bc3188af30e561c5a39dc18d0c121cecb3d8af28e77063439595a4831b063435595f68e73288c3d34737a73217e4c97418d8e6a06343ca84f309ea582446e86050ad226e4508882f10621fd43e293cd118916ee46e935a831b1894aec8acf0e6a1c4435594c30d9e2e9454485bb160a50449cc81b300e61cdc52f818d32a11cde09381792c011cd60b4860915e22e12398c5a72642193411c82370e62078c29c95848e63065400f851d0cd91cb628e801e8e571aac30486cf0d822a0432a8b928e4b07348d1933f0d091c6612d82528c1356949f187190c122b3a38cd3e30d9e) (ReplayFast.packedGroup 6 0x240637c8901328924b63ab983292371864bf44913822609422bcc5790492221c4a1929511a225c44c887f5334115e625881bb0492250494a897d132215e211dc4b1047524463e68b36921f5b44202490d8a62007a288c5112b8d1ec608984da808f12c43d84009808e0022478c04711e121de023887691ef011c47b48eb808e23aa483c047131523d602389ec8e43011c39048ef808e27aa476c04711e9239e02388ee919f12c42578d7090e3195ca3948658f2a22ba425c0892619210604498729077547411985a70cb657da41cc2ef017520de47095b2906b4484386911690670eec8774827823a055448c891b252a26fcab39792902f1f14b774809a92e5c1a1b7c4cb06dd200e3d2885c8fff5a8cc2797348ffb044c0a0813b02aa05e4ba947e381a6140c2e147db895e0bfcb6696a08fb308ac95b81fa8faf0f0cabf47d3ae524a7a3dfc6190c1e3aba3d8c4ad1b091e7630c853a8f3306eccc499df0c3216d23c8d9450c3267d23c4c6bb331119162658235093a2b7446f966501965134ab54259abde0abc03c9516804312fc0104247848e2f9c322825917a91e0e36b86e111065e8433987c50b811cde96585a70fe26392396c613304509661238be7099609645df9653052d09661238be707f230ac61e96f9187e12a4265853b0c1a096461c43b18caa0ec2395c8db25d11c96257934e8c3b1fa411a92cb0b4e189cb1d42478c3a30f437c861d187a091c46f8c2b0e4a2f5455e8c3f251e64a461c461d97aa187439242478e4a2f541238c39157a30fcb6189e913360fe426b8c2a8e4b30045ea83f9185612a439286f90e551c965ea84a907f230ac60087250e5730f446e86212b923034375c7c50dd51c965ea84a907f230ac258823318021c9461f96a11322266494a898f049e5b0c0898c39330636bca3983770b6e181431187090d6e30ca392cbd518020fe461588db2b921f1497d8c0d0dd75f7459b4285a70a57a2037c2852aaa01ba349c30915260e349a246538fe25b7230ec8dd28411826c90932088e30dd423843f58c9a22fc462887f08f211fc1fa87bf11ad176e08388be8b73034c3e28e328b6314bc2e5458b89625e722c4c8db31da56ca29ac4c5112a2362133c65310e1006646b801908f2099c37987bb118913de4018cf089eb129c279810706ea1fbc46344f38b5a1f7c94244c38d8a1cc223ac89d18f1066628d851d06ee195414f8169b15e5c1a066c52d0b4e188c2fd404782d206645638047019a2e8c35a84c2819b05a40cc8ac7251606640b4864d008e1aac54386bd171a16e41fc819902d22b1cb03816903322a1c0668b0116c606ec02386bd171a2b1c119864d0de61aac27984f5035a116423a81790a6a440223ac0150b624c4499b90af0a2a0dd2066c19902d2011c54386bd171a2b1c119864d0de6504427b800d019a11d2283c18904790286052971b0142007a1acc25b04a10896311970e8333066411286f5156e011c2c486b70d5a2ac455f97892dc25ef40c48a9f10e60fe455583592b422a94234d3fb257e2a8a112c199044a2b3c23486190b12011c35586b70d5a2ac455f852d0c9a5614c8381b303ca2a34cef8aa488d3066451c822508d22aac2c48199008e1aac35b86ad0a0e2ac455f8131025602b4317852d0c9a0654bef859f27ce08b428a87793299141e2c48199008e1aac35b86ad15622afc056862f0a5a40c444997df0c0214541bb4469833228e4b3d8a8d0df208c41128acf09ea176c55f86090a0e11a4787999f0b16184c558460989621be40cc8225159e24fc4ef824f2d861c1c0898ab70c263d0455845db8d5a011a112c1990b12011c35586b70d5a2ac455f858b0c5a193435181d903c608942ed85af2c9e145c00f45db8c5a2034c1642258c9a1a8c0f181e5320e084c00197df047208922c6c64d1e82169cc5083b326ad16260cc80470d7629922bfc8c906e513e63a9875117ed0666023928b033113de0f7825b02f218720ccc6bb2aca08cc3558a732c0e4b9435b86ad14fa2a0c32683f903321bcc53d8a6b0192124437c84b102f25e6c29a81b32b0906663268199035611d4b1e825b3096007a23ac64d0466094ca51948304b5082e29c8178831b08cc990962b0b5e05e203bc0d325d5011e105804702d201dc5d184750319130e9458a8688eb05a41fc8b7d097a2ea425880fb16b212442698995126e11d425884d3132a23ec0b4864d08ee21cc45688b1110e1e545c686c327cd11de11e989517ed11d6119816903120684543820d0c9a06cc0dd86f316c611be44e846f2f7d03ee0d6983b047901de10580fb00ee1bd41fc86d70466193423a8b6f0de611dc9458a8088ef12f45cd86db08ee2bca25ec8db2b921a4cb124477816614ec5af8613113a5efc5c286c3324111d607d8ac9041511c632684cb04b65c1c12885f90d5101de1fc80fb041601dc11984f909ee1b6c57582310df22714238832b03664a2c53d998916ba2274bdf864d0de611be2f986a8888f193444181ad0d8619ba03bc0fb041601dc37c86db08de2c1422384d681cf04d412994a32ca6039c12d4447846626644c787090c1a111a237c8db27c25894443991481f7011c10584a907f22ddc07d8a5308de28ec03b8ba50df2236c9748af888df1bd45c9998714762e9207dc4a90db62be437c84b100ee1bd45c9998701f6)) (q (ReplayFast.packedGroup 6 0x2566a3995914aa1adc68a86ab094e080455d8d41012a348c26b89911326265c4ca8975123a23f447d89c1136e639c0d0814102760654114811319e6309c0ab80b101ae0374815822d0306112c69742298f2e563cc4188aa8307060cbc6800111e2242c0be887715450686b2182531a5e06cc0c1419f808e34e204ac1a72f3e5e8444187ef0fbe19cc33785170c9e0a241bb802331d61e14b834047848e1b6c02386190f7e26cc74f851307d1011e0cf8247008e025436d81a11c423694249949b0a263aba0d0c19f008e02540808513048e14cc37c84b10462207ca3e84c906863864249974b333e4a644c8899713321b740899295123a263c1268a55034206cc355823d01a663040ac80810452194c1df942e8ca7597caff844b1cce0bf4aaf8e828a671b6c6b287fd0a2636720cfc047012a040412386db033e0fa67108da51c9a124c102419f8db612a41198247033e1be41f486530b4e14cc249974b1d1626644c781a1330636bc52a823d06ee1adca0586231c7d14ce2998df28ca73864af18e4487d31bd43fe98fb023a37ca0cfc6db119e12a411982471aca1ff4b508d9d1332169c4c78a550d6e0684cc18daf1b2e08f41bb86232815011e37084c9046612a4184848d0d26025408086db048e51f440f865310de4b9411583d10716034c1f48047022605540cf917712311b8604a8101048e1b6c94786e11b4a3abc72686f50f070474c7d46e1a51e1b6c467819f06863914299d61725890d0e37c9928833f4a3c36d8d9d0dea64a4370819f1af6124426a8a3b1326265c35586b7137e24740d096bd1b2e08f406980ed0b8e170c0aa87c50a06044c5fb866d10f621fc376865106ee2434301419f833e135c51d89930d5626fc3c1409582021b6c74f8201048e14cc707834306a2091c6c780950a263a5a04ac6f90dea037c3e696c313be278c4b389bf123a23f419385c70b8a05540ac882d106261c4ac7803d0b4a04643c7809514062002299c1010db6363c37c8e9f095208cc123834306121324349848d1d2e5b0c4ee92950a6612d473b83d10ca7132411984a906121234a3e881f10de0e2cb5e813c8a671324246824f022651f440f886f07150d0eb0b89cc820314cc6a684a9046614cc1238eb30686181430b891b1d4e169c08093570a26660c1d88daf06ee502a1a1c533048e12a474e83431992009473684d7132a24dc4cb891d132225e470f8eb30642379c3298da32c0e4b940c480d3300605547538113023a392c264947d103e221c58189831d11194e299824706863acc0128e1f1cda125474e84d71326259c4cb891d11fa12a43298ead02d312a411992d5330636bc32a837702d2094a329c4cb01be1f343cc8155105a0bf408987f5101114ce4b686530a6525b6299824706861b6cb0392e50312034c4b6898d0c32332c71085b51b4a124c25886f91566053c49c498d8a7631a49628513192d25b612387bf137214ec6458cc30ffb124c30c86f501be1f344c696c30dc2171c4e1899b12da1ff24c6c49313be27a44b3899b0ffb1e6423696a0876312a411983b08f630614c4445339d3e0d0c3d88d390992091c30c8e0f196a12a43fe8d8f25ca1be406986bb331658dc29989dd13c6044c6e99295123a4d4c420881f1cee3a444c1c29d07160c3c97f96c08ffb12a430c8cb50d76662c4ef89670ffa260c72e84950992186406f87992c6e0bf4089949728f91ff630c998b13c60c8447e89df137e259c1a883d70ffa260ec588e968ffb186437a80df0f9a1f242e385c5064e20c441685a5007a282a3d8ce9f06860eec69c8e0f1c720bfc1238619196a27accc589df13c627a44b3891d2aca397424a87991d2e1ec426584a904661ff46d7998304a20ddcc5782ca8f63397473b845909660f0c79c8f3b13191e6606f87cd0651194e12389e51379136e37a8d468687136c1a18d4c89b7091c26d86050c3218543df86531d51136e26d83431379136e69c8343848e260c18486930686332474e8eb31236135c4cb891d0db64b94069815502b2044c0438de7071a136c0fc93ad21190fa66d28eaf149a39ba1a1c2471366260c34983e913721e641a189c5092214ec634949b19851e6674b8d8f0dea1be465a92e501a6581c0c489b306121c1c4f086bb0f3224dcc3d96371cee1ec46e943e9aeba260a1a1c4c9061208cc25383d7256e5ca41a1845d07d227c6b6289ed8fde1f7c0114983848e260c74e8eb31c96009473684af3302265c48e928f1d5a1b6c12398bb1b45260e4f6824713661b6c467928f2aca271424884d513224a544c1949b0a7631a24f6c24713661b6c4f5c2472fba27324f3c87305765eec45649e58c32353a4d0c9a109a9274e9d6908e939b38e49628d8e938f040c39b49c58a76328a4e0c887114e5bfcb8349bd8a7631524dcce9f0a76332a3e4c7930f9220c24dbc7f70f8e20b24d9d28f0f7d0d0e30c853b0686328a4d1c3090992203c24692dd2de621be218886f3071268695f96fa9317055c418958f20561e54478493bb28a4a544ee86f927f91ece086893b200d0e8624c83a10f6502863d08399014259824c4c2ff023a12bc5cc977c833b132c14b84a50339260e6ce99451c8925963398199a8e619446d784cb03312546123810d127640924a3c8ed120d24f686a9557220d24b6cca892d306124ee6a380df1a09) (q (ReplayFast.packedGroup 6 0x145c2ce48f5912622641ba89ed2679084e29f873d0a2a4484a1293bf1f16084c839473191da1b1439886fd1241078e32686fd09e623d436294010d421cc40f1853712a24f9c5a286471e224c824a8c5ad0b5e041c0ca866e91eb13cc4b6895108b21aac783904b11e925b625397bf102620644acc1070edb231c4aa89ec89e7129c3268893113223244f684f30ed9254632686a50d424f4c29b887f10f6041c4a3c37709e524f6253864d046a4e6437985ad0bee5c1c449889913da1db608388c686ff14949cf852300c6439c3b6904506fe455a498c5f329fd1a8e37e86a292432d14beb491b8df21c1ccef89dd322e30723dfc2890f7d246611b98928f7f1efc078801e921f0c24ac0490d89626602082c1052f49225e19584b1096e3022434c10708ed1a8e3238b4522610cbe37c944083b353343544105846604142d38aa6836306c40ec864d2d7a276c36286a30a5a21a20ecc1e303b2225a0d8cabd094a08cc32696bd01f61bcc94793ab2c0e4b9447681b10b5a14e40f9845911ea440435586a30d420ecc03680790afe57844658375206a3de486a910b065e13e42a88f99142907ce0f9846e91eb1bf422c91050d86191c5a2910291e3129415d881917ee27b42bf826690b352643018893113216b44f683388973592ca0143a58c5a14b425c41eb83e607ac00f4263874a20349f097ff1126098c1a687a110b123b69aa9078919f3bac423489f8c32183c74d489781fe4b92434d62f2b3e4f92423c3cb087d1efe3df801e904f227c44b8ef69013666c384480189f2008a3e5c709124205623dfd3852a111e0e30798fa8e2f12449fd45b593d215ce4cd998089d7078c27540ff81da03fa276c291082113ae0ec801e89734f2c0f1974e88b7050413242b18c5a0ac2205c6c30f5d0ff61fc804687f70a443cb893c86630cc4bd043ed87fa562420140bd84f24b0c1a488b72ecd025e02395f30db608cc023849d048e4bacb0380972cc63d4c47496db2f8a10acafa9625018e0fec05e84b912b213b427593db0cce211c9de949f1eea15cc6ac811d1b7902f602380972c0e23a4b1292eb2f8a031c119849d0302102a04bc04725d6127412387830f2657d4b1287590f7e02f41f6845b097213b41dc8097000a16d4b028a9b0e2d16d6119842b2d821fcc06387b92a91025e3df87830f26011c24e80bd07da116c25c84ed077257d4b1287592c0e4bac11982470cce450c2da861914c644ec21596c1012e031caa447bf808e1e4cafa962525d6581c119849d12b2060424e8021097e281a3c9c8df008d1e0eac680468dc3294436b88268d27259c54b4653ac3a4da45fb42958d762d1a058d4870529011e02393e3016116fe3e288b7121d14be297997a816302c457880468adb4a5424892a08163011c3a180b0838718443ca86bd30e2022442085bf0ad902c602380b11b56353a058c0b10ca6351a058c0470ca6237437080b1119e091c30880470d26129c0a68abb1a2a337c4628d2f023a1f1411d81c28dc32bfc349c3bb12a1194e02384a911ba231497295f921f9070e55984d70dae26444cb8827252a247447e80d701ba09240e1898a87d31eec2ff42b589521882058c0471b5634e2023c04701620fa4be487e7311902c60588d4d01623ab474e8247008e1cac6d18abd1c3e037c15a97c91c950ad655e8e1f09625a844c989672c461f1452e41a191da256a080c5a710d20ad2058c047016204040d085338fce189ca1a95c700964f0c10f43e9adf2011a0d0c0b1008e1f9c31395c7008e02c43f38bf70cd2581a080c047243a02c60d08101008e4a2cbe482472df202c21c9c49326990d0e89d884d21f902c6058860f1a8d068602382470342236c3d981a1008e12a446d880d27c233c40e9c2e30f0a4b94b9d96c10192180a0d0c0470fd2129c080824703420e4c63b96a91345068655e96f911b656cc26281f9214606846618d9d03763a0a0d0c60f0161067e0838bf6820334e412380472ae6383c46d84a90e565724cfe8d8f1d2e5cecb6092e50c1e33dc063913b1c722134b4d4047808e04046a640ff81fe007a080c047048e3acc74e81010402135c4cb899511fa23ec0cf8e4b099251f440f88870342387c28980251cda135c4ca88fb132e23f448e8993137e259c25484911d5a246c06f87cd0f3208a40ac8155106220b42e2830300ae1e3c4008a032a3506864438047095208cc1238eb30d260c2448d818b045221bc6f3838d25b9067e36d8da30962009473684d713224a544ca88fb12de264c1188491173e0804745811d0dc65f5412481b3033e4a3c70f82ff26064f244c4835d07820f1c1e287f91d120a3c03281d3098a10fc4958931110e23d443b87931155067e26b8997123a3ab4b0b8c2683071f2c1378326820709b41378946812b04f4c754047808e353c04a8047048e067c0c18d050206124cc588cdf0df25d2c94c89990226263c52a881f289e188c9104183848e067c04a80470c32060c26d87f125965b9443981072d8a135c67989950f2e23ecbcc4183aeba337c0abc6f932b21c1a04ac047048e27940238d4f033e011c04a83bb048e040c6828d15095e5a844cc898f14aa1adc9808d40820734143fe8d46812b067c12380470202025468a991919bd02c626d8d150f06337a04ac235012a1cdc06980f102060b5c129811311fd) (ReplayFast.packedGroup 6 0x1bd40ab419791e2065a0d8c09903620a5429d8c66852b02640d882950a76317219bc9e9133629ba14ac09903620a5419b834d901a0d0e27b88db11a25ffc449837504aa0dfa19bc3372f7e1fd429d8c5b18da29bc5d58690866f14ec25786f518c2316c24982ff14de1c944c98c430dc61b9447983c3088d0a5604c81b10a76129c26b8999131e1c2435586b718ca19349f388990afe13d2091ccb326a639d204cc099141a048c68781a9846612a497296c101924c82091c1b10132283409197bf30021fd41dd81a9052a30a495185f121dd0a5637c86f50e0e24044f18bfd185e23f434841a998c636346c98d5f0f9a0a5204cc1b1013238dc6498d6b0dea1be438389dd252a4d4c71593552f7e236c3fa86bb1c7a06a46f687cd168d06a637c86f50e0e277494a9353041638aa04cc1b101325efc44e9801035212dc19b8e9b19721bd435d832b036634f419e82330be64c8219bc343036202640d486f9096e5efc3fa889d26aa0cdc1a6998b13ba278c94a88fd049a093c41781b302261e544f989f71d1d0d3637c84b70fea1bd4b61832f13ba278c089929511fa093434881b313e627dcc118e0a86870264105c89d12d906a6bdf87f5300222746318d8d1b26662c4f188fd0d2225b46af4099843606c40d4820b06863a6c73d809919710d0e37c833706861fd4cc589dd13c64a5447e93531c021a4473a4099837602621a1c6f9096e662c4ee89e3252a23f412793530226380473a82850f9a61c473943378df212dc6598c850dea5b0c3e6832f13c6044c47e869110621fd4142879519610a1631797b08417318c6c68d931abe33643e686f533165f741a141a9836206a436b86f519663634cfb8e748353273437c870713ba4a540d48e7b26a632e20d4c9cd096e1be438389dd252a09340d989e311fa0cbc08984a70352082c9a986bb1a5208cc478857f08b227cc91389e512624892105c7f5022632a42928813041623244ed88ec84171fd40d9803313e6103c48d41a9939a12dc37c870713ba4a5412681b3065e044c253834d26a634a407c824303522364a4c84832b5a082a0d4c899112627b427995c8832f08f442c81a9032e14e41428336869b32a44fd834d09e623b24fdc1b30066526420792f9307e43541d1845c93e717b419e49db9192616c1ba49cdab06336248dc177226e3fac86d42b1856220ceb228062836306c4b7c967b2c8a4e644198063327506c626595770361245635d987686ff0dfc3fdc4a31102230239fc27d08091a463e6882c8a4b0e8c417879718e5111e07d8c5e876b14b431789da8687277c4f189bf11fa171c41698710b461fd46c5862f30590a369f088931399078e2968635026a078ccb585968247048c0318a0d101a4f84bff889320f20f5c89d862d101a455c41090fd06860ed4429933d22a20ae48a580230f6a1d9439f827d0ff64344502931b04e609d4803802f31825fe47c54123941a0eec87e806394621a444ff8691146228545068447021a0a3403185910b0e27ccc1a817f2c9d018e302852d0a7e19d4045880521da40cc7f88f7700c6149406089af136a24544858123291a246c15c81b308ba27ea146ca0d146a28c42968a1513ca18044ed869710320aec019828d1da1111e51a844714611a4646d9399046a28d45188a15141a132c15b8a37021a0a2451f8a09051200a4a08852d0a7e1a445118a3901520104520d8ab0f5128e68ea8a39057224b2348c2350a5a165c34b97070bee1a4251fc0290a5a14fc22e82b9015228e450491d49473434c876942d1eed28de506842a851b204ca2f8338809b0a340268049047928c646d8a30946b116450a90e8946712a4b604a31968a1bf43238a1521dd28a65118a0a943708cc9904a15941a236c1dd45c18b8219c2508c77b0d4128361fc81b087ef611c1fb88c0941713e43d346a586ea1a92504c5eb26410af686e82bd218913ae275935e940f0c34bb94a038d86167a500c6c3206127fe9d28ade93f70abc4f985910b1e46ca336c64d0cd927e61e789ec93ef14b44f249f5af7e2274c2940b58c9a59d405a806d00e256124f9c52d0d4e4c4c4f5c8c931d50fb613c83ec8e634be439849e58c02533446486a88e631cc43bd82f893b718042fe88c928a11cc617c873105e10a269a481e9051107f60fe8f7891f308dc47c42afa5f257bcacd82af2bfa5ff21a2c34b0eba0d124e6c4f706ea008c40388d0938b159c2ad8fb89387129c1fa88c30fbe041c4e0c8192ffd26f6687994519b123d647a914a93730444ab5889306ed26ce71e99451b25268e0699636931b1fd4b2c45978b2e01142cf493d893e4ae2442c7df0fde592c1ba90d8869b224c44c89ed2f410ace25684af180d098e32686a100f64cda0d8c1b10566127c40688db34025ffcbdf826311a21204449834d05022214202973307fd0ace0d897cd03620acc44197a10fbe1fbc1ba90d904ce0b02159c1b10dfa24f444197a10fbe1fbc6d4837504ce27b4326896d06ee14dc35086a90d864e9432382b293171dec35349898c32183c6a5498385820fca47ac545225d1cc63ab87a68c831bd4c8741b1aae606c21d2c2350c810dfe46d88ec8563591483c42138d960e920f1c62d0a5a0ac412d813b295d06c60d886750c9a078c47686c50e6214fc29693e726260794897837f135a4bbc10988f49243)))) (q (q (ReplayFast.packedGroup 6 0x21644f4899b0dda20f4291853b250e18342264345894a0c2407c83448ddb20f437682e70a46000c35d881d10b225b46c9481d84661bd44ef89bf2f92364c30692e52b06034c6af87cd0b8e168c09b881c92db1834384491bb14608f245ec8eb1205224e5fb887b10fe0b04bdf473f825215be097801e85cf1bd437c8ad90a4620f437c89dd252a4d4c4f4899b05ce12c4ba599810d7203ec6fc43438ade2fda173c3430a4620f437c89dd252a4d4c22689e111f61bb445e800280770e1cb268893113200ec2438311188a0b9c0d2873e917b1be494a935328fa207c443871f31ba1e5473941c9898208cc252830901f207221a1c6ed0006203c1a1452390b21bb400186b9107a148c45e8ce30c1a23c609b881f0e120a1429c48bd93d2266c26b8cd88a471bd437c88bd0e0a1c1c29188ed903e1c7a45ec6f913ba27a494a899b26a634a4ba58cfc91231834cc54885ae9633ea25cc4c9072208ac78084c907220c2444291a1252203d414084b890d31bd456c434b89820e4418497bf1036129c154812f1e02243c99683d106952166be480029097117c888483db1a2000a419c8fd2b1d20be30687718f9a563a38fc13705091c6e4ee929526a62e9a376c00300430e6c01046b9ab62000a25fc13705510f5630286070c1a04dc40f97b11b350d6625f934903d2045411a849d11be0084af68add11aa032c4498899091a3ae41ea83590771197625982912f6d194e24e94688b2f1ae45c1884a8b2b1aeccc5963713be2d1c08989bf0fea171c2d18ee68b1b037c66845758c5e62a229cc6b70d763192294d203288e4152291c6070c1a1aec66044f5943616bc11997030a6e14e4083818c869705b44f6834b06920c349c282830045121646f8b1e80070fe4001447791be27b4bbf998c88df18343078bc2884f36843098d94881b1b0c2c640e3894614a2015c02b01c50a3646d828c83e71bb40f943b58dda11ba024c0490ca5066611a819886e71dd4206436391b6109a1a6c75109090b8e50683fc856315d432e421b89825f2a0f1c4cb17390766258979a819f2b04b83409989520b8a001c34d0132033c001806304361aec5a2860503c60a240ab8233264217cc2fb85af2e0603ec32684a9103215fc505810703b22fdc23b81b32aa606240bc820d03e601b449984591f5e4a546ca968f1cf90a266a586131a7d078e00180992cf62d120cbc4af095a38ba031ccbb0c26331a001c34d0a5a14fc06780990cea000c50683bb21fa43b40318409113a5efc87d88130ee2148c4d689b113fa275c448871f0e36218443182cf21f21d4c3ac90f321ea20a43e8400383c6065c35d864d0d864f9c44e8f1322864c84b8183b50b5e000a12dc4af096235ba0f1c0990c0a065c12d81e305625914031935a84b759ec12d883325d1096e265967b141a0eec11a9399021a59141448063056e28fc8884197819e02641a68605198e18645de8c530952193436181570afe4f9a067c34d04b613d437a80990c1a181c10d8363019e366c5a286bb0df259bc195934d022606cc24984911c2e39940cb8d44819f096c27a86f501321834307821b0d76033c5068beb1806124c9eb40cf84360264306825b019e0d8e25784b11ae9033e27a821b0d7614b412d86f50132183430283731aea338c11984a90b2a1314bdf87f51026082c6b4849305fe29bc06a899113261b8c372896f11e60d8c1e08113091a17f406783128b2b36242ca8d6909260bfc53780d513261b8c37288f3078603ec6bf459581f208f42ca812b026205e22cac4a92f6215fc500425badf216520f1c6bb0d86078c12d4595846a13d437a80990c1a183c10d84cb2cf628346088c03095e124c17f8a6f01aa26445ec86e30dca261425492e90782018c246968b01965efa27ac0990c0a086c303860f0c1a1bd42ca834d1786326c6368cc1095e13d42cb8cae89eb22749aa84f50d5664422cbc52d0df2326c25783730d56193456f86a10366221c944979b25be25021b9c6f909ea4d3424783728b2b5be404c860d0c1e59ec5e1435991b613dc1ac452589260352039cd930f121132001c52d15be1b0c03980030b2a1a8212dc52d026a17f42d797b13152096c2cb883d2425055e254962b04ca055a1b9d66f0656044c0d9837286ff23dc4da435989460694461421b8132086c1ac8e370c1a38f21acc35901320dfc292935506fe20bc6c98e9b1cf61be435d860726a606ec74a89410a5a24dc10681890c9a0fd4361866f0d4222f444c857f003120be1bf86130c1a3a3c35d935b0d86116491445258c0a14946c98e9b096e1aec30386f509ea3a52292c89f0c2618347478c290a5a34dc3268adf0d8608cc25480fb0d423ae41da970309e6232cc3244f5865659bc0d9811313ed0dfe659860d19710d66b7c80990996181444f84f52ad60dfc74d8c2f0c0e3a5409a852d04a226e42fe869717e616bc2cb835886ff4d54088956b113e0dfc265860d18521aec09a825110261a5c9148f65167913d644f85251d3630bc30384f51d29149644f86130c1a3a3c61484f5826a111e36183b486ff32cc30696f919710dce2968285299a0dcc35441b18dea344a0c6c17908ed055e11997030c02063429b8868813302640d881570a7612c426b82958df226444cc9295131e093438481b30d6e2b7c65d419781f2065a0abc0990362) (q (ReplayFast.packedGroup 6 0x1bdc35787051a52278447d88db013e67c21a5d2ad0966343a185c60d0aed07b61e584c5088607b2140c279093e5b8c18584c5079608d4bd6828104fe09c40f39707119e094a0f6d4fd034a226c152932a8273529416d97a081ff1bd40f6834b0466129448783d107f20e3c37b86af0e0a278449b958308ee5af409c81b301fd11de2528be12dd607ba1c7c00308550d2e0f68003071e0d2c5e786f50d5e1bdc38289dd252a0aa408981332b1633621c7c1ed09320e3c780890f09ce107e20f947c869756c412341ed8dea000c23b958d0b1e560c604803706962f8207fc1ed041a03fc283469d8d3a2fda2c7c4c5048e38e42c7967b1b1d163e35d80f90dea1bf437c98f90e0a044c4f08937157a08f474f81890c1a15dc1088dd301020e8c0b9862f14521b547488795241511de00184770b1e1abc37a86f70e0a278447d869f10e621fc43d88ad110e0b2a049c8bd01251a7e25388c70d3b1fbc3ef869785b617264aa82ce8b1f091cac38d3888ef1bd42c784770b23336401b8d0e88ef1bd437b86af0e0a278447d84c508ed163e2c788690df2363cc2e88911b49163e4f088fb1a72131435d847791be0a4c46a87270e46221c23b457793c223ec4f188fd0f2e4b24aea98dc897b0c3c292447384861f8c338446f92f25582215d583048d109e243847d08010fae22193b2869712943a04345a28644ec36a85770b0616442c7853f225e44847c5914b0ed2021ca7999b4864362140f74295848e1e4c17187b283df1abcc6741c99066278a0d4cd8f170e39da0abc49504d62a5c19280d308e6246a054ccff092a02a467640cfadd21f6204fc8732a01018e09983eb16c900ee098809e806f12dc7044003807600dc00186fd00c62834be481ef00760fe401b8cb30006018c5de8c532f92331c30c84d7132e23f40678cab095a0a52067d7bf102e224a031c003099200ec1fc80371966216403180cf0dae1b7436f8c530db612a411980fb18ce32842588491330207644c8899903664a544bc898f049e1c2408986ab266e221c44e857f19560f0c5b085c8819f00dc42c806300760fe4659800318a608ccaae8c670df212c4c7d8707022627a44cd96a119120e441a281c9260e32acb258717194100de01b8a0d0352033a01bc0032aba00dc067803b000620f442c958302ae124c24880fb1bf9055e09184d3122a264494a84270df207649a981b3089a184c56f8e7c824712b42588d82822b12c4b90403787f200ec35d80cf00061bf41a58e0d022a30a42378e9b113e1c244ee89e30642374401b84a9252a0fe401d80031b1a10acb6086f902460c3c260829d30ad0456001955d07f200ec1a580cf0006363437c883d022a662c302881f02ad11be25e80ce86970fe401d80030cea0b8c1a5955d1b190d2e067867505c603e425283f900761aec37c834b1cea06ec25a98a5311d0d2e33a82e30696000a067c46f019e00ec5e980030a761814caa898925fa204466e97b10df216760898ab288df0fe401d8d36819f000c01d83f908de34dc26b8999131e04cc40f80cf0c0a662a291c4931a0511be001803b31a21ae42378cdc884f23b4213446f87f200ec37c8d371a5a340c25884932e4104564ee89e9252a266c091974b02290c466ab87972f2263720f7c03718cd018e01d800311da018a0f4c087041d04566b193531c0902a61358324806f5a5cc68947d103e05140678ee703d207bc34f86970d3a191c2d685af003e0dd40548037071204541df40a98a3202a43d1859c85cf124c2488bf88077000c97e82e700760fe46318003062228345d78c5b0ffa5f24636431185ce216401d8c6d07f2318c00195b118b6124c37698d128fa207c38f8c61110e31942568aae813f027c0bb403b85ce216401d846f141a000c37c86f50dfa1c1c18885232ca64b94215810b0192207c7734311af66000a01dc2e710b20fe438d86f90dea000c38389e313d223f44cd86b9131a634401d839709ae32e4642877118e500ee47886f5136263ec089881f099243641c3803b1132121c188845d034a4c524d8c8f10dea1be438389e311fa32e46548c85096a1f34ac7832f18e6044c40f803b8952132401d90d8931b000c38d83f90dea1be438389e91336278c47e89dd12f2263465c8c9f190a1f34ac7883d19520f0c63984b5072e0cbc089881f21b2568c1c2498d89625d2ccc08c8091e31bd437c85230e0d207608386c327a64cda38dc0030c0e18344768cc08b2b124ca4d452393d2266c623974b189d0b9e17380030a461c6c1fc97c90c1e283437a86fd103a037c47887cd0b2923c629d8d92903b14ec6af471b8a460b9c00183f917c25f245f585a38c1a14ea291c2e7141a1bd400186f90a46183c38389dd252a4d4c1fc88590e36207437a86f90c1e1c1c4f188fd123a277c4df86fd0b45207630798d10a76380238dc6f50df2183c38398d10e35148e1738a0d0dea000c478860d103a148c50686f508ea1e241ea481d8c1a1be437a9663103a2b62478c6f90dea1c1c4ee929526a60b9c506800307f263441ea45238df2300c2918c2e87ab1be460e84b107a92076cbf871a8b47037c3e685c702aa20b42d1898c8687278447d89e311fa563c3cb87c50685149626093948a4712c429243d597f6149460e42e780060b9c29197c907aa23c2376c8ed0a710ab615683848a47) (ReplayFast.packedGroup 6 0xc5426582352e0e14d4443842f08661a24bd682cf0506031a06cc0030dfa1b5435140c78a7e1464a0c90d7230242e205fc4990502110450e40a980aa183c0a486f500e61bdc357870313be27844ba89bf126e0fe405480d919b2357c57382332c0e4b94b2984a901be062408580bf018e5dbc6c084c5322612346bb83c1092a0f7c1f1820d300609b443981bf036e23dc5fb89a90f8a41242e240d9815201540a483f90dea01cc357860f0dee1c0c4ef896713ba272c94a978f1c1206f4ac5846d0956118408980d92f92207ca3e88870d12148430185af146633fc3cc8d3c81b337b43cc9a01136502a602a814907f21bd403986af0c1e1bdc3818003094e02a406c8d9303520c24264881f19b2581c9729653068623e4a01838d1aa506a602a83f901b2000c37a860f029201cc0548d930d5e1bdc38189e1126e278c47e89bb123a070c6c581a92c0e4b941a1818901a603b46a9976f2c6e1f2c0bc8d810226020429882a32eae01fa0d4c05507f21bd40a4859100e5036637a80550c1e052403983f9094e1abc37b870313c224dc4ee92951c1206f4ac584ab02260364184881f28fa0e2c987931706de3ba421840d9864226f2054c6fd0d5e01e641088db068901ce00180970529015603c80030152036402a81b50db61bd437b86af0e0a278c47e89dd13962f3c03996f91a7a183461281b30f9a1a443fa9871026a5c1c69a88870c5e138434440738dea1bdc357870513c224dc4ef89bf13ba272c441935b2f42236c3e28e130c1a01cc69481c12ede223c0c486870dce19242e04073a6b6236c70997a11106128c26583cb2dc61ef43f9875d07fe110c2bb8dac80ab036405480790dea128c18582330d7606a437b870513ba4a5402a8be12d8206f48d192e5112e0f54063852480ab1bd406c80a906161aec0d486f70e0a278449b89df137e27744e5929500f25f0c0d680730c1a0d2c3e680551b020704bb7888f03121a1c11e86e72c05015637a807300061aec37b870513ba4a541a587cd0c1a07e44f188fd0dfa06f4ac591a302260be4ac78055072e5c1465e961906d50d2e6af91a31c0106b6054830b01c70f2c0d697052766110c07141a980060364054830b0d7601e437a8d8f1c1e0d2c37c81a91d3e1c141e5860d0f9a278c47e958f07d6374a185c0d9015201e437a80031a721bdc357870513ba278c94a88fd19b22f3c01b958b2346044c694935b11b633fc6878d3d0c1a1f34ac78ced08860e5c1bd40d9b0c602a605486db01b106d6b3d824681b301e405483f90dea06d437b86af0e0a27744ef89e313c225e44b388fd126e0c2c1c78d9317c2357c6bb8ae70c1a1f3424a958f1aa6024c6b5813728fa06e41cb88871b020e240e0973e81271f34ae580d301b20384c38823d0312083410881bf036e024a1c7c6f5015206d437b86af0e0a0e064f08937064107be0c481ee861706d405483f90dea000c25488db118a1f84be4829303f2116485882f8836b01e405483f90006091c5b98e5d1b1e383c37c834b03523a7c26287cd2d86277c4b3897502ae374c0dc8e390d7606d20dcc137061506d637c96c313c223ec4f188fd13be259c3e6860d092a1bd4ca098f92b961a440da81b9023e03843fa87f70ff223dc46c887727510d2e2548d8f0dea236cb1288c50eb20a4c35d99891ced02a605480ff87f22f3a054d67b0151032e265984528224e6411a849d15ba57b40658b2a815301e437a800307f203fc69c86f70d5e164438289dd13be4a544b38cd91c12562ccc48d1d19fe34f423681131a521f34054830b872e0a741c440ff8dfa1bd446d8d390d5e16448a1880f073e1b5442586431005033e1d684e8813f12cc276407981fe01e4c31849f0dea000c04f8047183a1abccc48be1046a132c9cc9411308a5c7c5d897710026220cbd08405308e100204fc3810696132c24f86f500061aec04f839107460adc22e80cf0dee1c144ee89e1061625e449b88fb03820e3c6db84b32a0210ac106438f8746083c040892c819f3a7c6e9860d0aee662a04fc34b099608d4001809f061204cc0678252813f000c35d83810696132c24f86f5056e0f4437b870513c224dc04f827908ee083c106808103121ffc51184e7140e06941c7956c89cf132c511970712a61cccb928ceb080911de0d98c24813f1bd437b870513c223ec49b89dd12f2117418581c1013e36dc259976f2a0210aeab0818910e65b3a04fc20f041a02040c4809e861739ec1858dc887a31aec265849f1d3e1834cc5857713c2374c49b8279026a094c0d9820d041e062404087ff11065e84511838f93f210121c0d6f90697000cad8834a86df11741c081c106dd0e066c081bd211d0d2e0fc849f0dea0d2c0d486f70d5e0be43829989038227744f08d6b12f224dc259888306de5dbcab08279302506a637a81a90c1a3a7a1a5c1f90dea0d2c17c81c111b6428a1b7c45d211d0d2e37a8e770f12363a04fd1b31446290203cc0ff0dea000c1fc8079094a027c3579583183a66241b78be085f338ac01b8d80813f10ac03cc6f5179e34e404f86af061213241c88d293312336411a813304a60e0403c94a70315027e69c809f0dea1bdc35787051a5207044f088fb126e27744bc8591056e132c22c820f01020d2c730860d111e15dcc6e8dc30f1a0e8c17c434b8382223c1a5409f8dea))) (q (ReplayFast.packedGroup 6 0x1d0c12d8c951912237437595c884b7096c623825b046612a446e934b0afa57243e287590fe6135c3dc87bb132e234437988fd0e661a3cc388b0f190d096e3a187cd066623746248b372aea096a199c233095215f446e934b2b921d643f987b90f76234437987330d1e5692190c8c3118a1d643f987b907d10c4641585bd25910c2e25387ef0ea6231a17cd23d24c215747e742958b421dec2cc428388b24772132c8dd029a16ec83c425b975a037c6234255823a1b820f3d7bf113a18220e1c233094a243a0d4d6bd02f2564c00f4117ab921f8427b84a9022d01d626593990bee2e52015c1232aca070c02a8003005601d402386af17a634dc51d96f91a9501d6b3d802b805601540018d470d5e01d469681a919b9070ec318122830f0f0c0c3412382461b6c015805500060fe46a38d211a5a0f0c69b8187895a1c5c237899082470fe402a802b0006061c35780750246394c6bc81a9825a1b64cc441238352048c69999811b0626441e1846e83533634cf28e74830f3a0c6ce8e671d2e06ec37c849103b101d60e081bd1b0500ae0d486db035255940d4805500060fe4ada802b0dee1abc03a86dd0db21b7c0e18d791b1a36840c384d71322264c4ca899912de272c47d898f0e12184c07c8d6303ce06e418841e792ea259c6bc8d8d098a10246b7825b26060bfc1e081e703de221c46c81e90fea06cc1af94190d0907be2488a27115a20a41f041e9898a2364b6b843e83cf124415c879702ae117c5138825110e11aa07cc0f90d3a08f443d887f037e19844a341c3800601540d483f92b6a00ac35781e72c0e06240e187091722227c61441e7800601540d483f92b6a00ac0de80750db21abc37b81e728fa06e444393410d0e12c44e58e9b1ba2287c92941e7800601540d483f92b6a00ac0de80750db21abc37b84c50812074c49f894312824a544b3897512e224dc4e7899113ba1a1c3428709110e079c46c87f51032204c0f48d332e9637f20f4ce5b1d3638dc7068613096e041c17f8bf706be1f140ab941883cf03e40f7823c83a765b4c95968280eb000c02a81a907f256d4015807513d2266c0e984d71b19074e001805503520fe4ada802b00ea070e001805503520fe4ada838100573a5c0238d9d1cce3abc25882310df21244cc0899113264a544b38975049e044c35d80d5122a1b7430286132f5e06fc5fb869d0f8a38640ab8de1005606e4722402bb302264c4b38491166e4c0c17f802b31960f6449c41bf90f621fc16741b5912a09c412a87fa835306a402a800307f2351c69b86f70d5e06d46a58a3b17a6067c29d84d70db218141448991132a272c49b81352f5e094c0d98687041a1a1444381890a425c1c2fe94cd103216bc08381e70a2e19c20dac8db09ee0444ab58271100e1f842ed41a980aa000c0d48b711a6e351c66e81adb21265b20d4c0550006351c66e8d211a660fe469b419f8d761f020c3c6af1a6628ec5f2417baf42220c3de83ff06664c62096c4b5111e4d02093c4a9157a13dc40680d903a64f8208bc37d100e0c12085c459211d027e17f83c3092a09ac04f97b912f503ce0968a2f024e09943b1817908f603cc1b581e7030d031e0e0888f255901d637b999680ab015426680750dea000cb3d96f7008d01d603a80550dea000cb7b84cd0dea011c06c80c68213124c06ec60d333d036625488db101a162431a88c527c2219c12a87790f0a217430080d782ba4b92063c0c70b463692063c6bb0df21f02054c44330a101d605480550dea000c06396f709261bd403a96f90b46353a063c6f52dee341203ac07519bd02a602a800301521bd435786f70f8102a62d195731a9d02161a38365118d01e6257998080ab01e405480550c1e052437a800307f2011c35d86f70e1227744ef89e1139626fc47d80c70e564ba40428145103e5a5ca3e81b3110e1a2434385210dce192430185af0b5a221c25480d7116e1fcc239972503560f9206bd77f17ed021602a80a900f20fe406381490d761cac307870913c624744ef896713ba25bc1dd80850fea2064409819f0f8a517c3f98b470eba384c71e80df2a520bfc3e58dd706520204230965b05e902160018055015201e41fc80c70292011c35d872b0c1e1c244ef89bf13ba272c37b86f52e0e221c06b80df0b2e58dc3e58113010a020c12981b30d0e1b9c32585c70b861f343e7850b16fe38f44cf811711d5035e054970700aa01e41fc80c70e56132c30786bb0e12278c4dd891d11fa384c0e18ded31ce26dc3e48b27110e035cab28dfa81af183c38489e111f624dc4ef89bf115a1d1c4398875047a2fdc48380d30f8a269c3e594250b89031e35d860f2732044cc82963680f302a436d80a92eba031c15b86fd00060154307814905c61abc03c86f50dee1c0c4f0893727325044bf180d9036614fc0f480d7119217c4982803321b6223ca0c40d78006031c05486fd00aa0524a0884cb308a07ec0bd939902762ec408482e30d5e183c03c80d90a7e06ccbae82b70dea1bdc38189dd13965c1c4438689172a17ac86d8ff904be4e7c03480d701ba0dfa063c0a90dea01540a482e30d5e183c37b870313c224dc4ee89cb2eba1bf4001814905c61abc03c84a70dee08d49cc94112fc604ec0d9810f01b2042c0f480c68217129c40c88c90be217dc89886590ed9031ea0881b30812) (q (ReplayFast.packedGroup 6 0x1244269899711fa26444bc8d33026e51f440f888716063a347038e890f9a61c41428e7e826713342d9803b096212442698991252a05dc1eb828304622e9c8ec813285070f5c26685b300760804118817708b212c424884d313224a541c3838d009a0e7c26685b300760804122823102ee0f5c22c8d3305e612c424884d313261f348b8837b23ae0a0c79d852d0c5e4a0c3f991db05f60f8417f8dbe873f13342d9803b04020914118817707ae116469982f309621244269899711fa264494a83b7070e1f341c680d706f50e3668b8d311e120d1206bc62f015e14b4254804d01ae0a1419089e50fea2334b918a1910550e1e6fa8e0726a606ec1cf437b89621244269899711fa264494a82310f9a61c47208e7f26a61b8c1a242f39c963a2470f81f9275a3bd41a2428d8ada5a0a0bbc28d02ed013625495d100990a3624884cd0b6600ec25881b931a2134c69989931bce3acc6a68e1f12ce25d43e6815682ef12c426685b3007605dc7278df51a2e1f34b508d331326265c725896712ea23f4bdf815730e21fd46df8e41105614b4057862f0f1a280a0bbc4b1099a16cc01d998113224a54b41899711fa0f5c100828d02ee5efc44e8813103206fc3268bf71aa2006c40e816a851b12c426685b3007666044c892952d06265449b820102ee4d54bdf88b70f72517c3f9875b0c9a4bdcb2e81890d561b0c108820d010206cca0784f51262350c7608f1482ef3acc6a681771c3d02164ba88f305fa021213bc481090e0f3cb0741a380765f2401d81a300ad08561358dce83c7236c31a93e10b6e18043c2801883ab56cc23c81b591b618d4406828d30c21f8446041a391b656d40da81a31ae608d4b2093992ad604443bf85f709ee078a0d1c8db2b6a06d40d197ef03a9078eb92832c83ab33840f18d3083471b6c95984a92b921364b1292e51ace361c6be87c5031221cc06981a2836b06d406c8d16836b03640da97c31a4906d6ada972d01b2236c68397ef04620bfc5378d31132220349f0834501b63d7c443835b07dd04fe27b88db27ba226c0da403b8076015c9458d4880930e4418480488267393c7118e71068a3a32031c4a706124b44264822b2806206c40a8338807700ec031805681370c34bf34063a51634ea024cb6514ce131c09981d503b6018c0b6809a8077012401d95831aa100ee02495b10075021625380848123371c72a845707f500eeac18057060a34c468b8315029259ec670813f1a4a00ec67a8797012236a46a6409185220734447841712fe26044bc8963128a287c16182c52e4e22bc455802f02421ac43a682771296024201dc4a7074602ac228838d07da5a8c05e9687160e1df407482f30f4e18bc01d413fab0659ec6708d311a2e12bc1eb849107864dd44c8899712f2258ca5b8d4d027e08544e1413f9a62345c67a8457055e1e5c148841123860b140d9813f0f5d0856ac18d312cf6338468b849126ea26444bc94b71a9a0e8c05584f307aa1b14326933707a24f9c10a8730860b1314253837b11ae2064409830486f70dec40c88131192129c4ac437b898a129c46c82db118e60840df404980ae01249458d50813702ac1cb816e8093012497e80490136015a0c8c9510bfd026e04d928b1a0d026ea3e881f0992135c3e681371326265c4b388fd032261c46a1862f01365ec4b1380d306f60e020c8c23325ca581c95984a901a60644c6382fd070e12341c5842d31bd0126b3d805707c6012467043e380ae4b9406980491ace24446b942a391ce59fa0d1d6232b8a2a8a0c9c1930346007a0bbd2e50f9a034c59b404980924a2c68b8d0705fe124c698801b09625d2c59b8991132e034c47e80db0226026c0b5d8711a85036e94a97da809301241b7801b1a0e034cba5899711fa61c46a1809b0226036c0f286cb13e9026e317859280934b94b0384dd01364acc024813102d605dcb0d862f1bd61ebc879416b8262026c9598049098a0edc0b5844b05465ebcbf2992510020bda1efc81305760ddc1ba826687b30c446e343d58d8a1934279866d0cde0f443af88b710f614dc1bb80230b5a4a121e8c6c529790e7e37199a486231e5c188438f8d9615d21c6c3a308a24772183c5a50fee1f1c18387b6870333846a68d310df60734447867708c607621bfd66709a612bc6b9430b94460c2c3d4437d9d4237543cb8e930f5e1ac4905437b9a76338400d8d0719ea5d2c3ea89930d2634921b7cd3b0036341c59b8d1681b734ec6708d4d01b6341a1b5cc43039a313213fc27f003d078e9ba899112de25e40f14365876e02bc0b8435989460dc2065c35901950d2e27785fe868f1b04023433388fa0c3cb60405786664f8c02b4345895e0f0c6188a6e8667315c02b88db024d015e1fc805684ab18042db9859020e65949e9405784aa33141998bc1196e333430884d71326265c4ca89bf123a23f447d87c918ae12a436d92e518d6034c0ac88ff00ae044c08e8c99099251f440f8887045231ec9878c8d0f9a61c41a1d5330b890cceb3d8255196e31ac2588ccd198a315c254960725ca560c0698c8d0f9a5a8459b8993132e32644b388fd0992631cc3882fd197e099647c836b04b704bc40f862f2da90956072826504aa0ccc62c42558e86096c6598c93190a1f3462784a911ba4ba41b88c63095655d45dc861101be095212dc25b18a6) (ReplayFast.packedGroup 6 0x7cc68341358c520a0a06dc29303a6036c1078251026a0f22128c20109960942149c1f3016635220e9d76101b707cc05980db02ee35220bac26b1ab5036e10781f32fde02cc0e981751a92036c6b997a10f8a2cdc069820100a25bc49d681f91eb61b5484b40db80a25cb406d41759a925cb410084cd317a5fbc2d3862908b2133c0ba8f091fe626442ef93c7217a0c5c4c282931afa0f0c6c34293ae5a5fbc2668201099e264494a84591e0e62f4b41904b099a11641798e6c83a7083c0f980b30526074c0288d4883a70f2c25184cd2fde0dfc4c8929503a65e8444199830fba09949d182ce83a7367c0e98eac852702cc0f9820f1a920804266817502e20edcbf541758b4e05d448c83c902620d9a0b8c629098a38cca8981710fba099414982cf2e1a22ec770932c82eb038467041718c52513c9ea84c51c6605c40ba951304ca0de417482d32fe90aae9e395dd0bc50a36c6585b9064509be22283cb03c2658498a82650435078625184c911020782133c6b110c9094611a85a7026a094431486f30f625332107c20f03e603ca00fc12b0262007c1b3851d0bbd083e266803b02ee083a12ac2550fba1fb44c1837510fa099a12ad9612dca0ce4440881b07e5083e10784cd007607ccbf7826f04aa014625185a70c520f2448c812b02620d9c00f949d0bbe544c02787dd00a20f7c1ba88d111b222dcc9f4255896208c42678991252a095412786e3098632b464c8345194909be10784b12d4226444b792952f7e1fd444e826f04924f240d99401193109be266803b04ab044c1e441e190fa09bc160932b1d020aac0d2407d8c5202ac225817103c2095403e420f899a00ec0f9820f02ee12c4bf780dbad42264425885a70c52036c089944f050611fc6d783770fda0a1628d85dc81b74a54b7a8e4b1d120bfc06d4283b306513cbd788190afe0ddc083976d1b5d083e266803b02ee083a137c57f1d0209c20bbc13702ed083e266820f0075095623f847b098a169c31485fd289e5ebc12a844b266210fc13288c905be19e4ae342558b4e11fc23d84c5086a10e451682650a220b7a107c4b103e65fbc267899112de4a542628d4d1a2e1becb7a82ff03b2044c314944f2f5e06cc3fa835f051e083c23d8255087d09963ee87ed04e1095646482710fda0b82107c57f330606fc2e4407d8c52169c262944f0bfa15fc5a6843b087201f41e9836704a907ce05984a903e663f470d41f3895263f436d81f32e86124c10780b31b3e133c4c892952d063ab41328e47103e51f438f88871d461af4557426581661b6c6cf820f03e63a14ba18493099e264494a935303761b8cb418ead334a03ec73441f3895263f40f942558c52544c16541f38db6083c0598d9f09265dec756818daf7e20644098a1b020e16bc0f9818c841f12a426698fd007505de40f8a3c82670bfc537896b3195039e4c886e331fd03862588d25051a3532059c0e10166039a070c0e10166359c36d8d0681c302cc07080f3acf63382070c0b30f9a124c07084a90db65d0c2688993132e259c47e98711b32581c97280d3166e0ca46b982fd09920992070c0b301c2039e6d386db1aa1038605980e12ec2359a070c0b30f9a124c26284cd0b6600ec26b8993132a259c49b88fb01c2128c1e580e319c204d412896e32c8a06cc17e8d4d064a1ad413489e730220832070c0e12cf635f2070c4cd0b6600ec26b899511f6264c3e680e128fa06e4c68888701ce353467a86b52b4d039e4ba896701e6055c6ad40e18f9a135c4cb88fd30e2131407097bf0fea20b441586050f1a1e5c073964519c1039e0738d731b32356c488852d015e034c2cf859b0cca08f2070c7cd099a16cc01d84d7132e23f4c38899511f624dc4c9897512ce26444b78493040204cc5618d1706de35346a18ce1095e0bfc18380e10d6a18bc09a8251064a5ebc0d9826f04d6083c106818907ba22b445882550ece22243fa87210d224f2448599cc82671f340a4967b02ae2bf46b98da30d6a024a059c133016639c426685b300760a0c71140b3899a16cc01d8177026612c4059947d103e221c1428e071bfe0c4470f871f1c2a03ec35e87952fde289a188d77b05f7118c33b42858166207c26685b3007605dc09984b1048a124c3e696a12ef6265c47e828507021c7c0b54285a8fa207c09b85b330e20a1407d8ea70e665c9431787f330b20ce2142ce6d0e3e398a059c4cd0b6600ec0bb8133050a381c6ff80b30df6387c07d8d06850b05dc25884cd0b6600ec3e696a1132e23f41428d3106de61c411d80d31a86044c317836502e90a1625884cd0b6600ecb50899711fa124cbbd87cd30e20a1407d8e4b300a2442142c4a9099a16cc01d817709265dec0998e6d1caa398c11d862f0226111c1904177826613342d9803b02ee388c738828389265dec75980fb1aa105de09984b1099a16cc01d817731a2135c4c892952d0639b40718d4c82ef04cc26685b3007605dc266836f2fde10242588d070036345c69296a12ef6353417f8991132e5efc44e896f11fa1fd415d803330e20d7c41583111146350ca0c852d225505de099817701c637fa0bbc4a9026612c426685b300765a844c88997252a23f4b4180e30f9a389c736891130e25efc0698e630fea090c296862f10560f643c680af2902167a099c177026613342d9803b0962))))) (q (q (q (ReplayFast.packedGroup 6 0x5f340cd82e2816305b450684a3046a220cbd084cb26924a74c22976b308e107420281af016105b60b6818b256613346d480472df2066e4c49984831705b426697c10776169c95984a3046a1f5444181a72f425b84cc18daf099625943ee83770046066415b93992f6a5c1c511865508060b7c203804323663e8c677416daaca05b20bac4930dea48d20b8d6332f425c142ec83b082db12bc2668165000600ac02386f70d5a314c62386f5072505962d384a3046a5e8499099831b5e1f7426582cf17290586cbe8157a096011a08bc6fd116a1b548a140f3a6ba000a074c3c309660592071d3d90555024604e809081c311eca6540bd801e002c0ff409d813a271417c409d8aaa15842b18fbc813744fc7c2820920dd0246cbb8fcc80ff013c28f403b9faa49ac15f91c8806b359c0ba8d7c8043008407e967b01224d6c46f8091013600d401d820100420e4418484a7099212e40fc93ad013a3ba422e97092e5227c201ac03b0402026c03f845d013a02441eb8021062a43a444197a1221a1f7c3f7833b067e0dd485e8ff3006600d40b0409d83f2274a03fc09126b600841d1809104f2129c44197a100fe10142408487079e0f3496189ed02da0a9c04e8a2305e901fe01083a301225e8478088830076038c04d8279035e066c05e83e701c203a419a816d0316027446688cb274627b415382f50ef601fc19e8013307e345a03fc20103f204c403f40e18122066c0d7802107464b0c9c2809d022d02f6bd08883074602f4a7e816d079e02744f682a72b55026e07080910042026c18688832f421fbc34b409b8042129c0eb80d7296a026a070c0210746131404883cb01360cc40c5409b827e131401086f106163c546f5862f01ae026c297833881af1f7c3f782db1dc20b3a048c021090a0244ad88020812303cc07080d702ae00ec73882010042116471390e9074602420b5c3c31341035e0ab80e101c6035c670803b2e5a345c2488d5126ea265c47e8991046a080401084a715fe05c4326970309e65c1c40c8107103a231c3e2816b1a9105c64bc803b1a62031c6a640d78076038c070820108b2091406b864d1e0e008411884912e5a129c6a88d17330244444c8899709e65c0c87488fd00660e8c15790d502e2231c083853710321a84205878a82e343a48888f090f8a22dc19d910d217a0f6c4c283552ebd05be3f7887f17ed03e6452820c81c30384079c0e31a75038607080e301e50386010820b0076038407c802082bb120c243844b0869045e098816e8077045c0ab8021090a00ea0abd5730041045e01080fd81fa1fc471940e3ab06008203ac80d03c5008603a97c3004101d6010865300ea4a2c69d80750042038c31f80fb8fce236c27b99870bb611e440388d30ef2215a071c201034502ce094964c80eb008432980e31a0e038c69280b3022e008446d811100ea236c27b956b01f61f841ba41278fce236c27b956b02221dfc2ed411781c634ec01097c90166038cc5e8459071903ee46d83f481c7008425488db330e049a06bd3ad019f07e408540b3ab6a008204fc8db022d008601080b333da3a82049c5a733c501f63229398804359ec01080b3013d008603e8021012602ccce88d9080fb0084049807d2b9a02cc100803b04de095473c8e9d2346223c4a088fb2dc2099c749407d8042024cce88201016600ec71d862900fa37541db87d51cf25674957407d840200ec31484a308a2220c20382832d7204ac09897708043024c05980211b2235f424e807d1ae60e6c97080e31ab501f66be807d1ab61e5c13580cf0892361c1e1829109660b0c4af896f12f2197420987f5110e473a03ec453075a43a2010c09300fa008406b40e38f2e5e9caa690f281af08040bb803a819f09ac3cb981c80fb024ccf68201016600ec72f80cf00fa39e2067d9e509863a7203ec0b31c76080401d86291cbe1314ad08e9d00fa033c6ea80d708fe51cc07185a72e1e571c32b837c81af660cae9983325c5033e26286290156112c067847f28e6194406b80e384ca22ec46a40d78c52571c71993c72c360d9a067c4c5096e0bfc141998302265bd44a1897127920d743fa828f0a6a236417882cf04ca4f1c385407dab420edc03e815d02e1024e0598093019e618c70840cf8126618c0598d91019e024c0598cb71cf234ec06b80fb1d39035e25a84a32346223cbb4893f0cee0624b82935b2f42259c1e080d30b7d033e04984a30796035c22088df019e54ba06dc21b088609940f0996081af02cc69d80e3012767b405980932c1634ea049c0b30126027ecf68e10812702cc06d80b302ae015c04983f91d32074c04f8e790f9a679474e881f28fa1c7c4438e93160661c447e897e813f02cc1fc8e790786015c0dd84b51d321f3424a82311c760bfc04f8dd508b2679474e81f3127e283c9a9824930e21b8c0898e932a6218bc05780d714e107ce17f83c3096a12541188f0911e5024e059809303a70fe472f415787f23642049c0b30126055c69d839b093a237c274980b230633d20abc0b307f2055cc688e9c82af0fe474c86b5037a055c49a988682af1f341fc896712ea055c0dc8dd48127024c06dd9ed1a75024e0a483f916f23a6471d8093031a3a72049c4b70f9a1254b4186b5127e250c4a0896712ea23f449b8157012502ce06d80b31d62582c6a840db81b6) (q (ReplayFast.packedGroup 6 0x75e1eb825500210706335998f0bba193c117419d8dea314a0b8c4a302e212320cdc02b00063152021c043324d05ee40582ac82e3128c0bd4169890e0f3c1608382828f193411a86f30b52078a096c3910612127cb3c40af87ae4bf4008405da346073494a89dd2ade65f436c86ff0259007e2d3801e8023618cbe18010806f318c8d18ca8802300dcab28c59014a014400880372aca0174be6816d18a5017637b8c6319725f34bd08cb30f8a1f7cb61860d13ba278c94a88fd2346563c65481ed18e500de008801daf9a00aa008c0a52aca128c028867500aa004401b83cb098a051c00e80378cea07e40b483bb076e00dc25b86f706d6093494a8991188e29bc62740378572052425b86f70cea1bf401580370d5e06f4b4185b30db2425c4a086d5139e14fc28780af0d0a42447b7805d1e6105a633a81f902d20dac8464169837a4232008c0a52aca128c028867500aa00441e584c5003a051e1dd83b708865e8444184071e960ffc1649939086e051c2bf8265161a05ecc89401d898a0f2c25186751e025e84c8987bd2e1a0c4c8198015003a07dc0b4857f04ca48ec214817a82d342341e580330872211c3408443266243b2008c0a50dfa014433a81f902e20524621802b0d5e05a42d99097211a1b541db88830a7e143c31c80af0572427c84890951ede1d2c008967121120b2484541718cea07e41dd908d188605a60e08cd682cb5d2c641405187f20142098c6290b4e092c1e4904b1232140c098836726dd0146be18050825700ac66140bf8d6e34d2039c60f12010146ab280511a9e01540399565017e014469c86f9025605c40cd99291a8d04ae2518d39096e1be43e084db2f9a04d468281132eee29ba091c02b1969032e326852d0c5e02b42cc851709d616bc09585fc817f0294ab28cdf00a301cc6d48051000501ce0398da9008d01ce0238a0d077661b403940558162342c945805481630154ce88055016202fc35692b31a2902fe05280550162048c02a92b3019602fc0d885011a2a073495987d51a1902febe692b31a2a1f5405f8991252a468c68640cb8196015209fc1cd0259048e9598cd2816336a402ac3f900aa323c68581230952661c02a8c8f1c4a342c25486bb024638a451d98fd18090156c3180a5016205a402a819d000600ac64b8c5d192a059425886f50656073409f8c90833b5f040b4405582d25f0402a416982d2000c02a802b192e326c64a816d8dee64a20b4c0fd33de343c6248cd319f2124cbbd80511a2902feba58cf8816302c401581e08163029405880bf0fd628340b496df022d05a646d80b0817f5f0402a802b18ba2ed463f8595192902c605895652f9a05b2058c0b102ca0eecab284a311065e8405f90f882cb19d40eb40bf8dfa0eec33a90f118921b54015853f0b66143ccc187dd21d61d2c282899f134a4dcc50b88790e3a2184444802300661e143c390ed298a434a058c047077661b400140a5814a02c405f81651a1602c405280bf02ca57cc7124165b3a2032e9598d0e817f0fe405280b11c4a059402acc9300aa38da052d67b02d202fc05280b1033a0b8cb7c8d1d07424aac9cc8113019505a605f80a501621b6c03e8d1c821f1ab487840cb9a4e346c67486ad019504062d38224817f02fc05280b107f2347205fc0b1014a02fc1b68c9e817f02940b48122814b132cabb80bf33a2029405880bf2df2069c08082b7093e08fcb20804709961ab4c1483bd1a5233b408797b5305d040624f84450201043e69481ff19d9029605f84cb021e113c95592932be24e6415b88e30772119c18e827b014a4fbc17b98e30459043e05f80b12df21f54b2092b307760adc02384cb1a7a34a43569399052e044cc708ced01971e5c08740bfacf6094405f80ca821f223c10795b6817f4e6409d9411050202fc0d7810e85034e6409d84cb2822283424b82351762290c00995ed11be2b7415d83f7080909e611a86548197032c128426f84fa64ca128c0b12aca05940158c4e84371ab4c9e420f92f225bc5c58b230a11082eb788d3483ff0a448dd41f38c46103456f40b1acf602c20f1c51d0a3611c20f0d5651891075e35d86ad192d066e35686b72dc235020bac3372add05c635d86ad18a904061408a1c81e30404c3f40b1816203c436d8d0a81e302c4078817125662f220b8c0f101622ed40b2802a81e302c407882e30d5a05c495996f9147634620b8c0f105c61ab4b7c8171251e00ac51d8c9a82e305940b6c02b189103c607892b3099a5be468c86191b5203cecc2804681e35be407980f102da326c3fe8171192905b6b7c80f102e200aa079cc7f0f3a37da078cc490f3a3462058c0f101621b6c5e540f1816203c407982e3251e067409181d3194103ce05880f1095208fc05884af099a03cc02386f702da048c6408175194105b6058816901e305b40cd82e30d5a03c469081d38c1e6612078c2350c3a1cdc4e38d270996034c078861905ae244cb1b419b82da133467d8a6f1332263cb2080470d5a2954b7c8d2682db312c01586bb0a76169c51d86151a3e349c3f3916a816302c40b6819b141a4acc0e984cd141a011c37b88050f81074e266818a83374acc26684af0336068c37b9641008d066e266819a834720149a68493178d066e6d4818b8d5a011a0b6d565016205940158bac816305b405892b32fa2) (ReplayFast.packedGroup 6 0x43c053818f00fa064637a8d4a831f12c4118802d031e1b7437a81b10a46348468182ff14de0d1409d8991132626546968709252a25bc4c288fb25120f040d981e9110e07ba087c05f005a029c0d386f51a4204ec384860505121b4440f825b0b6e61640c8407d80fa043a0d3c18f014d066e37a8cdc81b71b14065405f829208040168177034e08c437c84b1033606bc36e8d191596342469382ff068a124cb508ba71322264c94a898512ce4a2412783c500be047c146826d04d6036c15180ab08963de20d7c177034e066c25886f90e0a27a42b98192833712c437c8231031e06bc248813b09aa1c244c886050c264a5494481b30392066c68041c9892213544c889cb0c2618142d381312f5e513c9ea8819032a148436c86dd1a2228b46a08345026a1a0c695888701c106be01688851332263c38486290b4e5ebca2793d50c2620640ca8d1e831f1be438289e9133601f40c741a780a6338c02999590e1218143098cdb033702b428786d10b4e5ebca2793d5052a172a0cac6d10b95064e0168d26831f00b444241698f5e44f209fca6f00a904ee25885b4821f00b46938d21021233ea053c05319c63374cac896c80fb12449eb405380fa5be49cc967b074a04fc0b4967b00a62d1436892fd0776043a029d28b2cf600b40b492fd0776066c9cc810d046a1bf41d2813f031e17ac3a281410276065432385ef0a2e029c4908053045a0b940c9419b82d259ec37e92fd0776132c36897b50c8e47420c9c5170ce65554029418f8d5a47f20b4c235209608d46d79473033200b40b493990da2063c0a081710c0a5c1cb4a949482d350440c99707069e08d4a3986513162132c0ee81db315e05a409d88b9032a25920c9c2351b5e06640b89398831f59ec11a94730c9236bc0cc813f0d564e640b897072822221c37b81b30ad21a1a0b8c5a70be20ddc3f685dc82d31cccc6f9864829f223c13340e989660f0c37b86ad111e03a420a86e913a104fe03e80468267112cb09412f8c52007c094c2370ca251ca068c7cd0c1a072438040b193d2266c097402d80264acc05886f52f421f1406883d7005a0144052801319ba5b84be08cdb19c6184c3ca956f1dc620c2058c01325660f5c01680510d5a04a41eb80d1005a014437b80a501621c144f4899b30c604be5378cd882530f5c068802d014a3342068c3d7005a014409486ad01a104a61eb80132566618cbd087c50faa220c251802d016212dc11881a700a219d436e816502520bfc5378493026626444c28269301904a602e8cfc81a30f5c00992b330c61f5401680b1096e014437b8705065627a40e6899b01a229bc69440d180264acc3ea8cfc8167468c94b8a6e805b034400992fd025200b49598cd10926004c95987d51b52335c66f84ad0d5a223c51397c30166338c3cb8cce8253034497e802d002657349598cd881a35f0c00987d502d212c409f814f002600b495986f9034e128c44197a101a21aac36881292d4226644c787050e121bd40bb8288825333f40948d0481a31324339866f22ce1d6c377864f2e56101416088d90e6621bc3f9841b01a2284c097977082d3004c3ea813f002600b495995cd02cb34a402e8d38829f004c01680b3872e11440d388832f425ae42039775084e12041e783cd04fa0b04b0780b30add04fe6d48012805b220c00981a7005a114420396b92eea109c24083cf079a09f4160813d2fe500b6009802d094604fc0d3935b2f42220caa184032e56101411090ab09020f343399817008a04f209fc3cb088a02f43b040f795be34fa057c58d3236358a016c0131b52004c057844f008e1ab400992b3089e011c222935b2f4242ac016813f01ee34a209fc6f702522f345598f77029e6612094d1a31282273cb48402da6b65e848558f01034e113c023844504020f5c87890691eee6364368802d211a05f402c818f1246249c49489a5039e223c01987332e4a5374be187f321e666d42e790ea81ef12d40e6813f0db20caa06bc1cd03b102f61e587e50152064a057d2fd002602bc6d481a72f42220c1118403017a5792057c7d5002502a611c84bc8087215442688c08027004c1eb80112b620f5c00880130612010c95b86f1103e51f406b87c311360ce2021c01d00260b8c05780432aca0674cbe89dd252a310c8d18c4c80875f34009401d803a004e00983d72f920042009d56530c6010c07b802b07ae00440ce819b0dee004c22196f7005604a4642401391060f2c26084a32a5e059428696a7053a02a4137823909160d84009838a82cb0f2c2608170825300ac6598c7319725b0c30687cd039103de057804330c655940cd86ad005606740cd86f701ee1c144ee89e9252a266c01b91a302c903de6338c6301d705b463640db81ee33b2068c30f025216ac07580d08087010c1eb8177002102561b385e48087010c1eb92fb0021010e1eb8011008609543568792808702bc1eb80110dfa075cc3197a11106010c1df80db03f232f42d3881f02d2188c2ea86d51e26284c335886d012905a640f85a701b6220c25182830bf604f443681af09123d2a021c4a333060f5c00883f130c65e8478087dd0946660c44181d707ae004426480af03f232f40f085a7103e51f4a39886d065a63ac2fd82a1027a17542ec8169035e09ec021805283c30f5c00884c908ba54bc2438b3902d1))) (q (ReplayFast.packedGroup 6 0x14c1b18053090a014c98580492cf6336437c8d3d00a6129cad88d0f096e03f469b86f50c1a5b0c19789dd13c62784089929511fa23ec12681b300c634e405f838f1a6a1e54c3887c530d622c2031c0530cea0c140b2404980c659ec671804900a601e437a80fd1a9501e625886f90922089c9a68d4f0d6e036c6a240638092018c03c86f50dba12c437c82310922014c042810f036213544c88997060a076455988fd1a5a06cc1e180d7130a136c1ab872d01ed021602986f50dba12c437c823109220e44184894f097e34b4cc081d90786035c4c981b309b60214a0087ef0c5501e625886f90922014cad880fd00f21c943068289044e036c6a34079835e344a031c06300a659ec07e819a80c70124096849100c61834b3d8cd3095e01e4113899919be263c0ac870880c704b4029806301fa3372031c04909225904955810f1a8e065c1134049809212c407a8d2700a603f46a586f500c60144356805d06562e9c0d98445098a04e207ac0490df264a402980fd1a42018c028805d0faa34b2024c0530092338c66a812d00a21bdc02980fd32523372031c0530722132407a822b00c61cfc3f782772ef102fe06d80be82b31adc06d8cda825b56c402940bd888a02f2091c003024504ae001812a813b1aac04e40f581ea04b209fc02b033904ee02a8e26803b080400e401187ae0042028c3d700a100ae100802a826f21fc278412f890e21ba00cc01911a104662c18bf0821f03f4029404980920292000c90b000103a635b86130dee28940a7405387f2014a071d02124190386307870913c623f44ef89bf12ce037c3e6882f0b8a58dc3e5818330e20a2a06ec6f70df2363a066c49101971bd435693d6816309acbcb40af8d5a2952053c11300eb18141414073a8e6188c40f85b680a74a2c029405f9cba0174728401f8c52007a029c07500be014c66c8073014e2f3c05597c91a6e24ec68740ab8c4e5e0a053c07500e62f3c0298cd90df233fc02f81131a7a18640538d3701be58d4b6140a780ea014c66c86f900e62f3c69e8619014e343c1dd979321de4a5431189dd017e1c22053c5a728fa207c4438e81014e188c0668f110bf6059416f82650509029e69a80bf0f2a1c244f088fb115d01ce029807519b201cc46d95b308f213140da816480e701d40398d371a7a18340298cd90dea017c08981371a1e12dc197408b84620734074407d8df24a6203ac05f0226014c03a807d01161be4258824f252a2644ba58bc71a061bd43c1408b821a029c5e2407d80be044c04586f90962093c94a8991026e01f2045c07500be014c668819b011604dc66980b132fa236c0ea8cde8117014c03a805f19c604dc087407580be044c016808b0df212c41279295132201d2045c05300e6017c04597c92762627a045c05300e62f14671861932b202aa03ed981005a04fc67d4075b3022212039c12f00bf01d402986fd00be08040168bcf1a3a33fc66c86f900fa043469b86f50c1e01cc06f8ff90e0e343c7f2900713be278c08c8967137e24740578855109220fc316838501160b34b4c40af979e34dc06f8ff91a7a191c3e681830a7e056454b834280fb087c2d3805300ea336437c802d00be2f3c69e861900fa130c02381652ade112c4ee92952f26343c40f947d053a62bca6f407d99fe34741df8ced01c65e9a03ac05300be00b403a810d00fa029c06580af0df2124c745949b2f92344a065c9890196124cba5949b333e26444cc8d4b252a263c9448a5503661ab43208adf008d032e01680af99f6293468140a799ba3344057860f200e3fc47fc87fd10aa338a03ec07500a6017c016880505ce2f145e986f9096203745ec880d269a1ab435b97c9008e084c5e8407580be00b403a807d0962087c0538d0919f6186424884d51332263c055d56f0155029e37c84932e963a2c4cc898f014e087c3848a550c0a346440f944e8157130c02340a78986062a03ec07500a6087c6719959014e295203ac5a700a6017c016880505ce2f1437c84b1043e2f640d1999f0d56181430997af27aa513c2d88bd080bf01d402f8d3d00be01f406580e10df200b468e8cff1a1e34dc24a82ff0f9a1834b6189df13c6259c47e83250d2220c413587f50f1a33b405598711a6a1b44317859f30b216dc2ff853112a10386070805f0c52169c09897af0bfa513c40c813b0435038603e805f1a7a18a4bd7944f27aa206409d813101c104ee2d3862903290386314944f10321fd49ea8d3532d228b43098b470f8a04d4170816511920382065c05f02761aac05f86ad019634e209dc02d00be347467f8d3d00fa1be40bb8d370dea5b0c4ee897901a233b41cb81b9071251f4694828f110e12d41e18412812711fc6d783770a361fb4049407d80be014c66c405f80be01f409d86ab1a12124c0c78d4b0dea073cccf418f8262072209dc07d00be1be401681a719f604ecb618d030262063a0d3c6f90d565d2c4cc898f2d86069c35681310d561adc31485a72f5e35049ea85b10bfd073e3038d45019607263568d4e835f16d4b6141a78d5a351c065990e831f1ab4682407d80be014c03e8ce3014e043e016805319aa12440cd8cd119ba334c30687250dc61b9437b834519be568466b40a780a61ab42618cde80fb014c671805f02ee014c3558cdd32b25b0c37b8cdf0d6e032c66d405f80be) (q (ReplayFast.packedGroup 6 0x1ab4447814f0fae22b443980010636231a000c3c309661fdc209825f06b621dc404800102a901f607f80798db6018e031802b00fa007e314812900f2007c049944e80fb018c10083d707f201f4045c8db2b6a41e203ec063011601f405386bb178a28ec67140a789221aec01583f90df234cc48684b1008e266448a80d5131e1814402956901f628ec0f98d4480fb0fe403e408b80c60fe40458cd900560fe40538d3d019755cc29940a787f22f3c35d802b0c32662c4ee89e313c24a544dd893711f6579cca28d291a1e0fc4c6887ed008e04040758d3481170fe4031807d805601d635d9607251e3b1411985130b4e0eec32d90f080c7018c0248023014e01d4045807d026231a203ec49100fa044c01180490792315203ac0630092022c62180630092029c04580750d5a1bdc2488023121a12c403e81d91322089c08981b306d625bc4e58c470db205dc314813527aa312423d852105fe1a0c44381e88117022c03140a787f2018c024808b189d01e6094801f026901d607e802280c7018c11984a900f2032c762928f00a60374053809700ea31b451d81f30a7101d624886f9121a01f40ec8999022606cc4c7998300ea193499087090b521aac35240a780a612443568a3b18da01f4053998481bb018c0658079251e014c97280ef2c0e12442548baf0df2243403e81d91332044c0d9898f02f201d4ab78709012e1aacc258bba819701e41fc8003008e037402980cb01c2074c63340e18d5a28ec24884b1040a089c37a8cc72f923252065c491175e032c5de40dd87f2000c023807900c655cc06e80e1019b0334cc240e18d5a28ecab9805d060a113206ec3f90006011c35686f700f2124406e8be50dea4d34256830517bd03761fc8003008e1244258805d044e1bd41828c2080f30fe40848003008e1ab4091807900a632146318cb300ba038465495b5197101e6031810902460fe400180470d5a55cc44f80791b1a03740958d6a81bb12a41fc8c632d8e034c37a95731b2655bc4f088fb13c623f448e89df137e27744bc86ad184e1f2c3e4811b060a360444787d701d222b4a9988730ba2171203cc3f90006011cab9889f2ade277402e929501ba5e4c03c812f8d5a04aa03cc3f900f104ae2548233121e51f440f80d90226268c972412387f204aa084c06307f2035c06dd28f0952660c762823307f2014c6318cb925ca186406992c5192604241fc805d07e232a206bcbb9251e014a031c3f90246035c00180470d5a018c097957301b504be3568a3b0922338c0658d4a81b728ec09c406387f2035c0018047024612444028227096212b45d7806317bd035e091849107f20f5c09780d7141a014c62182051892634408740d787f2048c0978491008e1bdc3568a3b01b6132409c84a72ae60c243f892cb3306338cb72887b058201f406b8107022651645d3413980a631646218c3b2b6a313206dc6ad1476124406d957319c6081468c40db80a63164cac80db01f504be09682e300a62eb2096c8052ded04ae0018117008d000e0018a0d00a5048e1fc8123141a047a091c3f9023e0c14090c16519b1047e0298c4e822f0fe45dc8be100a601741828c1c821f412c22c8f068213412c04b40f7805a014c6408ca118be33dc5db40f59a962f6468c893b19c503ae044984d0f2a15ac13340db8c0a18dc45a870881b304bc20d40d183760dca036c06d03ed033630c860f1b4102ce0bb80228117582c011c3f9009200ac0598cb301d61be40118cb9048a048cb6189dd252a00dc0458c93097e321437a86ad01a206e4639408b8056012405980eb048a048c65986f9004632e4b6189dd252a00dc4f188fd13be259c0098c9f0c1a1bd453b8231096e0c1c197824d023e04840e28305190a125417f87cd31ce0c9408188b3078e4c0a011c049016600ac01197c91925008e02480b3005603ac0098c9f0246008cada8c85011632a2059c0b301d612c402480130df2000c01580cd1942328c37a80d9194e1834b618109065e27746408113252a0aa48d18c9c81b35f2405940cd816603ac25880490df2000c01584912f9203346618cc701ae32ac25f8c892e9626444cc9295131e093c089997d027e661430286132f5e207ca3e8cbb04e206fc2ff85b704b614542d78526819b012405997c9000600ac07a8ccb0c1a1bd40758491333d02ce024801301d61be4001802b0166325c651812b09221bd406680db1995033606c8c548167012400980eb005603dc05980cd1942329c64086f50211033625886f9046200ac24880d7019a32546558cc719125d2c17f8991132626544cc929512de23ec4c7928932fa05d435681b30dba07bc9818887078207a2059c0f70092004c075802b2b6a043c02a8c8101663272087c04901d656d437c802b092203d406b8caa81ef03ac02480130df200ac01180f71942329cb6189dd252a468c1828c9c81ef03ac37c802b0092124406b80f5060a32aa07ac491019603aa011c0490006236c1d58023022d03ae1fc8049000600acb3d8c6718d2318c07580492cf600ac63386f518c6000c63480f50026317c248809f18c212b411340f5acf601240158c4281b7183439240bf8022029462f4085860a017a011c643004501e61828e2a80c70c140294023894e1fa427b88db1182216c42f8753100e1e940d2802306d2219c24188d48093) (ReplayFast.packedGroup 6 0x4ae0008e688253000460c412780023292091c0011cbd04860008cac823f0004666411b8002315a08bc001197d04260008e0681ff00046b340fd8002386a07dc0011c2103de0008c7a81eb00046df40f3800236ca078c0011ab503ae0008d0681d3000469d40e18002350a06ec0011a91036e0008d2481b300045eb40d7800233d206ac0011bc503360008bf4818b00046ee40bf80022f0205ec0011c8d02ce0008d16815f000472540ab8002393a054c0011c75029e0008eb0814b00046a840a180023a3204ec0011d45024e0008c3481230004731408b8002390203ec0012516329c73887351cc2237425486210afa38a472b807d010b06ec258811d0af101f6aba8c1a80f3036486c40759f16080c83940738c3e5042031cf79217a00bc15c8f0721aa0bc417b877500e643fc031903513de01d488189ab22fe15447f991050e5e195c88585e90de5018e00090bd1ef23c1c03c910310a6161403185eb0baa4f14379865703fa08b402b40798002044c3ba802f1e123c142a6939f13563bb4a0c89ad135e05240a884b3263627247f9804b018a5024884874926da09d418a82ff063e0f0c9d789870b66209430d407593de052c881917f1fe501ce2a3874f005e142c3ba99bc80c742f4884874904ba45fc7f982731292018c88687550f4e549c3bc910b00661ed443193ec80c745fc7f98f7900c61544331910480c7463413940218002008202fd093155a00ca02ed41100ab223cb734053800255e4010405197ee174c13040498122027402482f90ab24902024c565329100de0008e113192397a01ac001006900b624884688057130414e813302ba15c2012c80f09920e6414e844b09fa64941c1889b061e028462240238002009200fc001042a381a00ec00114b5004eae3851d04f1004611a861d0156095c07840039436025a000c0032f860002001c3f90006022c000400380a655cc000c011000200b4bae8001005a004c0018011099208ac00e83f900920b8c5068309174e008c01584c9045651f440f813d003d00ae01682e3308600ac0c8997c804727a44cd89dd252a468c26b8d9280070004016801300060044264822b003a01241718a0d28fa207c00f813d30866564011402b8fe224f2011d97d015e2012001c001002200b4bae80010006004401684c90456004c00e83f9002601240168a0d0241007e184849f07164c3c3c397370de21f4a00ec49f088a02a405e83cb143a1f9413f4003800200b40088233099208ac00981c30092283424f9843027a007a000c0110166007400080030046064c02980010056186429d8c4a805700045e5402380060004693801d00060b8c53c812d05c5000e0088513002200041fc802b0006011c0118e6b1836329c30780530d5a04ac6934023803a000401b802300020fe4001804714f22f2a01bc02b00a632045db87fd1941008e00883f90006011c00086db00462f7430c812e80470044001801d038612a411983f9008e1bdc2ce801fa8fa207c06c401d80020fe400e8d77002262c400083f9003a35dc008802b193e5d74029401d87f200047308011016600041fc8c130c32007400f998b13c6247468e823325ca034c0aa8841022601cc72c401f80020fe464f8053141a021200ec3f900021be401580031cb6327c72e96c300a6278447d805f0d5a51f440f88872f8e569c6e14011803e008c00080a50022007401b8bdd0f3a35fa01bc6f90046000402a990b07f200440158001003a01d45e540118002004405f8053006e5f340008011017e014c1718023014a03340008011017e014c1718023014a2f940b68bea806f000400880bf00a60b8c01180a517ba29e46bf4011800201540118051006e0042028c6f9005a014c64095e3176d00de00080552f9a00dc9478d26806f0b8c03c928f17950046011800100aa029407b82e3006e1bd40088e6b198e03d43ea805d08990046052805501ee129c17184af00a200440318079b28a186494a89dd2add018e37a87d500ba3082028c6f50df2328460b8d21023a186452880d32d8d00de00080a500aa03dc17196f7004700dc00fc01f004500de0008055014a0fe401b801d1cc235dc3c88c12806f00dc00083f900a20b8c0298c9e806f00dc00080a507f219d40318d1d189e33643ea816480c70fe406b8001014a036a01bc00100aa02941fc803719b22f3c49d8d36806f0004052805501ee129400080a500aa03dc17183f9060a045c44f956f13ba278c4f0929511fa23ec4d980372f1e35dc6c09829111e08a46a9400180c659ec031823507f20004015807902ae1aeca0881b3273200ac11a86f709ae067c4c886d91b5e06640b889cb2f761a1a03cc06300f200049cc81130056049c1fc86bb179e00ac69e86192c6e202406980890415000603c8063046a0fe40008093024e01f426b8999131e029c0ab80530d5a295462c40a7900a0582049c00100f20fe400180470126014c09f96f68127000403c9573012626241fc800301e5024e1fc8003008e0004248807900c6201411383052eba0aca000c07900c60fe4000811f00fb4b2c43d84a73306132c11a812928e6271c13c83770f7e0a7c03d98ea8003018cb7c83f900f2018c03e8d3d07f2000c023889f023e0004bae8d0e80030fe408f84a700020c146944001aade278c47e98e713c223ec48e89dd12f2)))) (q (q (ReplayFast.packedGroup 6 0x16e945805701420524065404380ae010c05081492516032a021c05711b656cc23c80a10292203415c8011251655cc08680b1014a400405582eb05ba0ba41688ffd1fda3d847f7876500b6047c2b285670abe3fe47fd8ff50cc6010a08fc02f27f24792052c149014902c60a4810d014a3fca050c021002202fc945802780420362008c057004e008400896f902710046050802700ae004455e820100ae008c08f80b110e6116481c90e8823f1cac02b40118142009c02b80232ae6036c0c5805701d20084020815900220804011810d015607847f98ecf1d9611541cc811e825f04fc0168150823f0d1405940eb80c24a940eb40b181fe04fc0a881b10926581c011818902d6053a055c10d1fe202960a281e301f90286c2e8056804f015cc2e80210142029402b81bb04025f2401380ab0325009e27b82450046042c0fc93e12b66270423c80268157067cbe180870251029605082010346008c83c40a191b6015e07588df02c202ac02b812f014a028425681dd023e66044c88979016204f4bc88b0282c304bc0b080b10279058602b80a501420774043811e816304bc0888057014a02840ee811f030e058202bc1e500ad01764c8897900b902960ee802103d204f40f6812f03ca015c058811f1a66011c78380a52ca607c699081ef8b5e07ac1da40eb804203aa0f2c02303c902c6058812f03db07540f2c021019902c62668021019a02c40ee811f0046015c0f2813d1a66011c1da8a1b01490796058941083bb4a2c05240b1804213340d980b1023e079422281dd008e015c09e84910b1502c60d98021019a008c02b849103da07c4bdf813d0962599c4c892950492207c05841ed819a13340118057008e34cc09e81e98db60292075c005019902c608e80aa80df049cbd381a480374a2c06d801b12ce264c4b48977251603ac06b826b092a570c4b4896102924a2c2d98315021a037c0a4928b01ae09ac18a80b101c21b44037900b201a404c1df81e92156405a00dc149251603ac06b826b092a16cc18a810d01be2a5c19187c5003611b4cc08993132e25d448e95d70f3e0384368806f2016404c0f4c873115222fc428901483c703640f0c0df01b906ae18a81ab1a7d076e3198020835f041c0d741d78ede52420d7cab9009e4a6a0d5c14517a1018e03191008223044411a93210b5e06bc0eb81ab0e31075eb038110835f0444254845a822308d4088904b01b9051606f804082235be40f096452732078cb2081db028a062c0eb84591e12044415b80a5016618440d785f12205078e0ea81da83c3075c06d41db8042076636d80d883af0084265802318fa03620e4c7ed09f506be24887171e0a4354885899106aa635a0cad98310f60d4a088c6db01d103ae94580e881cf426c7c2820320dd029e31e83a3074e0eac1c881c880ef4fa40104073814e01cc0728e9a80e703ac00080a701ce03346a581111d5e065472484af00e6015c03b8da132da054c4a08463092625f4ab08e1d029a3a1a039c0a71a9612440ca8e4902223abc07380cd01d600040a98da1095e66044ca8937099a1ad4a089399036601ccc2683bb1d4a1b348784195814e0ad46a541119a96029c08882b51c91044607380cd014e352c0888da1023a1b0411980eb000208ec0f38e86822308cc32686f30d82132c38880f58bd64a72073c0f5029203ac00080a701ce1b0475740f5814e18cc38880a681d7029c0d7955a81cf033401080e701d62e9c07a8dab19c503d6447831081d7039c07584c50bad03ae67184c506e2123cbbd40e7acf603360668beb0db62f62066c195019a08645e140cd81ce033461784b101d65da412340eb832a1b04ad2819481cf0624b038bd8819b03940ca407789420904827939907665042020c0cd01d623740208d0919fe039c5e384d7132e23f403b8cd102221fd4c128d0122e603aa073c0772cf6334203bc0eb11ba01dc623955b01d5034636495b880ef01dc67f80cd81ca03aa03bc0cd00ee3412066c4b101d665b4bbd894108c6123c4be95610afa33f203bc0eb11ba01da043c1bb0e2e039ccd24077aab203aa020d3e301d500760eb8041073a01dc271801c80ef01dc27284df30de0e6c1ce84e5000a03340ca84bb0f2e452cc13875122a101de25d95ea8083008405995f301660db40cd819f11be00141d4819d00ee126c0eb80f5032e021c011813b295a09ac7f690bd1ee660f405d804122c64294038853f211242e406890c083af0ebc07283ad072a067c0eac8df0009074e2d385e1242e17720e7c01b01b9073646f95c88083010401f99ac839300841de4095845e02520c8c5e70de501f62ad899d13aa064202bc0571afe1b6c693405780fa349a000c00100ad070e00084208037000400d41b9800237aa0dac00127590016000800483630004ba141af80024bc20d3c00118d506960008c8c83470004611419f8002303a0cec0011be9066e0008d72832f000464c4195800231020c9c0011859064600086be831f0004718418b800234c20c1c0011ca905e60008e8482ef000473f4175800239e20b8c0011d4d05b60008d4c82cb0004756416180023aca0aec0011b3105660008ce082ab00046cf41518002361a0a7c0011af904fe0008d90827b00046d3413980022fa209ac001196d04ce0008e9882630004749412f80023a82096c0011bfd) (q (ReplayFast.packedGroup 6 0xa60af87ae800f009c0af80ad042e0884abc807d087a00cc0238169037e17bc003867f033e4242003c071016e00a421e8033145a425c81d90dd03563fec0e281cb0182097c0d0800680fb06e4893913d02724462013c21d015a057c11095f7004e06a43d781c3227a4464064807d2265070e10e80ad02be0884afb802703521ebc03e81bf837e05dc0cf9130837f445c08b911480fb080410e82210cea01f410b990280fb3b947858f1500fa3c4a013c045004d06e60dc8161033e444a0dcd125027a445a0d4c0ad044256620b4d13d0cfe42620afc15f0159041e08381031ab9040610b9410815b06a42248169015a4a2c10e8035060a56d408083bf01550406080970b0fba06fa0b4c1a92b4205a20d8c11d31a202ca0d5ca2d323e0af20b4c1a908920084023822102de56d40dc8168835306a402884568353008401a80111042075200cc55d0031068e2af8018833f156c00c41938c1600620c6c6bd0031061e30b80188307156400c41778aae00620b8c563003105be358801882d7154c00c41678aa200620b0c54f003105762a6801882a3152c00c414d8a9200620a1c547003104f62a280188273150c00c41318a820062094c5670031047e2b28018822f158400c41078f360062081c795003103e6184833281e7236c926406180c2075a070d8cd00a1037e1ac805081b3013c28f865f28e5035612e8102819722c4443887331dd01fe3aa807e8193155400c40a7876e029c1de40c58f2657d402340bf800a00d202fc05f1f8502260448018816320ec00040a58b9a4c82050c22d03fa000200bc00f002e02e2024c0490b42006204fc63d0041014601080508127006447a91208123008401a408d811a0062028c023006b00d4ab280d8806b036402884a507f2064c094928b017e12440ec81391a66599c26c8991132626540c4897912ea24dc04580350345022e0dd8b0301f22a8a028c3f90326022c04881390252036494580bf1a66011cc9a823309524b9432686f301925b0402885a9020d024697e808b87f2064c09480d9251602fc0cf823303b204e469980872ca6011c0f881a280cf027c008403582de5af411980970006193427a97030b5e07ac35488270351006600c80a0803f169c312881f28fa10642ff81432d2900660338019006a007c74a808b00321a2c41b408b80ce006400f8e9533ae00d2033c735006b007c02b801930ba04c200fcdab003204c441088df003d006603388dd2aea019c46e8019094e230c439814d006a022c35584cd1442223c1a3401980ce237400c809110421334b88408bab4a019a00cc09100ce0064052806701260284945808b186e33042eb88dd098a132c01a80851b350296aec8e428117019caec80198032028404586db1b35022e03380a10032022cb8088e11b2a02446b680672b2257246b087c509260bfc06f988b14dd006604584cd00ce024c050928b0002024425880190162011c470996d252a2644b5080a532da250c4b884b1023a02140a9803508ca602492640198116024400c807281631b4c033408b899a019c04980a12516000404880cd18165c044708be30116305424880872ef600d49aa8046813b1b3c00040938126582403340938c66019a048c74300cd022eab280a080cf028401080910386019c01a83c3095a4a2c08b849127f626444bc956102e204444bc80210386019c01a83c301424a2c08b849102ba2c0c0dd8f09110e5544045406780ce600401080a12516024408b86d51eb64412045d47d0115019e050988501420084048928b09ae265449b84c5022e024c019889d00ce1b547ad815d0e8e41fa049c0a10042024c048928b00ae135c4ca8937132e23f44c98975022e08cc0e1888701620f041e996fb10e622944518bf7041a61ec3e281b3018a20c421d82a50c22072404e40b1898a10e40d9820d0d56079c7ad4091899a5594945811708b2024436d815d031a34cc0234099816249f404c9280816302c445188a924e902c693f88a524d90266453927280cf00840b88d330385016e06988fe8033028400c805b11ba015a02dc0a10032184446e808b023a5f7447f401989620524002928b0002016c721861109ae26444cb84a92b924a5447e857d0f8a5a0c4168035012e1fd411d89c111a2044c04c80190d32019a02dc4cd0292642c02d86fb008d0296ac88dee8143038446e80e10142039469a40a181c2569426680a119b6444405293550afa3504247977b0d9e3142052c0e12b4a1b3c48f40a181c2237457f80e10e2a59ec02080a1021a06ac80340a18c4a038202dd355010a00d2021c6b5042100d60bb88dd006a55d40bb40359a5600d4739873502ed00d60bb88dd006a380ca108d2a806b010c01a8d2a808723740bb403589ae264c4b38c1f2b921f14b128493095205dc3108e2d2b96034c06f82431cfa19a49844027b35e147a00fc0050042024a00ec0db0046009a008c0570022028400e802300023d4c09a812702421f9c08d8bf710e66214016401d8086015c050805b2ae6008c0a4801d006a6174945801f021a029402084ff219a5534a1d9022806b008c01a401d8046007401ac0f301aa0fe400d401d80464a2c00e84570161007e095801b02590076011928b014a052408688e9093a0e7400e980b1fda00d400f8fee806b0964af781670069007e148801f0305) (ReplayFast.packedGroup 6 0xdc0199791258d00ce1fc80e90812004402880db0e2e265c47e8021006a208418a81b30d66056405b8c3b023605b456f84c3039e00ca01bc409002220841fc8021006a03a402880db0e2e26444bc83c3095a124c18a80b307760bfc01b815900c6635c79c84590d6656a40268ef080c70fe407480db0e2e26444bc84091e76116435983f901d256a4779804d83be05b201bc2311d161b8c4c2402d83aa00d2014c7f52f7e05b200ad5c911b600a406481cd002a08cc0288bf7009a015c9459607005a00dc07d806322121f34099887f07e100de119805117ee013402b928b2c0e00b41df803700c7107c26084a9046650a4246819501f100de9458057046600b4884928b00ae135c4c98975053a0624439823331a20344b7d83c1277605fc0fb806d00f6018a016c18910e63fdc7828f09221242f4068812f006e00b409081091a661f34023904b02f100de0ba80fb096a0f0c18c831f12e500560e6928b2c0e2fdc00a8ff721d100560e680c900520144945805721ea581c9728bf704660344c6880c5002a03fc05c87cd017a055200ac051009a42ec9458015034a01bc09a80f7063e56f414e811307110056028804d2176581c69981bd006e42340bf81f7002a04da068c14f024e048c09684b12e961f344c8812b252a5a0c0ab40bd81de04da014d5c911be0324ae488db00ae014409d819d092a08cc94583bb0152065c87a87cd0052412c05e40c980a22fdc43984a90466073497296532c0e03b40c480c9121e0c140c040c9a6164a3c0008233027602a4248802d0052063c32681eb076a1bca05cc0ff07ae03c49ec97a6816f062c0dd8158815f47ac8fd81431f5902b68919115027a44ca055c00115e2015a052c0e302ce3eea051cfa10286478a042c08502650256055803481173f6c0cf8fc080d73f5c7ed81611f9501a67be81391ef5012e89981a32229009eb5980272d09005e00b817101923e6a00bcf9f00324782003d0bb04ba005c00382b905de0b64035808b00d2059c00c91f9009646dc8ef877322fe549c8fd901d23ea22dc8f98fbb0e9209cc3da83411292222c477406980d63e4c7ce8fab014622947cd8fad1f5245fca938f631f4e01a445b8fa480d31dd4034825d0e9209cc3da8949254a4fb44458298811701ac0b790bb069a022c7c98f9d1f4a01a43ba81391f3645fc7b1852b04e5022e3bc81670032477c9ef884f23f501ae0358f9f02ce47b2035c14d02e23e72003c18d0f5e022c00380bb000218fc03594dd0ef23b543a981c080d7022c00380bb0f5e0634000863f00d647e40a6920680d7022c00380bb0f5e0634000863f02de229404a814d0272482490291e1004e4fd4022945501724664035817b0d4e14a464b4095800e02ec000863f23ee47b48fd93f50ea603243d5877d23be47d48db804501724664035817b0d4e414c1ad8c968117022c0b8816723da5eac8fd408b9f3a0534045404ba3ee22948fc4017831a1dec02587ad0f5e50e43938017014a05c400c91e12f5647aa00bc071000e02ec00080170c6a0252052cf9b0192022e7cf97ab1f59012e3bd90bb05720bbc16c808b1f26012c7cd80c9007a1d3c7cf85ef1ece02943d387510ea63e947d480a70bda3e9a053c25d0ede01843da895712ba21dc83e40a585de213c7d6404b9d7a50c43aa8821014a51240258fa50a3e02dc7b380a71f4e009c7d640a5814a3e7ca188f63015a17e47d3894d1f4a210c7d640ad9ec63d9c7f38173018200d4a5c8fa7004e1c52052d43122fe17bca9388451ec63d9c7d38fa504e64a9c030408b85b20ae40b88019015a022c8da91b9109e50c2045c2b905b202b400c81710ef6063485d80af23c217bc42790510f4e1d44052901b0bda022a052c77b109e536c8f388a523d23cf40c6816f0ef6213c3d3872729b6663c05280010896511445040a5814a18a43c940afa17650c43aa80271042213c42192031e7e48043da8749015e012c28f85b3016e4154030895713fa1f4205bd04b09dd02be85d920124061ed43b7901f2f9e09ca056c01902e2063485d91eb241246fca18917f0bde549c422902501164162053c7b500c21dbc1ad946c8117023c482890326364a9413980612429021606e805102564a2c00084d71322264c4ca897912ea24dc0428179095a0f0cab0816502220554c42808a810b0c1403240818f1e2234457406580ca358c2658c7d0081019603280fd013e2ffc26b8991252a65b470c88dd0e864d546f880851c090196000809f17fe03f40408d63014e584447080651be1029e04f80fd099a23743a1971081030004266809f09ae26444bc84cb25565904a088e05008e06ccad480df1bf9019607e928b0a46054c0688e188067061c08188308053066cbbd80ae804f1d548c54007800e02b447282210e2602b2003c1a90202009c0148007015a085c110821d040202040838f1520da44f484c806502de35640198d8e80cb640ca61403382fa135c4cb899521e6258c47d80a7058e0b141a8806503a201940be892b125e24944ad886b1156103c14d4027815a0884013857b0e21009e0568221004e00a47e34027815a08842c38710800f057c013800700660114056821704420874afb94d12a0e55f49f48713018a058c4f5805e8067011405680712af202da003c15f015a0884019807d000e4d9438840338352))) (q (ReplayFast.packedGroup 6 0x3f2a077c0ef027a05ac7e040ef9fb6050c92440e9830a03a2076c72926d503a62f7869b264d00460338c710eee032403380112a5a01fc072c06901420bacbd540e38ef6038601a800681bf08e496640dd800e028c50840db800e028c4c540038432000a02dc05b0005009e0138002803f007c00140d795e2000a04ec09d000502c6058800281ab06bc00140d38bae000a068c6c70005033e41a80028197160400140c98832000a063c425000502fe6d58002817b54ec00140b999ca000a05bd95f000502ceca98002815f5a1400140ada79e000a054d5590005029ead2800281234c2400140858d9e000a041c8dd0005020631d800280f3189400140698e26000a033c71100050176387800280af1c34001405182e249aa021c0032c3e056c212403f8d9a000a01ac631000500b6841802d30923dc2016c209040e4192011c715000500563608002800f1ebc00387a6802301a47c091250286445a006ca2b001654aa001c00301210016006800b007e1d8a001c01100ce0fe40018015004604d2001c05d002a000c01181a68007052400a8005005a124400187932b7a044c0118001010a0042001c4cd0046000a016c051002a049c011d28b0021005600a9607002100560a481d500ba004411980bf005a1e4c00a8933126e4a544ca84d7027e5e3cac596830152044c2558085103e12a407c8079091900560c48149017e00b43c98043029202fc01687930312020c01a80a7041a06f40db805703aa017409f84d7132a23ec4c98023029e12440a48011031202fc016879325ca0c1404080d301fe02b43e2801517ee0d4433383bb21e102b64b383292b7e0c9c180830310ea0352053c149017e00b435a8792806b00b410081d500ba008c0da80ce805b052401682010007044400880350cea0524001965303dd00d60a48023021e00d2042d2e52c0e12a4119947305061984c0740679042019a01ac0bf002200d4011928b25ca015c22c80850c22440c32380a7211e2b7c0da40a7a5ca581c0fc93110d8663042798262810b000401a8023010a05540bc83150376655cc6081f50215006609480192491022e0458fd681471ebc04ac00725b501ce859867f24bd010602088dd0069010602082472ab200d2020c04100e62ff2043c739000e1eba020c08717f200d425180410afa2fea020c08717f201045ed84cb01bd010644786fb00824a2c5d982fb0229021e04a8087176502562488041012a028c5fd84a90e825dec5ed40a3895a031a04ac04113022514cb686db17b5021e10c803480e7039401a405d8db6004201ed453000e462a018c187032601ca003c7a3012a00c400387570eaa1d443a9873d057248bc8ca921f245600f48ee82ed05aa3ed48e28143244617bc2f6905b014e48b2018c05d000e00c4043870d2205021e01887530f46001c3aa80a3010e0bb48e9863302de2ae43c940878f46001c3aa808681471c440184095800e0174881406380c64452034c0690032059c8894087a20a3de400c90fe802f17b4938400785d6017487780310f461d543ab82ef05d6005c2f780070e1a02ba003c007014647ba00bc017006313e40084017802e0bac02e90ee802f005c175870d21f9005e3ab82eb21760b6417787550ea21d4c3d1873d0572005c0039211237648347d091e30062050c8f79057014e17b490740639efe050c891405d80ba1e843d1806300e6064c04f80cc80df3dec0ae911280db060c7c2406580ca3832031c6050eaa1d44ae3405d8f46061c04887510ea6237445f405b91ba040c26b899511f6032c45740559ef605dc7c1405383064462026c88301c1012e025804d02c205ac7ea404d9f9204a492a404b9fb249ac0b39258806f3e2c8908143225d00ce7f0925d0286492a015c0291faa3efc0cf8fd8805300a49218129248d00a60d1801924d500960128fc91faa04e47df4025804a490c0b39236804b00640a192548043012c7bf401da4c64944cbc90b4803744848a581772275005e00b91e323fa060c7d04013815a004c88c8131224d004e0bb815122250046010801300820044182818a802300d401180db07f203a40098041002202cc00d816d18765d740ac401b8222004405983f901d200d401180db0e2e26444bc80130082056497d947d110e2c0c963811b03660072008c01107f203a401a802301b61c5c4c88979022604740ac811104a601540b6401187f203a401a802301b61c5c4c89295095a102400980410036056461d8087049205b408d81b300222084002801d89e6500200dc3f901d200d401180db0e2e044402e816c80270074009805707ae00cc0c583f901d2124c01480b308ea05b497e81592ef600dc08d8035004a56f400d811331660372014c02107f203a4537899112de004c02b8033031600d401481592732044c3ed87f501e5004e01083f901d200cc0c58493006a00ac9cc811309ae26444c9896f12ce013405984af05fe4f243cc87f501ba5c1c2d382650332004c2f1860500b5013697e802b904200d400283f901d20f5c019818b09260c540ac974b13224a544b7804d036600a405998d102da5decade811b022600ac06b83bf2f4e619c04a402987f203a425880330316124c0a9811d00524f22026c3f901d212c4b6c8249036205b201bc3f901d205b40298d33023500ce1fc80e900a2036c38b899112f2) (q (ReplayFast.packedGroup 6 0x804010800d002e009c874400d801e3e2a005c64d0016037c0a3400b802a008a004c23500f20064006400783320122002c02b00124a2c11980050206013c0038011000201e40829473003a47fc00f802c800f00140278009251609140c6804d0042016c02c80c9001619d40de8007001e0174a96804b00364252003c00700ba3e2a007cf7f00ae3e02005c0050012002c01e4009800a003c012802b008e0634010803700b2013402786fb035a00fc56e8008804b0344007800b00090086081914b020644f402b8020801f000c06b8000800b00140018054800b00141fc8035001e06b401d400f840203440c6804d002a01047c04005805600bc026800f000a020c003400f9f02010c00740218206013c899401d80b6008200cc01d0072006200ec0c7028200a4028401980320242005c025003a002a025c01d0095011604f804480bb027c076405b803a03c202cc01d011500c600e80310049015600e80aa80a700740434051813e6662027c187004901360448024808f027c1fe4041813e02d201fd54b004900ee04f80468073027c1584037803a028a01ac01d1a7900ce00e8ce2805b007404f83ba800b027c945800526d50036438800c801f003c006402587f2027c0128247013e00b45e7809f005a013460986db01a62f8426299e5183900be35580b3031900b600e809f014e033401f86ab00b5009604180a88047027c00e864d00660092006c01d0019006e0428b6a802f000c00b4011802202c200cc09f00e25fe200bc09f1071002e04f864d002a0804044818d020600cc06e8fd2801351f4687400780160024003820122222bd487e400b8012000c0054009813e001c004805d00364fac8884009804601a400396770cc622fa003c007010a008c00b8007004602140058023006a00248a580f1006d0026003802300121aac3c6801901de3b2439d40198346033a00bc665001203dc000400980ea428a003c0232146010400c8007002e3f5c936800924da05ac92b8f5701d60262004cfd702d6495c7ab80770bde1e1403c99a720c2000498e8a2d0a7a17b48d691cb24e200bc3b5835b0011005e00380412146005c035812902ce496a00bc017003201e4cd380eb263a28b401d8287005a04a47c88fe300723db2016d27d236200e484340179d9204a47ae400780820064016804f031a006401a80771fae49b40b5808924ae033476980071046005a020c041006a01dc029805507fa0144051927480ab00d406d4053808200d403b90a30cfa036c1fe4041806a01dc07180db07f2011c05180408013097c02c80112516011cab19029029603040928009122e071c85340518d0219ec85b4045808a625a025c04b0026028c05e404b80ee03b4023805f002601dc04a80ba80871994b03401380fa004c02b809280530114014404180e6495a008c0850195003600680f1002100f604f80968067005405a402581ba0092015c03f016500360068062804302dc01e80c88023008400880548053010cbfc8090804f027c17680ba804b005403c8048803b00d405640118042047c029400f80ae3e2a006c06f0262060c7be4007801a0074003804b00ae49ec0b5925c800f001c006802500ae00ca005c0790001001e3aa800b000e3c6403c80d901360002003c00b001a0074014917f03b6001c98e807f004e08f403480e52f5602941a48453008205140324007801600340408007002243d2005c0850cca1d5478c8119001e002c03c809d01ce44249c4801503f61ca421180f4805345fc7ff401d801a00740258fd51f92076c014877901c100a68a780b90cf60312013c07f0141007602b8fe0801b003401485030056009c78c8051003a179c32d808c80a301ec0798191040203a2014c77b01c2009e006802700da3f42013c00d030644d200ec0792b8d003678c801d004e003403c85a7005202bc0289321007a0d2a014c07903a5003600e8f190052179c03393211e3203ac98e85ef0bda28b400680c300760182033c029006a007407892468053446c013801d1e3200a49908f19001a499437981710cae49aa014d31d004e00742fa85f3005228b40069265018605c493586630cca01868d7906324ee473493c908500c24a9c7a840298b5a009c00e8537002a00a4028c05124c900a606a952a804f007478c8fbf1fb21d54013851f001628ac99080150bce019a013cf190b4e51cc32b932109de009a00ecf19003a3efc0148fd5022e3f440478fdf01d7179c99a408f805222a47ea403b8bce4f12014c0290d2a00ec332808d81ce027201dc0290d1a3c64a3940298f1a3c644388a2d1f2a3c6498e86651f1e030c7b586630cae538c7ef86f31ed23d442f9894901d63f7200ecf19023e00a401d808d011e03e451680fb263a1994331865703224204101811f0252148478c91c7218649a400e94e31ea21e0482e894924ce4a94a7540fb9e3221c207cc03b0d2a1994073408f805200ec08f812924c63c642f393c5013500ee08f81290f1a03e403b926301f628b401d91c90bde01e42f6905f00024c74937928b235653ac4ab895b263600bc48489d9011e0c54086902681f704a408f80f924c63c64cd340f99e3221c404e40f780ae02da014c78d0052047c91f8057249503ce03c809c81e31dec003408b8eee001a00cc08b003249b40d1924481df03bc92d92390346) (ReplayFast.packedGroup 2 0x180d7000200ac1008005001601340c68009000e0032004c4cb00a60114b8c801329ce10f4b8340078996014c302803100320024003400b809a06340028201002a0104005803100190016002802b001d001600280bf0065003e027804d031a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40897 : (runProg 6 (evenMask 217) (s40897,get4 s40897 0) p40897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [12, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h28 h60 h64 h80 h103 h106 h124 h126 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u106 Z2361 106) 109) 126)
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s40897 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z2813 u39 39) u63 63),(R (R Z6942 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z565,Z3816,(R Z7662 u24 24),Z565⟩,⟨Z1356,Z4807,Z1356,Z1356⟩,⟨(R (R u103 Z2028 103) u111 111),Z5443,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩⟩,⟨⟨Z141,(R u126 Z2990 126),Z7267,Z141⟩,⟨Z927,Z4087,(R Z7852 u64 64),Z927⟩,⟨(R u93 Z1489 93),Z4953,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2209,Z5668,Z2209,Z2209⟩⟩,⟨⟨Z291,Z3339,(R (R (R Z7435 u16 16) u28 28) u80 80),Z291⟩,⟨(R u29 Z1050 29),Z4235,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5092 u14 14),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2456 u64 64),(R (R (R Z6302 u16 16) u24 24) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z3578,(R Z7510 u24 24),(R u65 Z440 65)⟩,⟨Z1195,Z4538,Z1195,Z1195⟩,⟨Z1854,Z5247,Z1854,Z1854⟩,⟨(R u113 Z2613 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2840,(R Z6975 u24 24),(R u65 Z30 65)⟩,⟨Z611,Z3860,(R Z7699 u28 28),Z611⟩,⟨Z1391,Z4840,Z1391,Z1391⟩,⟨(R Z2055 u39 39),Z5495,(R Z2055 u39 39),(R Z2055 u39 39)⟩⟩,⟨⟨Z175,(R Z3049 u124 124),(R (R Z7305 u16 16) u80 80),Z175⟩,⟨Z969,(R Z4140 u14 14),Z969,Z969⟩,⟨(R u93 Z1532 93),Z4982,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2236 u111 111),Z5743,(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨Z317,Z3399,(R (R (R Z7452 u16 16) u64 64) u80 80),Z317⟩,⟨Z1114,Z4298,Z1114,Z1114⟩,⟨Z1765,(R Z5118 u14 14),Z1765,Z1765⟩,⟨(R u49 Z2505 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u106 Z498 106),Z3633,Z7532,(R u106 Z498 106)⟩,⟨Z1238,Z4674,Z1238,Z1238⟩,⟨Z1870,Z5281,Z1870,Z1870⟩,⟨Z2667,(R Z6822 u24 24),Z2667,Z2667⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2875,(R (R Z7078 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R (R Z721 u80 80) u110 110),Z3986,Z7748,(R (R Z721 u80 80) u110 110)⟩,⟨Z1440,Z4894,Z1440,Z1440⟩,⟨Z2074,Z5546,Z2074,Z2074⟩⟩,⟨⟨(R u1 Z195 1),(R u126 (R Z3206 u125 125) 126),(R (R Z7402 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1005,(R Z4168 u14 14),Z1005,Z1005⟩,⟨(R u93 Z1590 93),Z5017,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u106 Z2269 106),Z5990,(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨(R u103 Z344 103),Z3463,(R (R Z7472 u16 16) u80 80),(R u103 Z344 103)⟩,⟨Z1139,Z4384,Z1139,Z1139⟩,⟨Z1819,(R Z5151 u14 14),Z1819,Z1819⟩,⟨(R u49 Z2524 49),(R Z6494 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z522,Z3675,(R Z7580 u28 28),Z522⟩,⟨Z1254,Z4746,Z1254,Z1254⟩,⟨Z1945,Z5336,Z1945,Z1945⟩,⟨(R u113 Z2720 113),(R Z6847 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2893,(R Z7157 u64 64),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4036,Z7797,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1468 29),Z4925,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2172 106),Z5604,(R u106 Z2172 106),(R u106 Z2172 106)⟩⟩,⟨⟨Z266,(R u127 Z3298 127),(R (R Z7418 u16 16) u80 80),Z266⟩,⟨Z1028,Z4203,Z1028,Z1028⟩,⟨Z1645,(R Z5068 u14 14),Z1645,Z1645⟩,⟨(R u45 Z2303 45),(R Z6126 u28 28),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z385,Z3510,Z7491,Z385⟩,⟨(R Z1171 u24 24),Z4494,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1835,Z5212,Z1835,Z1835⟩,⟨(R u113 Z2557 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z546,Z3760,(R Z7644 u24 24),Z546⟩,⟨(R Z1329 u28 28),Z4773,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R Z1974 u110 110),Z5384,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z2771 126),(R Z6877 u64 64),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u103 Z2819 103),Z6946,(R u1 Z18 1)⟩,⟨Z580,Z3823,(R (R Z7666 u24 24) u64 64),Z580⟩,⟨Z1360,Z4815,Z1360,Z1360⟩,⟨Z2042,Z5450,Z2042,Z2042⟩⟩,⟨⟨Z159,(R u60 Z3002 60),(R (R Z7293 u16 16) u80 80),Z159⟩,⟨Z932,Z4107,Z932,Z932⟩,⟨(R u93 Z1494 93),Z4957,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2214,Z5693,Z2214,Z2214⟩⟩,⟨⟨Z295,Z3357,(R (R (R Z7439 u16 16) u28 28) u80 80),Z295⟩,⟨(R u93 Z1070 93),Z4254,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1735,(R Z5098 u14 14),Z1735,Z1735⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z6307 u16 16) u28 28) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z459,Z3593,(R Z7515 u28 28),Z459⟩,⟨Z1199,Z4567,Z1199,Z1199⟩,⟨Z1858,Z5254,Z1858,Z1858⟩,⟨(R u113 Z2617 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨Z35,Z2852,(R Z7021 u64 64),Z35⟩,⟨Z615,Z3866,(R (R Z7717 u28 28) u64 64),Z615⟩,⟨Z1395,Z4850,Z1395,Z1395⟩,⟨(R u103 Z2060 103),Z5517,(R u103 Z2060 103),(R u103 Z2060 103)⟩⟩,⟨⟨Z183,(R u60 Z3066 60),(R Z7309 u28 28),Z183⟩,⟨Z979,(R Z4146 u14 14),Z979,Z979⟩,⟨(R u126 (R u93 Z1536 93) 126),Z4991,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2241 u111 111),Z5775,(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z329,Z3422,(R (R Z7457 u16 16) u80 80),Z329⟩,⟨(R Z1119 u24 24),Z4326,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1789,(R Z5127 u14 14),Z1789,Z1789⟩,⟨(R u113 Z2509 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z502,Z3641,Z7546,Z502⟩,⟨Z1242,Z4695,Z1242,Z1242⟩,⟨(R u109 Z1905 109),Z5314,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2676 u124 124),(R Z6826 u24 24),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2880,(R Z7084 u28 28),(R u65 Z67 65)⟩,⟨(R Z745 u16 16),Z4007,(R Z7758 u64 64),(R Z745 u16 16)⟩,⟨Z1445,(R Z4907 u14 14),Z1445,Z1445⟩,⟨Z2083,Z5555,Z2083,Z2083⟩⟩,⟨⟨(R u65 Z227 65),(R u127 Z3242 127),(R (R Z7406 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1016,(R Z4172 u14 14),Z1016,Z1016⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5042,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2275,(R Z6026 u64 64),Z2275,Z2275⟩⟩,⟨⟨Z353,Z3488,(R (R Z7477 u16 16) u80 80),Z353⟩,⟨Z1144,Z4402,Z1144,Z1144⟩,⟨Z1823,(R Z5160 u14 14),Z1823,Z1823⟩,⟨(R u49 Z2529 49),Z6538,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z529,Z3691,Z7613,Z529⟩,⟨(R u29 Z1273 29),(R Z4754 u14 14),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z1950,Z5352,Z1950,Z1950⟩,⟨Z2746,Z6851,Z2746,Z2746⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u113 Z2927 113),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u1 Z104 1)⟩,⟨Z883,Z4054,Z7809,Z883⟩,⟨(R u29 Z1472 29),Z4931,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u106 Z2182 106),Z5620,(R u106 Z2182 106),(R u106 Z2182 106)⟩⟩,⟨⟨Z276,(R u126 Z3305 126),(R (R (R (R Z7423 u16 16) u24 24) u28 28) u80 80),Z276⟩,⟨Z1032,Z4210,Z1032,Z1032⟩,⟨Z1654,(R Z5075 u14 14),Z1654,Z1654⟩,⟨(R u45 Z2307 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z392,Z3530,Z7496,Z392⟩,⟨Z1177,Z4515,Z1177,Z1177⟩,⟨Z1839,Z5218,Z1839,Z1839⟩,⟨(R u49 Z2578 49),Z6743,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z551,Z3764,(R Z7650 u24 24),Z551⟩,⟨Z1337,Z4779,Z1337,Z1337⟩,⟨(R u103 Z2006 103),Z5404,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u126 Z2775 126),(R (R Z6902 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u103 Z2823 103),Z6950,(R u65 Z22 65)⟩,⟨(R (R Z591 u16 16) u28 28),Z3828,(R Z7670 u24 24),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1381 u28 28),Z4822,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2046,Z5459,Z2046,Z2046⟩⟩,⟨⟨Z163,(R Z3025 u63 63),(R (R Z7297 u16 16) u80 80),Z163⟩,⟨Z941,(R Z4126 u14 14),Z941,Z941⟩,⟨(R u29 Z1501 29),Z4967,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2219,Z5711,Z2219,Z2219⟩⟩,⟨⟨Z299,Z3382,(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),Z299⟩,⟨(R u93 Z1083 93),Z4270,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1750,(R Z5105 u14 14),Z1750,Z1750⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R Z6318 u16 16) u80 80),(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩⟩,⟨⟨Z486,Z3614,(R Z7519 u28 28),Z486⟩,⟨Z1230,Z4598,Z1230,Z1230⟩,⟨Z1862,Z5263,Z1862,Z1862⟩,⟨(R u60 Z2637 60),(R Z6805 u64 64),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z2866 u24 24) u64 64),(R (R Z7069 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z3959,Z7733,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1404,Z4859,Z1404,Z1404⟩,⟨(R u103 Z2064 103),Z5527,(R u103 Z2064 103),(R u103 Z2064 103)⟩⟩,⟨⟨Z187,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R Z7352 u28 28) u64 64),Z187⟩,⟨Z984,(R Z4151 u14 14),Z984,Z984⟩,⟨(R u29 Z1556 29),Z5002,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u60 Z2250 60),Z5807,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R u103 Z333 103),Z3430,(R (R Z7461 u16 16) u80 80),(R u103 Z333 103)⟩,⟨Z1125,Z4346,Z1125,Z1125⟩,⟨(R u103 Z1798 103),(R Z5133 u14 14),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2514 113),(R Z6358 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z506,Z3647,(R Z7556 u64 64),Z506⟩,⟨Z1246,Z4735,Z1246,Z1246⟩,⟨(R u109 Z1917 109),Z5321,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2680 u124 124),(R Z6830 u28 28),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2884,(R Z7108 u24 24),(R u65 Z71 65)⟩,⟨(R Z771 u80 80),Z4016,Z7771,(R Z771 u80 80)⟩,⟨Z1453,(R Z4911 u14 14),Z1453,Z1453⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5587,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩⟩,⟨⟨Z244,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R (R Z7410 u16 16) u64 64) u80 80),Z244⟩,⟨Z1020,(R Z4176 u14 14),Z1020,Z1020⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z5058 u14 14),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u106 Z2283 106),Z6046,(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨Z366,Z3495,(R (R (R Z7482 u16 16) u64 64) u80 80),Z366⟩,⟨Z1148,Z4423,Z1148,Z1148⟩,⟨Z1827,(R Z5183 u14 14),Z1827,Z1827⟩,⟨(R u113 Z2549 113),Z6606,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z534,Z3722,(R (R Z7635 u24 24) u28 28),Z534⟩,⟨(R u93 Z1292 93),(R Z4758 u14 14),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1957,Z5364,Z1957,Z1957⟩,⟨(R Z2755 u62 62),Z6858,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z2942 u125 125),(R (R Z7200 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z905,Z4068,(R Z7829 u64 64),Z905⟩,⟨(R u29 Z1476 29),Z4940,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5643,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩⟩,⟨⟨Z283,Z3320,(R (R (R Z7427 u16 16) u24 24) u80 80),Z283⟩,⟨Z1036,Z4216,Z1036,Z1036⟩,⟨(R Z1658 u80 80),(R Z5079 u14 14),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 Z2326 109),(R Z6245 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z401 u80 80),Z3540,(R (R Z7501 u24 24) u28 28),(R Z401 u80 80)⟩,⟨Z1181,Z4520,Z1181,Z1181⟩,⟨Z1846,Z5229,Z1846,Z1846⟩,⟨(R u49 Z2589 49),(R Z6778 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z557,Z3774,(R Z7654 u24 24),Z557⟩,⟨Z1344,Z4790,Z1344,Z1344⟩,⟨(R u103 Z2013 103),Z5422,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u126 Z2780 126),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 (R u103 Z2830 103) 127),(R Z6959 u24 24),(R u65 Z26 65)⟩,⟨Z600,Z3850,(R Z7688 u28 28),Z600⟩,⟨(R Z1385 u28 28),Z4833,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2050,Z5475,Z2050,Z2050⟩⟩,⟨⟨Z167,(R u127 Z3042 127),(R (R Z7301 u16 16) u80 80),Z167⟩,⟨Z960,(R Z4134 u14 14),Z960,Z960⟩,⟨(R u93 Z1528 93),Z4974,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2229,Z5720,Z2229,Z2229⟩⟩,⟨⟨Z305,Z3392,(R (R Z7447 u16 16) u80 80),Z305⟩,⟨Z1102,Z4290,Z1102,Z1102⟩,⟨Z1754,(R Z5111 u14 14),Z1754,Z1754⟩,⟨(R u49 Z2490 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u106 Z492 106),Z3618,Z7524,(R u106 Z492 106)⟩,⟨Z1234,Z4606,Z1234,Z1234⟩,⟨Z1866,Z5272,Z1866,Z1866⟩,⟨Z2647,(R (R Z6818 u24 24) u28 28),Z2647,Z2647⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2871,(R (R Z7074 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z3979 u14 14),(R Z7740 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1409,Z4870,Z1409,Z1409⟩,⟨Z2069,Z5536,Z2069,Z2069⟩⟩,⟨⟨Z191,(R u126 Z3197 126),(R (R Z7398 u16 16) u80 80),Z191⟩,⟨Z989,(R Z4156 u14 14),Z989,Z989⟩,⟨(R u93 Z1580 93),Z5008,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2260,Z5974,Z2260,Z2260⟩⟩,⟨⟨Z340,Z3437,(R (R Z7466 u16 16) u80 80),Z340⟩,⟨Z1133,Z4374,Z1133,Z1133⟩,⟨(R u103 Z1809 103),(R Z5142 u14 14),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2519 113),(R (R Z6449 u24 24) u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z517,Z3654,(R Z7570 u24 24),Z517⟩,⟨Z1250,Z4740,Z1250,Z1250⟩,⟨Z1936,Z5330,Z1936,Z1936⟩,⟨(R u113 Z2708 113),Z6840,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2888,(R (R Z7117 u24 24) u64 64),(R u1 Z90 1)⟩,⟨(R Z776 u111 111),Z4031,Z7782,(R Z776 u111 111)⟩,⟨(R Z1462 u124 124),(R Z4917 u14 14),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u106 Z2165 106),Z5598,(R u106 Z2165 106),(R u106 Z2165 106)⟩⟩,⟨⟨Z257,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z7414 u16 16) u80 80),Z257⟩,⟨Z1024,Z4196,Z1024,Z1024⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z5062 u14 14),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2298 45),Z6078,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3501,(R (R Z7486 u16 16) u80 80),(R (R Z379 u16 16) u24 24)⟩,⟨Z1166,Z4451,Z1166,Z1166⟩,⟨Z1831,Z5202,Z1831,Z1831⟩,⟨(R u113 Z2553 113),(R Z6651 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z542,Z3735,(R (R Z7639 u24 24) u28 28),Z542⟩,⟨Z1315,(R Z4764 u14 14),Z1315,Z1315⟩,⟨Z1966,Z5373,Z1966,Z1966⟩,⟨Z2763,Z6869,Z2763,Z2763⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z2971 u42 42) u62 62),Z7205,(R u65 Z128 65)⟩,⟨Z920,Z4078,Z7834,Z920⟩,⟨(R u93 Z1484 93),Z4946,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2194,Z5658,Z2194,Z2194⟩⟩,⟨⟨Z287,Z3328,(R (R (R Z7431 u16 16) u24 24) u80 80),Z287⟩,⟨Z1040,Z4231,Z1040,Z1040⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5088 u14 14),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2386 45),(R Z6291 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z405 u80 80),Z3572,(R Z7506 u24 24),(R Z405 u80 80)⟩,⟨Z1186,Z4533,Z1186,Z1186⟩,⟨Z1850,Z5238,Z1850,Z1850⟩,⟨(R u113 Z2603 113),(R (R (R Z6782 u16 16) u28 28) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z561,Z3800,(R Z7658 u24 24),Z561⟩,⟨Z1349,Z4800,Z1349,Z1349⟩,⟨(R u103 Z2022 103),Z5431,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2794,(R (R Z6938 u16 16) u80 80),Z2794,Z2794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z2815 127),(R (R Z6943 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z567,Z3818,(R Z7663 u24 24),Z567⟩,⟨Z1357,Z4809,Z1357,Z1357⟩,⟨(R (R u103 Z2029 103) u111 111),Z5444,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩⟩,⟨⟨Z146,(R u126 (R u106 Z2991 106) 126),(R Z7277 u64 64),Z146⟩,⟨Z928,Z4099,Z928,Z928⟩,⟨(R u93 Z1490 93),Z4954,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2210,Z5674,Z2210,Z2210⟩⟩,⟨⟨Z292,Z3351,(R (R (R Z7436 u16 16) u28 28) u80 80),Z292⟩,⟨(R u29 Z1051 29),Z4238,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1712,(R Z5093 u14 14),Z1712,Z1712⟩,⟨(R Z2457 u16 16),(R (R (R Z6303 u16 16) u24 24) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z446 65),Z3579,(R (R Z7511 u24 24) u64 64),(R u65 Z446 65)⟩,⟨Z1196,Z4540,Z1196,Z1196⟩,⟨Z1855,Z5249,Z1855,Z1855⟩,⟨(R u113 Z2614 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2841,(R Z6976 u24 24),(R u65 Z31 65)⟩,⟨(R Z612 u80 80),Z3861,(R (R Z7704 u28 28) u64 64),(R Z612 u80 80)⟩,⟨Z1392,Z4844,Z1392,Z1392⟩,⟨(R u103 Z2057 103),Z5499,(R u103 Z2057 103),(R u103 Z2057 103)⟩⟩,⟨⟨Z177,(R u60 Z3054 60),(R (R (R Z7306 u16 16) u64 64) u80 80),Z177⟩,⟨Z970,(R Z4142 u14 14),Z970,Z970⟩,⟨(R u126 (R u93 Z1533 93) 126),Z4985,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2237 u111 111),Z5756,(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨(R Z322 u39 39),Z3412,(R (R Z7453 u16 16) u80 80),(R Z322 u39 39)⟩,⟨(R Z1116 u24 24),Z4314,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1786 u39 39),(R Z5121 u14 14),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2506 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z499,Z3635,Z7533,Z499⟩,⟨Z1239,Z4675,Z1239,Z1239⟩,⟨Z1871,Z5298,Z1871,Z1871⟩,⟨Z2670,(R Z6823 u24 24),Z2670,Z2670⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2877,(R (R Z7080 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z722 u110 110),Z3994,Z7749,(R Z722 u110 110)⟩,⟨Z1441,(R Z4904 u14 14),Z1441,Z1441⟩,⟨Z2075,Z5547,Z2075,Z2075⟩⟩,⟨⟨(R u1 Z200 1),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R (R Z7403 u16 16) u80 80),(R u1 Z200 1)⟩,⟨(R (R Z1011 u24 24) u28 28),(R Z4169 u14 14),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R u93 Z1591 93),Z5023,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u106 Z2270 106),Z5994,(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨(R u103 Z345 103),Z3464,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u103 Z345 103)⟩,⟨Z1140,Z4386,Z1140,Z1140⟩,⟨Z1820,(R Z5152 u14 14),Z1820,Z1820⟩,⟨(R u49 Z2525 49),(R Z6506 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z524,Z3679,(R Z7582 u28 28),Z524⟩,⟨(R u29 Z1255 29),Z4747,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1946,Z5341,Z1946,Z1946⟩,⟨(R Z2731 u125 125),Z6848,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u49 Z2895 49),Z7158,(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4050 u14 14),Z7798,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1469 29),Z4926,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u106 Z2176 106),Z5612,(R u106 Z2176 106),(R u106 Z2176 106)⟩⟩,⟨⟨(R Z269 u14 14),(R u127 Z3299 127),(R (R Z7419 u16 16) u80 80),(R Z269 u14 14)⟩,⟨Z1029,Z4206,Z1029,Z1029⟩,⟨Z1647,(R Z5069 u14 14),Z1647,Z1647⟩,⟨(R u45 Z2304 45),Z6146,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z386,Z3512,Z7492,Z386⟩,⟨(R Z1172 u24 24),Z4495,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1836,Z5213,Z1836,Z1836⟩,⟨(R u113 Z2558 113),(R Z6719 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z547,Z3761,(R Z7645 u24 24),Z547⟩,⟨(R Z1330 u28 28),Z4774,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z1975 u110 110),Z5385,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2772,(R Z6882 u64 64),Z2772,Z2772⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2820,(R Z6947 u24 24),(R u65 Z19 65)⟩,⟨(R Z587 u16 16),Z3825,(R Z7667 u24 24),(R Z587 u16 16)⟩,⟨Z1374,Z4816,Z1374,Z1374⟩,⟨Z2043,Z5454,Z2043,Z2043⟩⟩,⟨⟨Z160,(R u60 Z3003 60),(R (R Z7294 u16 16) u80 80),Z160⟩,⟨Z933,(R Z4122 u14 14),Z933,Z933⟩,⟨(R u93 Z1496 93),Z4960,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2215,Z5694,Z2215,Z2215⟩⟩,⟨⟨Z296,Z3359,(R (R (R Z7440 u16 16) u28 28) u80 80),Z296⟩,⟨(R u93 Z1076 93),Z4258,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1736 u42 42),(R Z5102 u14 14),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6310 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z462,Z3594,(R Z7516 u28 28),Z462⟩,⟨Z1200,Z4568,Z1200,Z1200⟩,⟨Z1859,Z5258,Z1859,Z1859⟩,⟨Z2626,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z2862 u24 24) u64 64),(R (R Z7053 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z616 u80 80),Z3868,(R (R Z7726 u28 28) u64 64),(R Z616 u80 80)⟩,⟨Z1396,Z4853,Z1396,Z1396⟩,⟨(R u103 Z2061 103),Z5521,(R u103 Z2061 103),(R u103 Z2061 103)⟩⟩,⟨⟨Z184,(R (R u60 (R Z3074 u28 28) 60) u64 64),Z7310,Z184⟩,⟨Z980,(R Z4147 u14 14),Z980,Z980⟩,⟨Z1553,Z4993,Z1553,Z1553⟩,⟨Z2242,Z5779,Z2242,Z2242⟩⟩,⟨⟨(R u103 Z330 103),Z3424,(R (R Z7458 u16 16) u80 80),(R u103 Z330 103)⟩,⟨(R Z1121 u24 24),Z4328,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1791 u39 39),(R Z5128 u14 14),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2510 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u106 Z503 106),Z3642,Z7547,(R u106 Z503 106)⟩,⟨Z1243,Z4696,Z1243,Z1243⟩,⟨(R u109 Z1906 109),Z5315,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2677,(R Z6827 u24 24),Z2677,Z2677⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2881,Z7088,(R u65 Z68 65)⟩,⟨(R Z746 u16 16),Z4012,(R Z7762 u64 64),(R Z746 u16 16)⟩,⟨Z1447,(R Z4908 u14 14),Z1447,Z1447⟩,⟨(R u45 Z2096 45),Z5572,(R u45 Z2096 45),(R u45 Z2096 45)⟩⟩,⟨⟨(R u65 Z232 65),(R u127 Z3244 127),(R (R Z7407 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1017,(R Z4173 u14 14),Z1017,Z1017⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5043,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2277,(R (R Z6041 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z354,Z3489,(R (R (R Z7478 u16 16) u64 64) u80 80),Z354⟩,⟨Z1145,Z4403,Z1145,Z1145⟩,⟨Z1824,(R Z5161 u14 14),Z1824,Z1824⟩,⟨(R u49 Z2530 49),Z6542,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z530,Z3716,(R Z7617 u64 64),Z530⟩,⟨(R u93 Z1281 93),(R Z4755 u14 14),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1951,Z5353,Z1951,Z1951⟩,⟨Z2747,(R Z6855 u64 64),Z2747,Z2747⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u113 Z2928 113),(R (R (R Z7191 u16 16) u28 28) u80 80),(R u65 Z115 65)⟩,⟨Z894,Z4055,Z7818,Z894⟩,⟨(R u29 Z1473 29),Z4932,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u106 Z2183 106) u110 110),Z5621,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩⟩,⟨⟨Z277,Z3317,(R (R (R Z7424 u16 16) u24 24) u80 80),Z277⟩,⟨Z1033,Z4211,Z1033,Z1033⟩,⟨(R Z1655 u80 80),(R Z5076 u14 14),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2312 45),Z6237,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z395,Z3531,Z7498,Z395⟩,⟨Z1178,Z4516,Z1178,Z1178⟩,⟨Z1843,Z5224,Z1843,Z1843⟩,⟨(R u49 Z2579 49),Z6759,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z554,Z3765,(R (R Z7651 u24 24) u64 64),Z554⟩,⟨Z1341,Z4780,Z1341,Z1341⟩,⟨(R u103 Z2007 103),Z5408,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2776,Z6903,Z2776,Z2776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R u103 Z2827 103) 127),Z6952,(R u65 Z23 65)⟩,⟨Z593,Z3829,(R (R Z7672 u24 24) u64 64),Z593⟩,⟨(R Z1382 u28 28),Z4827,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2047,Z5460,Z2047,Z2047⟩⟩,⟨⟨Z164,(R u127 Z3037 127),(R (R Z7298 u16 16) u80 80),Z164⟩,⟨Z957,(R Z4130 u14 14),Z957,Z957⟩,⟨(R u29 Z1502 29),Z4968,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2223,Z5712,Z2223,Z2223⟩⟩,⟨⟨Z300,Z3384,(R (R Z7444 u16 16) u80 80),Z300⟩,⟨Z1091,Z4274,Z1091,Z1091⟩,⟨Z1751,(R Z5106 u14 14),Z1751,Z1751⟩,⟨(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R Z6322 u16 16) u80 80),(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R (R Z2484 u80 80) u110 110) u111 111)⟩⟩,⟨⟨Z488,Z3615,(R Z7520 u28 28),Z488⟩,⟨Z1231,Z4599,Z1231,Z1231⟩,⟨Z1863,Z5264,Z1863,Z1863⟩,⟨(R u60 Z2639 60),(R Z6806 u24 24),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2867,(R (R (R Z7070 u16 16) u24 24) u80 80),(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z3974,Z7734,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1406,Z4862,Z1406,Z1406⟩,⟨(R u103 Z2065 103),Z5528,(R u103 Z2065 103),(R u103 Z2065 103)⟩⟩,⟨⟨Z188,(R u45 (R u29 Z3124 29) 45),(R Z7369 u64 64),Z188⟩,⟨Z985,(R Z4152 u14 14),Z985,Z985⟩,⟨(R u29 Z1564 29),Z5003,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2251,Z5853,Z2251,Z2251⟩⟩,⟨⟨Z334,Z3432,(R (R Z7462 u16 16) u80 80),Z334⟩,⟨Z1128,Z4350,Z1128,Z1128⟩,⟨Z1799,(R Z5134 u14 14),Z1799,Z1799⟩,⟨(R u113 Z2515 113),Z6378,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z512,Z3649,(R (R Z7567 u24 24) u28 28),Z512⟩,⟨Z1247,Z4736,Z1247,Z1247⟩,⟨Z1924,Z5322,Z1924,Z1924⟩,⟨Z2681,(R Z6833 u28 28),Z2681,Z2681⟩⟩⟩,⟨⟨⟨Z87,Z2885,(R Z7109 u24 24),Z87⟩,⟨(R (R Z772 u80 80) u111 111),Z4027,Z7776,(R (R Z772 u80 80) u111 111)⟩,⟨Z1456,(R Z4912 u14 14),Z1456,Z1456⟩,⟨(R u109 Z2121 109),Z5589,(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨Z247,(R u127 (R Z3259 u125 125) 127),(R (R (R Z7411 u16 16) u24 24) u80 80),Z247⟩,⟨Z1021,Z4190,Z1021,Z1021⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5059 u14 14),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2286,(R Z6058 u28 28),Z2286,Z2286⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3496,(R (R Z7483 u16 16) u80 80),(R (R Z374 u16 16) u24 24)⟩,⟨Z1160,Z4426,Z1160,Z1160⟩,⟨Z1828,Z5197,Z1828,Z1828⟩,⟨(R u113 Z2550 113),(R Z6626 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z536,Z3724,(R (R Z7636 u24 24) u28 28),Z536⟩,⟨(R u93 Z1293 93),(R Z4759 u14 14),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1960,Z5367,Z1960,Z1960⟩,⟨Z2757,Z6863,Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2946,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z125 65)⟩,⟨Z906,Z4071,(R Z7831 u64 64),Z906⟩,⟨(R u29 Z1477 29),Z4941,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u106 Z2188 106) u110 110),Z5653,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩⟩,⟨⟨Z284,Z3321,(R (R (R Z7428 u16 16) u24 24) u80 80),Z284⟩,⟨Z1037,Z4219,Z1037,Z1037⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5082 u14 14),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R Z6247 u24 24),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩⟩,⟨⟨Z402,Z3563,(R Z7502 u24 24),Z402⟩,⟨Z1182,Z4529,Z1182,Z1182⟩,⟨Z1847,Z5230,Z1847,Z1847⟩,⟨(R u49 Z2590 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z558,Z3793,(R Z7655 u24 24),Z558⟩,⟨Z1346,Z4793,Z1346,Z1346⟩,⟨(R u103 Z2015 103),Z5425,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2783,(R (R (R Z6935 u16 16) u28 28) u80 80),Z2783,Z2783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z2831 127),(R Z6972 u24 24),(R u65 Z27 65)⟩,⟨Z601,Z3854,(R Z7690 u28 28),Z601⟩,⟨Z1388,Z4834,Z1388,Z1388⟩,⟨(R Z2051 u39 39),Z5476,(R Z2051 u39 39),(R Z2051 u39 39)⟩⟩,⟨⟨Z172,(R u127 Z3043 127),(R (R Z7302 u16 16) u80 80),Z172⟩,⟨Z962,(R Z4136 u14 14),Z962,Z962⟩,⟨(R u93 Z1529 93),Z4975,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2230,Z5721,Z2230,Z2230⟩⟩,⟨⟨Z306,Z3393,(R (R Z7448 u16 16) u80 80),Z306⟩,⟨Z1105,Z4294,Z1105,Z1105⟩,⟨(R u106 Z1755 106),(R Z5115 u14 14),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2492 49),(R (R Z6333 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u106 Z495 106),Z3619,Z7525,(R u106 Z495 106)⟩,⟨Z1235,Z4607,Z1235,Z1235⟩,⟨Z1867,Z5273,Z1867,Z1867⟩,⟨(R u60 Z2648 60),(R Z6819 u24 24),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2872,(R (R Z7075 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z714,(R Z3980 u14 14),Z7741,Z714⟩,⟨Z1410,Z4872,Z1410,Z1410⟩,⟨Z2070,Z5537,Z2070,Z2070⟩⟩,⟨⟨Z192,(R u126 Z3199 126),(R (R (R Z7399 u16 16) u24 24) u80 80),Z192⟩,⟨Z992,(R Z4165 u14 14),Z992,Z992⟩,⟨(R u93 Z1581 93),Z5012,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u60 Z2261 60),Z5978,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R u103 Z341 103),Z3439,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u103 Z341 103)⟩,⟨Z1134,Z4376,Z1134,Z1134⟩,⟨(R u103 Z1810 103),(R Z5143 u14 14),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2521 113),(R (R Z6451 u24 24) u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z518,Z3656,(R Z7571 u24 24),Z518⟩,⟨Z1251,Z4741,Z1251,Z1251⟩,⟨Z1937,Z5331,Z1937,Z1937⟩,⟨(R u113 Z2713 113),Z6841,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2890,(R (R Z7127 u28 28) u64 64),(R u1 Z91 1)⟩,⟨Z830,Z4032,(R Z7786 u64 64),Z830⟩,⟨(R Z1463 u124 124),Z4922,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u106 Z2166 106),Z5599,(R u106 Z2166 106),(R u106 Z2166 106)⟩⟩,⟨⟨Z259,(R u127 (R u126 Z3292 126) 127),(R (R Z7415 u16 16) u80 80),Z259⟩,⟨Z1025,Z4198,Z1025,Z1025⟩,⟨Z1637,(R Z5063 u14 14),Z1637,Z1637⟩,⟨(R u45 Z2299 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z380,Z3505,(R (R (R Z7488 u16 16) u64 64) u80 80),Z380⟩,⟨Z1167,Z4470,Z1167,Z1167⟩,⟨Z1832,Z5203,Z1832,Z1832⟩,⟨(R u113 Z2554 113),Z6666,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z543,Z3756,(R (R Z7640 u24 24) u28 28),Z543⟩,⟨Z1316,Z4769,Z1316,Z1316⟩,⟨Z1969,Z5376,Z1969,Z1969⟩,⟨Z2764,(R Z6873 u64 64),Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u126 (R u106 Z2978 106) 126),Z7208,(R u65 Z129 65)⟩,⟨Z923,Z4079,(R Z7836 u64 64),Z923⟩,⟨(R u93 Z1485 93),Z4947,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2197,Z5659,Z2197,Z2197⟩⟩,⟨⟨Z288,Z3333,(R (R (R Z7432 u16 16) u24 24) u80 80),Z288⟩,⟨Z1041,Z4232,Z1041,Z1041⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5089 u14 14),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2395 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z406,Z3574,(R Z7507 u24 24),Z406⟩,⟨Z1187,Z4534,Z1187,Z1187⟩,⟨Z1851,Z5241,Z1851,Z1851⟩,⟨(R u113 Z2604 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z562,Z3801,(R (R Z7659 u24 24) u64 64),Z562⟩,⟨Z1353,Z4801,Z1353,Z1353⟩,⟨(R (R u103 Z2024 103) u111 111),Z5432,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R Z6939 u16 16) u80 80),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u103 Z2816 103),(R (R Z6944 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z569,Z3820,(R Z7664 u24 24),Z569⟩,⟨Z1358,Z4813,Z1358,Z1358⟩,⟨Z2030,Z5445,Z2030,Z2030⟩⟩,⟨⟨Z152,(R u106 Z2992 106),Z7278,Z152⟩,⟨Z930,Z4100,Z930,Z930⟩,⟨(R u93 Z1491 93),Z4955,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2211,Z5675,Z2211,Z2211⟩⟩,⟨⟨Z293,Z3352,(R (R (R Z7437 u16 16) u28 28) u80 80),Z293⟩,⟨(R u29 Z1056 29),Z4239,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1733 u42 42),(R Z5096 u14 14),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6305 u16 16) u28 28) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z3589,(R Z7512 u28 28),(R u65 Z447 65)⟩,⟨Z1197,Z4555,Z1197,Z1197⟩,⟨Z1856,Z5252,Z1856,Z1856⟩,⟨(R u113 Z2615 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2843,(R (R Z6981 u24 24) u64 64),(R u65 Z32 65)⟩,⟨(R Z613 u80 80),Z3863,(R Z7705 u28 28),(R Z613 u80 80)⟩,⟨Z1393,Z4845,Z1393,Z1393⟩,⟨(R u103 Z2058 103),Z5510,(R u103 Z2058 103),(R u103 Z2058 103)⟩⟩,⟨⟨Z181,(R u60 Z3055 60),Z7307,Z181⟩,⟨Z971,(R Z4143 u14 14),Z971,Z971⟩,⟨(R u93 Z1534 93),Z4986,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2238 u111 111),Z5757,(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨(R Z323 u39 39),Z3413,(R (R Z7454 u16 16) u80 80),(R Z323 u39 39)⟩,⟨(R Z1117 u24 24),Z4318,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1787 u39 39),(R Z5122 u14 14),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2507 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u106 Z500 106),Z3637,Z7537,(R u106 Z500 106)⟩,⟨Z1240,Z4679,Z1240,Z1240⟩,⟨(R u45 Z1879 45),Z5299,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2673,(R Z6824 u24 24),Z2673,Z2673⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2878,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z65 65)⟩,⟨Z724,Z4002,(R Z7753 u64 64),Z724⟩,⟨Z1442,(R Z4905 u14 14),Z1442,Z1442⟩,⟨Z2076,Z5553,Z2076,Z2076⟩⟩,⟨⟨(R u65 Z221 65),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R (R Z7404 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R (R Z1014 u24 24) u28 28),(R Z4170 u14 14),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5024,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u106 Z2272 106),Z5998,(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨(R u103 Z346 103),Z3465,(R (R Z7474 u16 16) u80 80),(R u103 Z346 103)⟩,⟨Z1142,Z4388,Z1142,Z1142⟩,⟨Z1821,(R Z5153 u14 14),Z1821,Z1821⟩,⟨(R u49 Z2526 49),(R Z6510 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z525,Z3689,(R (R Z7587 u28 28) u64 64),Z525⟩,⟨(R u29 Z1260 29),(R Z4751 u14 14),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1947,Z5343,Z1947,Z1947⟩,⟨Z2734,Z6849,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u49 Z2902 49),(R Z7187 u64 64),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4051 u14 14),Z7803,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1470 29),Z4927,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u106 Z2177 106),Z5613,(R u106 Z2177 106),(R u106 Z2177 106)⟩⟩,⟨⟨Z270,(R u127 Z3300 127),(R (R Z7421 u16 16) u80 80),Z270⟩,⟨Z1030,Z4207,Z1030,Z1030⟩,⟨Z1650,(R Z5073 u14 14),Z1650,Z1650⟩,⟨(R u45 Z2305 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z389,Z3527,Z7494,Z389⟩,⟨(R Z1173 u24 24),Z4498,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1837,Z5216,Z1837,Z1837⟩,⟨(R u49 Z2576 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z548,Z3762,(R Z7646 u24 24),Z548⟩,⟨Z1335,Z4775,Z1335,Z1335⟩,⟨(R Z1976 u110 110),Z5386,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2773,(R (R Z6886 u16 16) u80 80),Z2773,Z2773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R u103 Z2821 103) 127),(R Z6948 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z588 u16 16) u28 28),Z3826,(R Z7668 u24 24),(R (R Z588 u16 16) u28 28)⟩,⟨Z1375,Z4820,Z1375,Z1375⟩,⟨Z2044,Z5455,Z2044,Z2044⟩⟩,⟨⟨Z161,(R u60 Z3007 60),(R (R (R Z7295 u16 16) u24 24) u80 80),Z161⟩,⟨Z934,(R Z4123 u14 14),Z934,Z934⟩,⟨(R (R u93 Z1499 93) u125 125),Z4961,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2217,Z5698,Z2217,Z2217⟩⟩,⟨⟨Z297,Z3375,(R (R (R Z7441 u16 16) u28 28) u80 80),Z297⟩,⟨(R u93 Z1077 93),Z4260,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1737 u42 42),(R Z5103 u14 14),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2478,(R (R Z6314 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R Z480 u14 14),Z3596,(R Z7517 u28 28),(R Z480 u14 14)⟩,⟨Z1228,Z4571,Z1228,Z1228⟩,⟨Z1860,Z5259,Z1860,Z1860⟩,⟨Z2628,(R Z6794 u24 24),Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z2864 u24 24) u64 64),Z7054,(R u1 Z37 1)⟩,⟨(R Z617 u80 80),Z3875,(R (R Z7729 u28 28) u64 64),(R Z617 u80 80)⟩,⟨Z1401,Z4854,Z1401,Z1401⟩,⟨(R u103 Z2062 103),Z5522,(R u103 Z2062 103),(R u103 Z2062 103)⟩⟩,⟨⟨Z185,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R Z7342 u24 24) u64 64),Z185⟩,⟨Z981,(R Z4148 u14 14),Z981,Z981⟩,⟨(R u29 Z1554 29),Z4997,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u60 Z2248 60),Z5802,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z331,Z3427,(R (R Z7459 u16 16) u80 80),Z331⟩,⟨Z1122,Z4332,Z1122,Z1122⟩,⟨(R u103 Z1796 103),(R Z5129 u14 14),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2511 113),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u106 Z504 106),Z3644,(R Z7551 u64 64),(R u106 Z504 106)⟩,⟨Z1244,(R Z4733 u14 14),Z1244,Z1244⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5316,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2678 u124 124),(R (R Z6828 u24 24) u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2882,Z7092,(R u65 Z69 65)⟩,⟨(R Z747 u16 16),Z4014,Z7769,(R Z747 u16 16)⟩,⟨Z1450,(R Z4909 u14 14),Z1450,Z1450⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5573,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩⟩,⟨⟨(R u65 Z233 65),(R u127 Z3246 127),(R (R Z7408 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1018,(R Z4174 u14 14),Z1018,Z1018⟩,⟨Z1606,Z5047,Z1606,Z1606⟩,⟨(R u106 Z2279 106),(R (R Z6042 u16 16) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨Z357,Z3491,(R (R Z7479 u16 16) u80 80),Z357⟩,⟨Z1146,Z4406,Z1146,Z1146⟩,⟨Z1825,(R Z5178 u14 14),Z1825,Z1825⟩,⟨(R u49 Z2531 49),Z6574,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z531,Z3718,Z7618,Z531⟩,⟨(R u93 Z1286 93),(R Z4756 u14 14),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1954,Z5354,Z1954,Z1954⟩,⟨Z2750,Z6856,Z2750,Z2750⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u113 Z2933 113),(R (R Z7196 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z900,Z4056,(R Z7822 u64 64),Z900⟩,⟨(R u29 Z1474 29),Z4933,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R u106 Z2184 106) u110 110),Z5638,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩⟩,⟨⟨Z281,Z3318,(R (R (R Z7425 u16 16) u24 24) u80 80),Z281⟩,⟨Z1034,Z4213,Z1034,Z1034⟩,⟨(R Z1656 u80 80),(R Z5077 u14 14),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 Z2322 109),Z6238,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z398,Z3534,Z7499,Z398⟩,⟨Z1179,Z4518,Z1179,Z1179⟩,⟨Z1844,Z5225,Z1844,Z1844⟩,⟨(R u49 Z2587 49),(R Z6763 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z555,Z3767,(R Z7652 u24 24),Z555⟩,⟨Z1342,Z4784,Z1342,Z1342⟩,⟨(R u103 Z2009 103),Z5420,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u126 Z2777 126),(R (R Z6932 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z2828 127),Z6953,(R u65 Z24 65)⟩,⟨Z594,Z3830,(R Z7678 u24 24),Z594⟩,⟨(R Z1383 u28 28),Z4828,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2048,Z5468,Z2048,Z2048⟩⟩,⟨⟨Z165,(R u127 Z3038 127),(R (R Z7299 u16 16) u80 80),Z165⟩,⟨Z958,(R Z4131 u14 14),Z958,Z958⟩,⟨(R u29 Z1505 29),Z4970,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2224,Z5713,Z2224,Z2224⟩⟩,⟨⟨Z302,Z3385,(R (R Z7445 u16 16) u80 80),Z302⟩,⟨Z1095,Z4275,Z1095,Z1095⟩,⟨(R u106 Z1752 106),(R Z5109 u14 14),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R Z6326 u16 16) u80 80),(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R (R Z2485 u80 80) u110 110) u111 111)⟩⟩,⟨⟨(R u106 Z489 106),Z3616,(R (R Z7521 u28 28) u64 64),(R u106 Z489 106)⟩,⟨Z1232,Z4602,Z1232,Z1232⟩,⟨Z1864,Z5268,Z1864,Z1864⟩,⟨(R u60 Z2645 60),Z6813,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2869,(R (R (R Z7071 u16 16) u28 28) u80 80),(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z3975,Z7735,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1407,Z4863,Z1407,Z1407⟩,⟨(R u103 Z2066 103),Z5532,(R u103 Z2066 103),(R u103 Z2066 103)⟩⟩,⟨⟨Z189,(R u45 (R u29 Z3125 29) 45),Z7372,Z189⟩,⟨Z986,(R Z4154 u14 14),Z986,Z986⟩,⟨(R u29 Z1565 29),Z5006,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u60 Z2252 60),(R (R Z5895 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨(R u103 Z335 103),Z3433,(R (R Z7463 u16 16) u80 80),(R u103 Z335 103)⟩,⟨Z1131,Z4351,Z1131,Z1131⟩,⟨Z1800,(R Z5138 u14 14),Z1800,Z1800⟩,⟨(R u113 Z2516 113),(R Z6406 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z513,Z3651,(R Z7568 u24 24),Z513⟩,⟨Z1248,Z4737,Z1248,Z1248⟩,⟨Z1925,Z5323,Z1925,Z1925⟩,⟨(R u49 Z2682 49),(R (R Z6838 u28 28) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨Z88,Z2886,(R Z7110 u24 24),Z88⟩,⟨(R (R Z773 u80 80) u111 111),Z4028,Z7777,(R (R Z773 u80 80) u111 111)⟩,⟨Z1460,(R Z4915 u14 14),Z1460,Z1460⟩,⟨(R u109 Z2122 109),Z5593,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z250,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R (R Z7412 u16 16) u28 28) u80 80),Z250⟩,⟨Z1022,Z4191,Z1022,Z1022⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5060 u14 14),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R Z2293 u124 124),Z6062,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3498,(R (R Z7484 u16 16) u80 80),(R (R Z377 u16 16) u24 24)⟩,⟨Z1161,Z4447,Z1161,Z1161⟩,⟨Z1829,Z5198,Z1829,Z1829⟩,⟨(R u113 Z2551 113),Z6630,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z539,Z3726,(R (R Z7637 u24 24) u28 28),Z539⟩,⟨Z1304,(R Z4762 u14 14),Z1304,Z1304⟩,⟨Z1962,Z5368,Z1962,Z1962⟩,⟨(R Z2759 u62 62),Z6864,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u60 Z2950 60),(R Z7203 u24 24),(R u65 Z126 65)⟩,⟨Z907,Z4075,(R Z7832 u64 64),Z907⟩,⟨(R u29 Z1478 29),Z4942,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2189,Z5654,Z2189,Z2189⟩⟩,⟨⟨Z285,Z3325,(R (R (R Z7429 u16 16) u24 24) u80 80),Z285⟩,⟨Z1038,Z4220,Z1038,Z1038⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5083 u14 14),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2331 45),(R Z6251 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z403 u80 80),Z3564,(R Z7503 u24 24),(R Z403 u80 80)⟩,⟨Z1183,Z4530,Z1183,Z1183⟩,⟨Z1848,Z5231,Z1848,Z1848⟩,⟨(R u49 Z2591 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z559,Z3794,(R Z7656 u24 24),Z559⟩,⟨Z1347,Z4794,Z1347,Z1347⟩,⟨(R u103 Z2016 103),Z5426,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2787,(R (R Z6936 u16 16) u80 80),Z2787,Z2787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u103 Z2832 103),(R Z6973 u24 24),(R u65 Z28 65)⟩,⟨Z605,Z3855,(R Z7691 u28 28),Z605⟩,⟨Z1389,Z4838,Z1389,Z1389⟩,⟨(R Z2052 u39 39),Z5477,(R Z2052 u39 39),(R Z2052 u39 39)⟩⟩,⟨⟨Z173,(R u127 Z3044 127),(R (R Z7303 u16 16) u80 80),Z173⟩,⟨Z967,(R Z4138 u14 14),Z967,Z967⟩,⟨(R u126 (R u93 Z1530 93) 126),Z4979,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2231,Z5738,Z2231,Z2231⟩⟩,⟨⟨Z308,Z3395,(R (R Z7449 u16 16) u80 80),Z308⟩,⟨Z1112,Z4295,Z1112,Z1112⟩,⟨(R u106 Z1756 106),(R Z5116 u14 14),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2496 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z496,Z3620,Z7528,Z496⟩,⟨Z1236,Z4608,Z1236,Z1236⟩,⟨Z1868,Z5279,Z1868,Z1868⟩,⟨Z2651,(R Z6820 u24 24),Z2651,Z2651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2873,(R (R Z7076 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R (R Z719 u80 80) u110 110),Z3982,Z7742,(R (R Z719 u80 80) u110 110)⟩,⟨Z1411,Z4889,Z1411,Z1411⟩,⟨Z2071,Z5538,Z2071,Z2071⟩⟩,⟨⟨Z193,(R u126 Z3202 126),(R (R (R Z7400 u16 16) u28 28) u80 80),Z193⟩,⟨Z993,(R Z4166 u14 14),Z993,Z993⟩,⟨(R u93 Z1582 93),Z5015,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u60 Z2262 60),(R Z5982 u24 24),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R u103 Z342 103),Z3460,(R (R Z7468 u16 16) u80 80),(R u103 Z342 103)⟩,⟨Z1135,Z4378,Z1135,Z1135⟩,⟨Z1815,(R Z5144 u14 14),Z1815,Z1815⟩,⟨Z2522,(R Z6454 u24 24),Z2522,Z2522⟩⟩,⟨⟨Z519,Z3660,(R Z7572 u24 24),Z519⟩,⟨Z1252,Z4742,Z1252,Z1252⟩,⟨Z1940,Z5334,Z1940,Z1940⟩,⟨(R u113 Z2714 113),Z6842,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2891,Z7147,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4034,(R Z7790 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1464 u124 124),Z4923,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u106 Z2170 106),Z5602,(R u106 Z2170 106),(R u106 Z2170 106)⟩⟩,⟨⟨Z260,(R u127 (R u126 Z3293 126) 127),(R (R Z7416 u16 16) u80 80),Z260⟩,⟨Z1026,Z4200,Z1026,Z1026⟩,⟨Z1641,(R Z5064 u14 14),Z1641,Z1641⟩,⟨(R u45 Z2300 45),(R (R Z6111 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z382,Z3506,(R Z7489 u24 24),Z382⟩,⟨(R Z1169 u24 24),Z4471,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1833,Z5204,Z1833,Z1833⟩,⟨(R u113 Z2555 113),(R Z6670 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z544,Z3758,(R (R (R Z7642 u24 24) u28 28) u64 64),Z544⟩,⟨Z1327,Z4771,Z1327,Z1327⟩,⟨(R Z1971 u110 110),Z5377,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z2768 126),Z6874,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u126 Z2979 126),Z7209,(R u65 Z130 65)⟩,⟨Z924,Z4083,(R Z7841 u64 64),Z924⟩,⟨(R u93 Z1486 93),Z4948,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2198,Z5663,Z2198,Z2198⟩⟩,⟨⟨Z289,Z3335,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z289⟩,⟨Z1042,Z4233,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5090 u14 14),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2435,(R (R Z6298 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z408 1),Z3575,(R Z7508 u24 24),(R u1 Z408 1)⟩,⟨Z1190,Z4535,Z1190,Z1190⟩,⟨Z1852,Z5242,Z1852,Z1852⟩,⟨(R u113 Z2605 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z563,Z3811,(R Z7660 u24 24),Z563⟩,⟨Z1354,Z4802,Z1354,Z1354⟩,⟨(R (R u103 Z2025 103) u111 111),Z5434,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R Z2810 u39 39),(R (R Z6940 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z2818 127),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u1 Z12 1)⟩,⟨Z574,Z3821,(R Z7665 u24 24),Z574⟩,⟨Z1359,Z4814,Z1359,Z1359⟩,⟨Z2041,Z5449,Z2041,Z2041⟩⟩,⟨⟨Z158,Z2999,(R Z7282 u64 64),Z158⟩,⟨Z931,Z4103,Z931,Z931⟩,⟨(R u93 Z1493 93),Z4956,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2212,Z5676,Z2212,Z2212⟩⟩,⟨⟨Z294,Z3353,(R (R (R Z7438 u16 16) u28 28) u80 80),Z294⟩,⟨(R u29 Z1057 29),Z4240,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1734 u42 42),(R Z5097 u14 14),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z6306 u16 16) u28 28) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z455,Z3591,(R Z7513 u28 28),Z455⟩,⟨Z1198,Z4556,Z1198,Z1198⟩,⟨Z1857,Z5253,Z1857,Z1857⟩,⟨(R u113 Z2616 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2846,Z7017,(R u65 Z34 65)⟩,⟨(R Z614 u80 80),Z3864,(R (R Z7711 u28 28) u64 64),(R Z614 u80 80)⟩,⟨Z1394,Z4849,Z1394,Z1394⟩,⟨(R u103 Z2059 103),Z5516,(R u103 Z2059 103),(R u103 Z2059 103)⟩⟩,⟨⟨Z182,(R u60 Z3060 60),(R Z7308 u24 24),Z182⟩,⟨Z972,(R Z4144 u14 14),Z972,Z972⟩,⟨(R u126 (R u93 Z1535 93) 126),Z4987,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2240 u111 111),Z5774,(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z328,Z3417,(R (R Z7455 u16 16) u80 80),Z328⟩,⟨(R Z1118 u24 24),Z4325,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1788 u39 39),(R Z5123 u14 14),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2508 113),(R (R Z6343 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u106 Z501 106),Z3639,(R Z7538 u64 64),(R u106 Z501 106)⟩,⟨Z1241,Z4694,Z1241,Z1241⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5303,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2675 u124 124),(R Z6825 u24 24),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2879,(R Z7083 u24 24),(R u65 Z66 65)⟩,⟨Z742,Z4006,Z7754,Z742⟩,⟨Z1444,(R Z4906 u14 14),Z1444,Z1444⟩,⟨Z2082,Z5554,Z2082,Z2082⟩⟩,⟨⟨(R u65 Z226 65),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R (R Z7405 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R (R Z1015 u24 24) u28 28),(R Z4171 u14 14),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R u93 Z1593 93),Z5025,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2273,Z6006,Z2273,Z2273⟩⟩,⟨⟨Z347,Z3467,(R (R Z7475 u16 16) u80 80),Z347⟩,⟨Z1143,Z4400,Z1143,Z1143⟩,⟨Z1822,(R Z5159 u14 14),Z1822,Z1822⟩,⟨(R u49 Z2528 49),Z6534,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z528,Z3690,Z7607,Z528⟩,⟨(R u29 Z1261 29),(R Z4753 u14 14),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1948,Z5347,Z1948,Z1948⟩,⟨Z2737,Z6850,Z2737,Z2737⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u113 Z2921 113),(R (R Z7188 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4052 u14 14),Z7808,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1471 29),Z4928,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u106 Z2178 106),Z5619,(R u106 Z2178 106),(R u106 Z2178 106)⟩⟩,⟨⟨Z275,(R u126 Z3304 126),(R (R (R Z7422 u16 16) u64 64) u80 80),Z275⟩,⟨Z1031,Z4209,Z1031,Z1031⟩,⟨(R Z1653 u80 80),(R Z5074 u14 14),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2306 45),(R Z6190 u28 28),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z391,Z3528,Z7495,Z391⟩,⟨Z1175,Z4514,Z1175,Z1175⟩,⟨Z1838,Z5217,Z1838,Z1838⟩,⟨(R u49 Z2577 49),(R Z6736 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z550,Z3763,(R Z7649 u24 24),Z550⟩,⟨Z1336,Z4778,Z1336,Z1336⟩,⟨(R u103 Z2004 103),Z5403,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u126 Z2774 126),(R Z6889 u24 24),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z2822 127),Z6949,(R u65 Z21 65)⟩,⟨(R (R Z590 u16 16) u28 28),Z3827,(R Z7669 u24 24),(R (R Z590 u16 16) u28 28)⟩,⟨Z1380,Z4821,Z1380,Z1380⟩,⟨Z2045,Z5458,Z2045,Z2045⟩⟩,⟨⟨Z162,(R u60 Z3009 60),(R (R (R Z7296 u16 16) u28 28) u80 80),Z162⟩,⟨Z936,(R Z4124 u14 14),Z936,Z936⟩,⟨Z1500,Z4966,Z1500,Z1500⟩,⟨Z2218,Z5708,Z2218,Z2218⟩⟩,⟨⟨Z298,Z3378,(R (R (R Z7442 u16 16) u28 28) u80 80),Z298⟩,⟨(R u93 Z1082 93),Z4262,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u106 Z1749 106),(R Z5104 u14 14),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2482 u110 110) u111 111),(R (R Z6315 u16 16) u80 80),(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩⟩,⟨⟨(R Z483 u42 42),Z3613,(R Z7518 u28 28),(R Z483 u42 42)⟩,⟨Z1229,Z4576,Z1229,Z1229⟩,⟨Z1861,Z5262,Z1861,Z1861⟩,⟨(R u60 Z2633 60),Z6801,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z2865 u24 24) u64 64),(R (R Z7068 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z618,Z3881,(R (R Z7731 u28 28) u64 64),Z618⟩,⟨Z1402,Z4855,Z1402,Z1402⟩,⟨(R u103 Z2063 103),Z5523,(R u103 Z2063 103),(R u103 Z2063 103)⟩⟩,⟨⟨Z186,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z7343 u28 28),Z186⟩,⟨Z983,(R Z4150 u14 14),Z983,Z983⟩,⟨(R u29 Z1555 29),Z4998,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2249,Z5803,Z2249,Z2249⟩⟩,⟨⟨Z332,Z3428,(R (R (R Z7460 u16 16) u64 64) u80 80),Z332⟩,⟨Z1124,Z4334,Z1124,Z1124⟩,⟨(R u103 Z1797 103),(R Z5132 u14 14),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2513 113),Z6350,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u106 Z505 106),Z3645,Z7552,(R u106 Z505 106)⟩,⟨Z1245,Z4734,Z1245,Z1245⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5318,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2679 u124 124),(R Z6829 u28 28),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2883,Z7093,(R u65 Z70 65)⟩,⟨(R Z748 u16 16),Z4015,Z7770,(R Z748 u16 16)⟩,⟨Z1451,(R Z4910 u14 14),Z1451,Z1451⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5577,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩⟩,⟨⟨(R u65 Z239 65),(R u127 Z3255 127),(R (R Z7409 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1019,(R Z4175 u14 14),Z1019,Z1019⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z5057 u14 14),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u106 Z2281 106),(R (R Z6043 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨Z360,Z3493,(R (R Z7481 u16 16) u80 80),Z360⟩,⟨Z1147,Z4408,Z1147,Z1147⟩,⟨Z1826,(R Z5179 u14 14),Z1826,Z1826⟩,⟨(R u49 Z2532 49),Z6578,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z533,Z3719,(R Z7622 u64 64),Z533⟩,⟨(R u93 Z1287 93),(R Z4757 u14 14),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1956,Z5358,Z1956,Z1956⟩,⟨Z2753,Z6857,Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u113 Z2934 113),(R (R Z7197 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z901,Z4062,Z7823,Z901⟩,⟨(R u29 Z1475 29),Z4938,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u106 Z2185 106) u110 110),Z5639,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩⟩,⟨⟨Z282,Z3319,(R (R (R Z7426 u16 16) u24 24) u80 80),Z282⟩,⟨Z1035,Z4215,Z1035,Z1035⟩,⟨(R Z1657 u80 80),(R Z5078 u14 14),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 Z2324 109),Z6239,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z400 u80 80),Z3536,(R Z7500 u64 64),(R Z400 u80 80)⟩,⟨Z1180,Z4519,Z1180,Z1180⟩,⟨Z1845,Z5226,Z1845,Z1845⟩,⟨(R u49 Z2588 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z556,Z3773,(R Z7653 u24 24),Z556⟩,⟨Z1343,Z4789,Z1343,Z1343⟩,⟨(R u103 Z2010 103),Z5421,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u126 Z2778 126),(R (R Z6933 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u103 Z2829 103),(R Z6958 u64 64),(R u65 Z25 65)⟩,⟨Z599,Z3847,(R (R Z7684 u24 24) u64 64),Z599⟩,⟨(R Z1384 u28 28),Z4829,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2049,Z5469,Z2049,Z2049⟩⟩,⟨⟨Z166,Z3041,(R (R Z7300 u16 16) u80 80),Z166⟩,⟨Z959,(R Z4132 u14 14),Z959,Z959⟩,⟨(R u93 Z1527 93),Z4973,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2225,Z5719,Z2225,Z2225⟩⟩,⟨⟨Z303,Z3388,(R (R Z7446 u16 16) u80 80),Z303⟩,⟨Z1101,Z4278,Z1101,Z1101⟩,⟨(R u106 Z1753 106),(R Z5110 u14 14),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z6327 u16 16) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z491,Z3617,Z7522,Z491⟩,⟨Z1233,Z4604,Z1233,Z1233⟩,⟨Z1865,Z5271,Z1865,Z1865⟩,⟨(R u60 Z2646 60),(R Z6817 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2870,(R (R Z7073 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z3978 u14 14),Z7736,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1408,Z4864,Z1408,Z1408⟩,⟨Z2068,Z5533,Z2068,Z2068⟩⟩,⟨⟨Z190,(R u126 Z3195 126),(R Z7382 u64 64),Z190⟩,⟨Z988,(R Z4155 u14 14),Z988,Z988⟩,⟨(R u29 Z1567 29),Z5007,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u60 Z2259 60),(R (R Z5970 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R u103 Z336 103),Z3434,(R (R Z7464 u16 16) u80 80),(R u103 Z336 103)⟩,⟨Z1132,Z4354,Z1132,Z1132⟩,⟨(R u103 Z1808 103),(R Z5139 u14 14),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2517 113),Z6426,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z516,Z3652,(R Z7569 u24 24),Z516⟩,⟨Z1249,Z4738,Z1249,Z1249⟩,⟨Z1935,Z5329,Z1935,Z1935⟩,⟨Z2705,Z6839,Z2705,Z2705⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2887,(R Z7111 u24 24),(R u1 Z89 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4030,(R Z7781 u64 64),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1461 u124 124),(R Z4916 u14 14),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u106 Z2164 106),Z5594,(R u106 Z2164 106),(R u106 Z2164 106)⟩⟩,⟨⟨Z251,(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R Z7413 u16 16) u80 80),Z251⟩,⟨Z1023,Z4194,Z1023,Z1023⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z5061 u14 14),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2297 45),Z6070,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3500,(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z378 u16 16) u24 24)⟩,⟨Z1164,Z4450,Z1164,Z1164⟩,⟨Z1830,Z5199,Z1830,Z1830⟩,⟨(R u113 Z2552 113),(R Z6650 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z541,Z3733,(R (R Z7638 u24 24) u28 28),Z541⟩,⟨Z1307,(R Z4763 u14 14),Z1307,Z1307⟩,⟨Z1963,Z5369,Z1963,Z1963⟩,⟨(R u126 Z2762 126),(R Z6868 u64 64),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u60 Z2961 60),(R Z7204 u28 28),(R u65 Z127 65)⟩,⟨Z908,Z4077,Z7833,Z908⟩,⟨(R u29 Z1483 29),Z4943,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2191,Z5657,Z2191,Z2191⟩⟩,⟨⟨Z286,Z3327,(R (R (R Z7430 u16 16) u24 24) u80 80),Z286⟩,⟨Z1039,Z4230,Z1039,Z1039⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5084 u14 14),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2383 45),Z6270,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z404 u80 80),Z3566,(R Z7505 u24 24),(R Z404 u80 80)⟩,⟨Z1184,Z4531,Z1184,Z1184⟩,⟨Z1849,Z5236,Z1849,Z1849⟩,⟨(R u113 Z2602 113),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z560,Z3799,(R Z7657 u24 24),Z560⟩,⟨Z1348,Z4795,Z1348,Z1348⟩,⟨(R u103 Z2019 103),Z5427,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2791,(R (R Z6937 u16 16) u80 80),Z2791,Z2791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u127 (R u103 Z2833 103) 127),(R Z6974 u24 24),(R u65 Z29 65)⟩,⟨Z606,Z3858,(R (R Z7696 u28 28) u64 64),Z606⟩,⟨Z1390,Z4839,Z1390,Z1390⟩,⟨(R Z2053 u39 39),Z5494,(R Z2053 u39 39),(R Z2053 u39 39)⟩⟩,⟨⟨Z174,Z3045,(R (R Z7304 u16 16) u80 80),Z174⟩,⟨Z968,(R Z4139 u14 14),Z968,Z968⟩,⟨(R u93 Z1531 93),Z4980,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2235,Z5739,Z2235,Z2235⟩⟩,⟨⟨Z314,Z3397,(R (R Z7451 u16 16) u80 80),Z314⟩,⟨Z1113,Z4296,Z1113,Z1113⟩,⟨Z1761,(R Z5117 u14 14),Z1761,Z1761⟩,⟨(R u49 Z2499 49),(R (R Z6335 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z497,Z3632,Z7529,Z497⟩,⟨Z1237,Z4673,Z1237,Z1237⟩,⟨Z1869,Z5280,Z1869,Z1869⟩,⟨Z2660,(R Z6821 u24 24),Z2660,Z2660⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2874,(R (R Z7077 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z3983,Z7743,(R (R Z720 u80 80) u110 110)⟩,⟨Z1412,Z4890,Z1412,Z1412⟩,⟨Z2072,Z5545,Z2072,Z2072⟩⟩,⟨⟨Z194,(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (R Z7401 u16 16) u80 80),Z194⟩,⟨Z999,(R Z4167 u14 14),Z999,Z999⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5016,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R Z2264 u42 42),(R Z5986 u28 28),(R Z2264 u42 42),(R Z2264 u42 42)⟩⟩,⟨⟨Z343,Z3462,(R (R Z7469 u16 16) u80 80),Z343⟩,⟨Z1137,Z4379,Z1137,Z1137⟩,⟨Z1818,(R Z5148 u14 14),Z1818,Z1818⟩,⟨(R u49 Z2523 49),(R Z6462 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z521,Z3672,(R (R Z7577 u24 24) u64 64),Z521⟩,⟨Z1253,Z4745,Z1253,Z1253⟩,⟨Z1943,Z5335,Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z6843,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2892,Z7153,(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4035,(R Z7796 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1465 u124 124),Z4924,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u106 Z2171 106),Z5603,(R u106 Z2171 106),(R u106 Z2171 106)⟩⟩,⟨⟨Z263,(R u127 (R u126 Z3294 126) 127),(R (R Z7417 u16 16) u80 80),Z263⟩,⟨Z1027,Z4202,Z1027,Z1027⟩,⟨Z1643,(R Z5067 u14 14),Z1643,Z1643⟩,⟨(R u45 Z2301 45),Z6114,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z383,Z3508,(R Z7490 u28 28),Z383⟩,⟨(R Z1170 u24 24),Z4479,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1834,Z5211,Z1834,Z1834⟩,⟨(R u113 Z2556 113),(R Z6699 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z545,Z3759,(R Z7643 u24 24),Z545⟩,⟨(R Z1328 u28 28),Z4772,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z1972 u110 110),Z5378,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z2769 126),Z6875,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨Z139,(R u126 (R u106 Z2989 106) 126),(R Z7241 u28 28),Z139⟩,⟨Z926,Z4084,(R Z7842 u64 64),Z926⟩,⟨(R u93 Z1487 93),Z4952,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2199,Z5667,Z2199,Z2199⟩⟩,⟨⟨Z290,Z3337,(R (R (R Z7434 u16 16) u28 28) u80 80),Z290⟩,⟨(R u29 Z1044 29),Z4234,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5091 u14 14),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2446,(R (R (R Z6301 u16 16) u24 24) u80 80),Z2446,Z2446⟩⟩,⟨⟨(R u65 Z434 65),Z3577,(R Z7509 u24 24),(R u65 Z434 65)⟩,⟨Z1193,Z4537,Z1193,Z1193⟩,⟨Z1853,Z5243,Z1853,Z1853⟩,⟨(R u113 Z2612 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z564,Z3813,(R Z7661 u24 24),Z564⟩,⟨Z1355,Z4804,Z1355,Z1355⟩,⟨(R (R u103 Z2027 103) u111 111),Z5438,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R (R Z2812 u39 39) u63 63),(R (R Z6941 u16 16) u80 80),(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40897 ok40897)
