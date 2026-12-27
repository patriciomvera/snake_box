import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def s42520 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8389566573) (lf 7305658325498614562824) (lf 57349)) (node (lf 12282355879) (lf 1080950779504255006) (lf 12282355879) (lf 12282355879)) (node (lf 4094074925) (lf 7896125284738862252062) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 1135023662652096590) (lf 15101304989) (lf 15101304989))) (node (node (lf 598025) (lf 3260709) (lf 1098992667683880972) (lf 598025)) (node (lf 130304007577771) (lf 1008911876090232867) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412634141899923931268) (lf 1135001672419491884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 114358604750860) (lf 16443613413) (lf 16443613413))) (node (node (lf 82814444134824463330082835) (lf 3490125) (lf 1098992668220751892) (lf 82814444134824463330082835)) (node (lf 12953460911) (lf 6420178592157042720796) (lf 12953460911) (lf 12953460911)) (node (lf 130305886871693) (lf 7822239241346715402292) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824881924623630630956) (lf 747687708499165220) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10478164980977407000588) (lf 3391869) (lf 1107999869354557488) (lf 10478164980977407000588)) (node (lf 65424633159703) (lf 1008892084881047580) (lf 65424633159703) (lf 65424633159703)) (node (lf 65427317907479) (lf 8265105215404137693238) (lf 65427317907479) (lf 65427317907479)) (node (lf 1085498367919390896) (lf 138002669535300) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1335443) (lf 8389533761) (lf 8707745983091911983112) (lf 1335443)) (node (lf 15637815463) (lf 1080971124496269356) (lf 15637815463) (lf 15637815463)) (node (lf 16980091037) (lf 8855446048566051340318) (lf 16980091037) (lf 16980091037)) (node (lf 778319) (lf 9298240000213807661152) (lf 778319) (lf 778319))) (node (node (lf 5167489035) (lf 3506479) (lf 936838891976294414) (lf 5167489035)) (node (lf 8707709976289488437388) (lf 963880284506996808) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646665) (lf 8264952088618760306734) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 1130504671069667342) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136283283) (lf 3424599) (lf 936857584211116054) (lf 117110136283283)) (node (lf 16308936883) (lf 8855211860285916020764) (lf 16308936883) (lf 16308936883)) (node (lf 61028197556295) (lf 8265042163909842763828) (lf 61028197556295) (lf 61028197556295)) (node (lf 130307497500845) (lf 1130511269750145062) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 86441664369572064459407374) (lf 774704902311346204) (lf 1044949475913433156) (lf 86441664369572064459407374)) (node (lf 9076653869361651925142) (lf 774706002561171486) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761493) (lf 8265060184905422045248) (lf 1761493) (lf 1761493)) (node (lf 68727329300533) (lf 127557308735592) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 11074084997) (lf 3490059) (lf 6051198665889813790732) (lf 11074084997)) (node (lf 1044931881714614408) (lf 900818892459933748) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12819292319) (lf 7822230229749414133804) (lf 12819292319) (lf 12819292319)) (node (lf 942187) (lf 792718755695558664) (lf 942187) (lf 942187))) (node (node (lf 7527046286980775231620) (lf 3277113) (lf 1107999867072856078) (lf 7527046286980775231620)) (node (lf 91277957943850287122137102) (lf 117660831105102) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128106595147913) (lf 8265006131814288850990) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621357445551784008) (lf 747682760227078164) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 47832447049751) (lf 3162467) (lf 8560118002699601379364) (lf 47832447049751)) (node (lf 64324987297813) (lf 7896017197248293535772) (lf 64324987297813) (lf 64324987297813)) (node (lf 131956429430984) (lf 8265105214304626065460) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192090799) (lf 1130512369932877872) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 303139) (lf 954852741669879836) (lf 1108013065641574504) (lf 303139)) (node (lf 12953526453) (lf 7084360459103108497438) (lf 12953526453) (lf 12953526453)) (node (lf 680011) (lf 9298167925027583557696) (lf 680011) (lf 680011)) (node (lf 139104664330421) (lf 1108015258624950299) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2617434119) (lf 3522841) (lf 936839991353720844) (lf 2617434119)) (node (lf 26941055131661) (lf 963877534855512118) (lf 26941055131661) (lf 26941055131661)) (node (lf 680003) (lf 8265006130714777223212) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 1098963530357309448) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95667109314694) (lf 3195205) (lf 7231952420594004721684) (lf 95667109314694)) (node (lf 8781505959783715651726) (lf 1008923977362178134) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13758980235) (lf 1008901980485697582) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 1130538756333289492) (lf 16040960235) (lf 16040960235))) (node (node (lf 1261038683465875464) (lf 3457393) (lf 7231952435987167510576) (lf 1261038683465875464)) (node (lf 134702322458773) (lf 8265006121918684200988) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 7896107283534492270646) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695729) (lf 114361557778459) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 15369347237) (lf 810737553727979550) (lf 15369347237) (lf 15369347237)) (node (lf 1564851) (lf 9297978755151535980574) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 9298239987019668127816) (lf 2056395) (lf 2056395)) (node (lf 1112522164304265398) (lf 8781289765007005958152) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1106053) (lf 1139548161054572732) (lf 7305703361494888349704) (lf 1106053)) (node (lf 15503646887) (lf 1135014319085289502) (lf 15503646887) (lf 15503646887)) (node (lf 8389107757) (lf 954849988058923038) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 1080987063388209230) (lf 16980353229) (lf 16980353229))) (node (node (lf 1138699) (lf 3211559) (lf 6493920524759159963662) (lf 1138699)) (node (lf 130304007577765) (lf 1080969474624847936) (lf 130304007577765) (lf 130304007577765)) (node (lf 47834058006599) (lf 9298113870836938735660) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547813) (lf 1130534357749841932) (lf 16443547813) (lf 16443547813))) (node (node (lf 12013723795) (lf 3440975) (lf 6493992586751244533782) (lf 12013723795)) (node (lf 16174686381) (lf 7895918118056491204636) (lf 16174686381) (lf 16174686381)) (node (lf 130306960662733) (lf 9297978767246163886132) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057873069) (lf 828752501791981604) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10537312397) (lf 3506557) (lf 8781532985775163473976) (lf 10537312397)) (node (lf 93696104703966975552176150) (lf 8265096193911231774748) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104422856248672278) (lf 9298167919530025418806) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13651122103080490516530) (lf 1130534361507938372) (lf 13651122103080490516530) (lf 13651122103080490516530)))) (node (node (node (lf 872488965) (lf 3195139) (lf 8781541966586139164680) (lf 872488965)) (node (lf 12416589989) (lf 900827139535339566) (lf 12416589989) (lf 12416589989)) (node (lf 4362592287) (lf 7084333445201925619756) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 137998775836694) (lf 14967038111) (lf 14967038111))) (node (node (lf 5167751181) (lf 3391797) (lf 8707655914397899292686) (lf 5167751181)) (node (lf 61026184060971) (lf 1080973874818842696) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729259970569) (lf 7379517380278345973806) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 1130512367651176462) (lf 16577847527) (lf 16577847527))) (node (node (lf 954848892909928580) (lf 3391835) (lf 1107999867609726998) (lf 954848892909928580)) (node (lf 8929043885775664726162) (lf 7379481341585722294300) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322920488879339946054) (lf 7896125296833490157620) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8855504637150434525356) (lf 138002669289510) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12819095695) (lf 810733699330375708) (lf 1107999870696734788) (lf 12819095695)) (node (lf 1515577) (lf 8855211861385427648542) (lf 1515577) (lf 1515577)) (node (lf 15101239497) (lf 963875879145553984) (lf 15101239497) (lf 15101239497)) (node (lf 13724904574675183108148) (lf 138004548681836) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 13221601413) (lf 3440913) (lf 7305577262904345001996) (lf 13221601413)) (node (lf 1400875) (lf 1008905283517022260) (lf 1400875) (lf 1400875)) (node (lf 4362592305) (lf 9297969755648862617644) (lf 4362592305) (lf 4362592305)) (node (lf 1990885) (lf 882780298318929928) (lf 1990885) (lf 1990885))) (node (node (lf 5301723147) (lf 3473723) (lf 9002686729286012026900) (lf 5301723147)) (node (lf 97318524477583) (lf 138546787237955) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638012101) (lf 7896107279136445759534) (lf 15638012101) (lf 15638012101)) (node (lf 1908967) (lf 1130500273425743892) (lf 1908967) (lf 1908967))) (node (node (lf 118208171532423) (lf 3178857) (lf 1044949473765949476) (lf 118208171532423)) (node (lf 93091568007182266614972436) (lf 7084369465202851627036) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 7718232147) (lf 9298167918430513791028) (lf 7718232147) (lf 7718232147)) (node (lf 1080995317913796782) (lf 1130531061630828592) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1368227) (lf 963856087936163868) (lf 1108019662711341172) (lf 1368227)) (node (lf 499763) (lf 7896017198347805163550) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 9298077857433082495048) (lf 1827037) (lf 1827037)) (node (lf 7986896983) (lf 1130538762775740532) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 10134560903) (lf 3473693) (lf 936845488911941644) (lf 10134560903)) (node (lf 26941055082509) (lf 1080971125167358006) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728707) (lf 7822320301741961707564) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 666609712476880908) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739465) (lf 3162439) (lf 8707691946493453205524) (lf 1006739465)) (node (lf 35737416622125) (lf 1135024766928781398) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551661581) (lf 8855392014166615818286) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 828747553654112278) (lf 16040943787) (lf 16040943787))) (node (node (lf 153935386148872) (lf 3195253) (lf 8707691961886615994416) (lf 153935386148872)) (node (lf 9002839869819446395028) (lf 900805692616146972) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308434414017740820) (lf 7822338321638029361206) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507192107241) (lf 1071957873766367259) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99517413499013) (lf 864780749256523806) (lf 99517413499013) (lf 99517413499013)) (node (lf 1466539) (lf 7822284265248361283614) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 1135019264605536332) (lf 6510321749) (lf 6510321749)) (node (lf 2023657) (lf 7305577260705321746440) (lf 2023657) (lf 2023657))))) (node (node (node (node (lf 1597573) (lf 1720439936224313406) (lf 9002803816279254106120) (lf 1597573)) (node (lf 127005338427527) (lf 900814494413422636) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953559213) (lf 1134993975838097438) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 8855401042256591503444) (lf 1826911) (lf 1826911))) (node (node (lf 9597722763) (lf 3375405) (lf 6493929531958414721038) (lf 9597722763)) (node (lf 130304812884133) (lf 1135012670153392192) (lf 130304812884133) (lf 130304812884133)) (node (lf 127008023060679) (lf 8855446056262632734764) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 1130484879860072462) (lf 7986815079) (lf 7986815079))) (node (node (lf 1220629) (lf 3375445) (lf 6789194535126662774806) (lf 1220629)) (node (lf 1466419) (lf 6641602571436743295004) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 7822284277342989189172) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091621) (lf 1130512369127571492) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14832345229) (lf 3408255) (lf 1044949475108126776) (lf 14832345229)) (node (lf 101717107859607) (lf 8855401011470265925660) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134423) (lf 7822320312737077985344) (lf 14430134423) (lf 14430134423)) (node (lf 16577880275) (lf 114362498113606) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1409392645) (lf 3326211) (lf 1098992667415445512) (lf 1409392645)) (node (lf 15637880997) (lf 1008901980485607470) (lf 15637880997) (lf 15637880997)) (node (lf 516151) (lf 7895990184446622285868) (lf 516151) (lf 516151)) (node (lf 1843423) (lf 698134917183275016) (lf 1843423) (lf 1843423))) (node (node (lf 95118293049477) (lf 3522869) (lf 8707691943194918322190) (lf 95118293049477)) (node (lf 25841409253391) (lf 963882476215304259) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614661) (lf 8264961095818015064110) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 1130531059349127182) (lf 16577781927) (lf 16577781927))) (node (node (lf 1237015) (lf 3318163) (lf 6789194542823244169252) (lf 1237015)) (node (lf 64325255864371) (lf 8264925057125391384604) (lf 64325255864371) (lf 64325255864371)) (node (lf 12322920488879339913230) (lf 963869282075787316) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1957999) (lf 1130537658029604902) (lf 1957999) (lf 1957999))) (node (node (lf 15100797085) (lf 864776894858919964) (lf 1062963874557165638) (lf 15100797085)) (node (lf 4362543157) (lf 7527055295275178770462) (lf 4362543157) (lf 4362543157)) (node (lf 123159665344712) (lf 7896161332227578953792) (lf 123159665344712) (lf 123159665344712)) (node (lf 16443662517) (lf 135253890130038) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1105927) (lf 3358995) (lf 8781316788803793485836) (lf 1105927)) (node (lf 11745468587) (lf 1080971125033140276) (lf 11745468587) (lf 11745468587)) (node (lf 12953575601) (lf 7896026213243641315372) (lf 12953575601) (lf 12953575601)) (node (lf 1990887) (lf 1130512367248523272) (lf 1990887) (lf 1990887))) (node (node (lf 5301854223) (lf 3375425) (lf 7305658332095684329492) (lf 5301854223)) (node (lf 131403384971431) (lf 1008922871206674499) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027399305) (lf 918829986730311726) (lf 14027399305) (lf 14027399305)) (node (lf 16175145189) (lf 882790749048438804) (lf 16175145189) (lf 16175145189))) (node (node (lf 963870386419851410) (lf 3309929) (lf 1107999868549251108) (lf 963870386419851410)) (node (lf 99517816152213) (lf 7896026204447548293148) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 7822284278442500816950) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 1130534360165761072) (lf 1974385) (lf 1974385))) (node (node (lf 29140078338053) (lf 1008913529384468508) (lf 29140078338053) (lf 29140078338053)) (node (lf 417835) (lf 7084369466302363254814) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 8265096218100487585864) (lf 1810587) (lf 1810587)) (node (lf 7986667575) (lf 7305541231908302716936) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11208351879) (lf 3408159) (lf 8707691942095406694412) (lf 11208351879)) (node (lf 59926403915789) (lf 918839888039215168) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926681115943860034904130) (lf 7822338316140471222316) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693605) (lf 1130494775330652172) (lf 7315693605) (lf 7315693605))) (node (node (lf 1225005487863463944) (lf 3375433) (lf 9076680871163843870740) (lf 1225005487863463944)) (node (lf 7583703087) (lf 1080987068958376032) (lf 7583703087) (lf 7583703087)) (node (lf 12249124504285601153036) (lf 9298122879135705120814) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68726792478765) (lf 1130512368188047382) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 221203) (lf 3252619) (lf 7305793455477668479024) (lf 221203)) (node (lf 31339772796967) (lf 8855337961075482624028) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295916693) (lf 9298077847537477845046) (lf 14295916693) (lf 14295916693)) (node (lf 132507192074417) (lf 1130537659237564472) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1368103) (lf 900827138461597726) (lf 1368103) (lf 1368103)) (node (lf 2056363) (lf 9298023791147809767454) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 9298113888429124780108) (lf 6241820749) (lf 6241820749)) (node (lf 16443580601) (lf 6124994647185017716744) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 1597575) (lf 925793) (lf 8560117987306438590472) (lf 1597575)) (node (lf 11208532105) (lf 954857689941966892) (lf 11208532105) (lf 11208532105)) (node (lf 12685058205) (lf 9298113863140357341214) (lf 12685058205) (lf 12685058205)) (node (lf 6510338079) (lf 9298239993616737894484) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624270987) (lf 3359023) (lf 8559964868217642598414) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 109964249645128) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 963880284776317062) (lf 7084360467899201519662) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927719) (lf 747682759824424974) (lf 7449927719) (lf 7449927719))) (node (node (lf 3556941829) (lf 3490133) (lf 8707691947592964833302) (lf 3556941829)) (node (lf 3691405331) (lf 7527046286976412385308) (lf 3691405331) (lf 3691405331)) (node (lf 8707800064226900869260) (lf 9298023803242437673012) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091565) (lf 1130537657895387172) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10551816850382935736334) (lf 3244417) (lf 1107999869891428408) (lf 10551816850382935736334)) (node (lf 135802505322663) (lf 9298239962830412316700) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430036119) (lf 9298059838636526469184) (lf 14430036119) (lf 14430036119)) (node (lf 2007157) (lf 1071965573368102982) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 6493893502061884063756) (lf 4630683653)) (node (lf 15637815433) (lf 1135014320159031342) (lf 15637815433) (lf 15637815433)) (node (lf 12953575607) (lf 6715425585324827770924) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 1130485978969063432) (lf 843877) (lf 843877))) (node (node (lf 774704907278172292) (lf 3506487) (lf 8781532962685419290638) (lf 774704907278172292)) (node (lf 61026049777679) (lf 1080976073842098252) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035271) (lf 7527136368864564609070) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621357445551800420) (lf 1130538755930636302) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 5838725143) (lf 3473761) (lf 8560081973902582349860) (lf 5838725143)) (node (lf 64325524332597) (lf 7084360458003596869660) (lf 64325524332597) (lf 64325524332597)) (node (lf 132506252353737) (lf 7896161325630509187124) (lf 132506252353737) (lf 132506252353737)) (node (lf 7449960495) (lf 1130504673351368752) (lf 7449960495) (lf 7449960495))) (node (node (lf 15033680028) (lf 918823944650850332) (lf 9076861042636729712710) (lf 15033680028)) (node (lf 12416639157) (lf 8264925058224903012382) (lf 12416639157) (lf 12416639157)) (node (lf 761883) (lf 8265105220901695832128) (lf 761883) (lf 761883)) (node (lf 16980549813) (lf 1130537662458789992) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 4764803079) (lf 3375385) (lf 6493992581253686394892) (lf 4764803079)) (node (lf 15772016811) (lf 864791188510081078) (lf 15772016811) (lf 15772016811)) (node (lf 869299194305118384) (lf 7527136367765052981292) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925315) (lf 1044920334828765192) (lf 1925315) (lf 1925315))) (node (node (lf 96217938911371) (lf 3506497) (lf 7305703368091958116372) (lf 96217938911371)) (node (lf 131403384938639) (lf 1135023665269669972) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302231115) (lf 8855355985369596788782) (lf 5302231115) (lf 5302231115)) (node (lf 16175145161) (lf 1130531059751780372) (lf 16175145161) (lf 16175145161))) (node (node (lf 1543675913) (lf 3244397) (lf 936857585284857894) (lf 1543675913)) (node (lf 134702591025317) (lf 7379562406379015110684) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158341) (lf 9298023804341949300790) (lf 64327135158341) (lf 64327135158341)) (node (lf 7584211049) (lf 882806686598234139) (lf 7584211049) (lf 7584211049))) (node (node (lf 10773348923200854310916) (lf 1134996726765027356) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1548467) (lf 7822239229252087496734) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 8855401035659521736776) (lf 1826971) (lf 1826971)) (node (lf 16577781975) (lf 7231763262812585050120) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13356032135) (lf 3522847) (lf 936857583540027404) (lf 13356032135)) (node (lf 90673421238059478307651596) (lf 954868679756505152) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 97926681115943859833552900) (lf 9298077842039919706156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 882782497342185484) (lf 15906709733) (lf 15906709733))) (node (node (lf 149536802701320) (lf 3375437) (lf 9002902902068126203924) (lf 149536802701320)) (node (lf 11216124835161333678124) (lf 1135030264486920288) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 130306155323595) (lf 7084369478396991160372) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722466349) (lf 1130533258909286422) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1269907) (lf 3449251) (lf 8560181059691454447664) (lf 1269907)) (node (lf 65424767508503) (lf 8265060165114212745244) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443416725) (lf 1135007169977630774) (lf 16443416725) (lf 16443416725)) (node (lf 132507057660081) (lf 891820488761327684) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10847144912193109418018) (lf 954849988058832926) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4362575925) (lf 8265042151815214858270) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 8855446073854818779212) (lf 6241755165) (lf 6241755165)) (node (lf 2072827) (lf 936831194992132104) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 286725) (lf 14020088509751603462204) (lf 936839991085285384) (lf 286725)) (node (lf 11745419399) (lf 1080971123556745246) (lf 11745419399) (lf 11745419399)) (node (lf 4094074909) (lf 8265060166213724373022) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 1008923970718318670) (lf 14832804045) (lf 14832804045))) (node (node (lf 13490004103) (lf 3309861) (lf 1107999866938638348) (lf 13490004103)) (node (lf 130303739125925) (lf 1008911880586788928) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412670170696942895236) (lf 7896161321232462676012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 114359612309516) (lf 15906676933) (lf 15906676933))) (node (node (lf 10134659219) (lf 3539277) (lf 1107999867475509268) (lf 10134659219)) (node (lf 16174686383) (lf 7084261378811794538524) (lf 16174686383) (lf 16174686383)) (node (lf 121510062301381) (lf 7896026217641687826484) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016382146554406048989228) (lf 792723697592205339) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10478164998020038606868) (lf 3416479) (lf 9076861030542101807152) (lf 10478164998020038606868)) (node (lf 93694038668630720082395158) (lf 1080949679992717340) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 8855401025763917086774) (lf 65426780905495) (lf 65426780905495)) (node (lf 1085498367650955440) (lf 1130531062973005892) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1597587) (lf 1729450434148171840) (lf 9002893888271801679880) (lf 1597587)) (node (lf 12416508041) (lf 1135001675037114412) (lf 12416508041) (lf 12416508041)) (node (lf 1564735) (lf 9298167906335885885470) (lf 1564735) (lf 1564735)) (node (lf 6375989279) (lf 137997836312584) (lf 6375989279) (lf 6375989279))) (node (node (lf 3020005381) (lf 3522863) (lf 936839991487938574) (lf 3020005381)) (node (lf 1433647) (lf 1008916274136809507) (lf 1433647) (lf 1433647)) (node (lf 57729259987013) (lf 8855247898978539700270) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 882790748645785614) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339626117) (lf 3490135) (lf 1044949472826425366) (lf 99516339626117)) (node (lf 12282388627) (lf 9297933718055750565916) (lf 12282388627) (lf 12282388627)) (node (lf 43435743043599) (lf 8855337974269622157364) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127393965) (lf 891803996086911014) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671546511) (lf 878296495806578716) (lf 1062963874422947908) (lf 10671546511)) (node (lf 9076626847213796245654) (lf 7822194193255813709854) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101255881) (lf 8855355995265201438784) (lf 15101255881) (lf 15101255881)) (node (lf 68727329169461) (lf 138004280246376) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13221568645) (lf 3162383) (lf 6493920523659648335884) (lf 13221568645)) (node (lf 1044936279761125512) (lf 918833285130903604) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12819226783) (lf 7896017206044386557996) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 1130500272620437512) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 918828892453707908) (lf 3359035) (lf 8781695092272004923406) (lf 918828892453707908)) (node (lf 91277957943849737030778894) (lf 123151745400899) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027399365) (lf 8855301942174068244526) (lf 14027399365) (lf 14027399365)) (node (lf 16175145191) (lf 1130494775867523092) (lf 16175145191) (lf 16175145191))) (node (node (lf 100615985488019) (lf 3195235) (lf 8707691955289546227748) (lf 100615985488019)) (node (lf 93089501971846011145191444) (lf 8264952078723155656732) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1080987069898653896) (lf 8855401024664405458996) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192058031) (lf 114361021718576) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 319523) (lf 954848888547205148) (lf 1071986467645800556) (lf 319523)) (node (lf 12953526453) (lf 7379508364282998194206) (lf 12953526453) (lf 12953526453)) (node (lf 679963) (lf 9298239982621621616704) (lf 679963) (lf 679963)) (node (lf 134705544077493) (lf 1108015261108060268) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4764917767) (lf 3375389) (lf 6789194529629104635916) (lf 4764917767)) (node (lf 59926672416811) (lf 1008906383028650038) (lf 59926672416811) (lf 59926672416811)) (node (lf 1614019) (lf 8855301941074556616748) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1130537656016338952) (lf 1876069) (lf 1876069))) (node (node (lf 95668115988618) (lf 3260741) (lf 7305739396888977145876) (lf 95668115988618)) (node (lf 8781505959783715618958) (lf 1080981565829988419) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1053954476615417994) (lf 1080959575597367342) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726091) (lf 738675561106538518) (lf 15906726091) (lf 15906726091))) (node (node (lf 153933104447496) (lf 3482023) (lf 7305739412282139934768) (lf 153933104447496)) (node (lf 6936804533563976614036) (lf 8855301932278463594524) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509879364) (lf 8265042165009354391606) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7584194609) (lf 138002669436984) (lf 7584194609) (lf 7584194609))) (node (node (lf 12148056197) (lf 810734798842003486) (lf 12148056197) (lf 12148056197)) (node (lf 1564843) (lf 7379562407478526738462) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 963882476215320652) (lf 1663131) (lf 1663131)) (node (lf 16577896681) (lf 5534689829625983565832) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 1138821) (lf 1139548160517701820) (lf 936845488643506184) (lf 1138821)) (node (lf 15503515783) (lf 878297596391964716) (lf 15503515783) (lf 15503515783)) (node (lf 8389107741) (lf 963857187447881758) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 1135030259721961550) (lf 14832738461) (lf 14832738461))) (node (node (lf 1006739467) (lf 3260711) (lf 936830095883141134) (lf 1006739467)) (node (lf 103915728511117) (lf 1080969471201927232) (lf 103915728511117) (lf 103915728511117)) (node (lf 47833655336967) (lf 8265105209906579554348) (lf 47833655336967) (lf 47833655336967)) (node (lf 15369543845) (lf 1130537656284774412) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161207443) (lf 3457359) (lf 936838892513165334) (lf 14161207443)) (node (lf 132504104607917) (lf 8264852999531353325596) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510062301325) (lf 7379562419573154644020) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127639757) (lf 1130504672546062372) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12684861589) (lf 3539325) (lf 9076680890955053170744) (lf 12684861589)) (node (lf 93696104730989123407757334) (lf 8855392004271011168284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104419007622332438) (lf 9298239977124063477814) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577896691) (lf 1130537660042870852) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1044949471886901256) (lf 1409359877)) (node (lf 11879620745) (lf 107214061289518) (lf 11879620745) (lf 11879620745)) (node (lf 532543) (lf 7379481350381815316524) (lf 532543) (lf 532543)) (node (lf 123160269340830) (lf 137999849668635) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 42334217805837) (lf 3424565) (lf 8781442890692871716878) (lf 42334217805837)) (node (lf 26941189316623) (lf 1135017070347386952) (lf 26941189316623) (lf 26941189316623)) (node (lf 1477220814650114056) (lf 7527091332868290822190) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040911047) (lf 114359612325902) (lf 16040911047) (lf 16040911047))) (node (node (lf 954862087519248530) (lf 3440987) (lf 9076861016248450646038) (lf 954862087519248530)) (node (lf 1482805) (lf 7527055294175667142684) (lf 1482805) (lf 1482805)) (node (lf 12322848423038629232654) (lf 8265060178308352278580) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9298240007368015970476) (lf 1130531060959739942) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14966579343) (lf 819744752848519196) (lf 9076843027138708570180) (lf 14966579343)) (node (lf 35737953558581) (lf 9297933719155262193694) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843413) (lf 1008911876090347584) (lf 1843413) (lf 1843413)) (node (lf 13724936101521842143284) (lf 130855843618926) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 11074183301) (lf 3457297) (lf 936830095748923404) (lf 11074183301)) (node (lf 3154485291) (lf 1008905279020490804) (lf 3154485291) (lf 3154485291)) (node (lf 4362543153) (lf 7084369473998944649260) (lf 4362543153) (lf 4362543153)) (node (lf 1876163) (lf 882790748243132424) (lf 1876163) (lf 1876163))) (node (node (lf 3154239495) (lf 3506491) (lf 9076473705580984451092) (lf 3154239495)) (node (lf 131403519221927) (lf 138551552344142) (lf 131403519221927) (lf 131403519221927)) (node (lf 13490495625) (lf 8265042160611307880494) (lf 13490495625) (lf 13490495625)) (node (lf 15638257865) (lf 828743699054944276) (lf 15638257865) (lf 15638257865))) (node (node (lf 118209782210711) (lf 3211625) (lf 1062963872275464228) (lf 118209782210711)) (node (lf 93091568025196665124454420) (lf 7379517370382741323804) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16309199059) (lf 9298239976024551850036) (lf 16309199059) (lf 16309199059)) (node (lf 131957436268718) (lf 1130533260654116912) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1400995) (lf 1008892084880695324) (lf 9076861061328427384936) (lf 1400995)) (node (lf 499755) (lf 8264952079822667284510) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 1008916274136858696) (lf 1810643) (lf 1810643)) (node (lf 7986896951) (lf 5460866824533992112136) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 11208302727) (lf 3490077) (lf 8560081960708442816524) (lf 11208302727)) (node (lf 59926672416805) (lf 1135007172595253302) (lf 59926672416805) (lf 59926672416805)) (node (lf 1613893) (lf 8265042159511796252716) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 698139315498287116) (lf 7047258149) (lf 7047258149))) (node (node (lf 3288457229) (lf 3211591) (lf 7305793440084505690132) (lf 3288457229)) (node (lf 3288719405) (lf 1080987063388209187) (lf 3288719405) (lf 3288719405)) (node (lf 12249124504285601153092) (lf 9298113871936450363438) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9224444023324234301610) (lf 1130504671606538262) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1269787) (lf 3277173) (lf 8781478938181588418608) (lf 1269787)) (node (lf 9002857884217955877012) (lf 7822320292945868685340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726246480931749908) (lf 7896125297933001785398) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107217) (lf 1130534360702631992) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 125906229502117) (lf 864777994370547742) (lf 125906229502117) (lf 125906229502117)) (node (lf 1466523) (lf 7896071241543333707806) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 7896161338824648720460) (lf 6510321741) (lf 6510321741)) (node (lf 16577798329) (lf 936830095480487944) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 1138823) (lf 1024113) (lf 7231952413996934955016) (lf 1138823)) (node (lf 8486322024707295297670) (lf 900827139401121836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559197) (lf 7896161313535881281566) (lf 12953559197) (lf 12953559197)) (node (lf 6510338135) (lf 9298122900026426048596) (lf 6510338135) (lf 6510338135))) (node (node (lf 11476770955) (lf 3391789) (lf 6789077437138304417806) (lf 11476770955)) (node (lf 130303739076749) (lf 1135012667535679552) (lf 130303739076749) (lf 130303739076749)) (node (lf 127007083520135) (lf 9298167914032467279916) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047274567) (lf 698140415144149006) (lf 7047274567) (lf 7047274567))) (node (node (lf 5704425491) (lf 3391829) (lf 936845489583030294) (lf 5704425491)) (node (lf 3691421747) (lf 6715389547731715719196) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 7896071253637961613364) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823949) (lf 114360215437339) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 8117414155484147122316) (lf 3441023) (lf 1062963873617641528) (lf 8117414155484147122316)) (node (lf 100617327796375) (lf 9298122869240100470812) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967038151) (lf 7896107289032050409536) (lf 14967038151) (lf 14967038151)) (node (lf 16577880243) (lf 138002669551686) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 1107999866670202888) (lf 2483134469)) (node (lf 15637717129) (lf 1008913530592428078) (lf 15637717129) (lf 15637717129)) (node (lf 4228243487) (lf 8264925065921484406828) (lf 4228243487) (lf 4228243487)) (node (lf 1843421) (lf 1130480481410842632) (lf 1843421) (lf 1843421))) (node (node (lf 112710479093893) (lf 3359031) (lf 8781478919489890746382) (lf 112710479093893)) (node (lf 61026049810471) (lf 1008918477656555596) (lf 61026049810471) (lf 61026049810471)) (node (lf 13490512069) (lf 8855256906177794457646) (lf 13490512069) (lf 13490512069)) (node (lf 15503777959) (lf 1071941932995690510) (lf 15503777959) (lf 15503777959))) (node (node (lf 3691175955) (lf 3375457) (lf 7231916400593078714404) (lf 3691175955)) (node (lf 29140480991253) (lf 8855220867485170778140) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556937) (lf 1008905279020580916) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211023) (lf 1130538757541249062) (lf 7584211023) (lf 7584211023))) (node (node (lf 15101075615) (lf 878307490923020316) (lf 1071971073811923014) (lf 15101075615)) (node (lf 1405158271937331252) (lf 783713201815928862) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 778333) (lf 8265096213702441074752) (lf 778333) (lf 778333)) (node (lf 134706483601589) (lf 138005219770486) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1006706695) (lf 3391763) (lf 9002677717688710758412) (lf 1006706695)) (node (lf 11611234443) (lf 1135006073083625524) (lf 11611234443) (lf 11611234443)) (node (lf 12953559225) (lf 8264961094718503436332) (lf 12953559225) (lf 12953559225)) (node (lf 1892547) (lf 114358336315400) (lf 1892547) (lf 1892547))) (node (node (lf 5301985295) (lf 3408193) (lf 936839991890591764) (lf 5301985295)) (node (lf 131403384971407) (lf 1008922877850550356) (lf 131403384971407) (lf 131403384971407)) (node (lf 15638012041) (lf 7822338317239982850094) (lf 15638012041) (lf 15638012041)) (node (lf 1908965) (lf 1130511268542185492) (lf 1908965) (lf 1908965))) (node (node (lf 963870385950048390) (lf 3342697) (lf 9076861023945032040484) (lf 963870385950048390)) (node (lf 134702322573477) (lf 8264961085922410414108) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309182611) (lf 7896071254737473241142) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946281) (lf 1098975073886666779) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 55528894341157) (lf 1080953531236483100) (lf 55528894341157) (lf 55528894341157)) (node (lf 352283) (lf 7379517371482252951582) (lf 352283) (lf 352283)) (node (lf 1827027) (lf 8855392028460266979400) (lf 1827027) (lf 1827027)) (node (lf 13798700558169410289718) (lf 936825697433911304) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13355835527) (lf 3440927) (lf 8781478918390379118604) (lf 13355835527)) (node (lf 90671650296583557193433100) (lf 918839882200670272) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 97926090784102505085681668) (lf 7896125292435443646508) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 1130500272888872972) (lf 7852564549) (lf 7852564549))) (node (node (lf 149534520999944) (lf 3408201) (lf 936857584076898324) (lf 149534520999944)) (node (lf 4362477613) (lf 1135030259721961507) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939107644646129676) (lf 8855446057362144362542) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 59930564993069) (lf 114359612391446) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 221195) (lf 3277175) (lf 936856486444302384) (lf 221195)) (node (lf 65424767508531) (lf 9298059818845317169180) (lf 65424767508531) (lf 65424767508531)) (node (lf 14832803989) (lf 963870381587415094) (lf 14832803989) (lf 14832803989)) (node (lf 132507191877809) (lf 1107986673805738040) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 30239724199943) (lf 918821190502998046) (lf 30239724199943) (lf 30239724199943)) (node (lf 2056347) (lf 7527172388865490616350) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 8265105227498765598796) (lf 8389369941) (lf 8389369941)) (node (lf 2007225) (lf 6789077433839769534472) (lf 2007225) (lf 2007225))))) (node (node (node (node (lf 1204363) (lf 925761) (lf 8781478916191355863048) (lf 1204363)) (node (lf 15637733541) (lf 1008900885470511148) (lf 15637733541) (lf 15637733541)) (node (lf 16980091061) (lf 8265105202209998159902) (lf 16980091061) (lf 16980091061)) (node (lf 6376054863) (lf 8855446079352376918102) (lf 6376054863) (lf 6376054863))) (node (node (lf 7453250302387237781643) (lf 3408175) (lf 8781325797102559870990) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 954873083104755784) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1035937878814244998) (lf 7379508373079091216430) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798663) (lf 1130494775464869902) (lf 7986798663) (lf 7986798663))) (node (node (lf 5704687637) (lf 3539285) (lf 9076626829067826954262) (lf 5704687637)) (node (lf 7717969971) (lf 7822194192156302082076) (lf 7717969971) (lf 7717969971)) (node (lf 8707854109071898132620) (lf 7527172400960118521908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057627309) (lf 1130500274633703462) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10551960965571011592206) (lf 734173611149213724) (lf 9076861034940148318264) (lf 10551960965571011592206)) (node (lf 135801968320663) (lf 6420241643651337650206) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577650839) (lf 918839882334961728) (lf 16577650839) (lf 16577650839)) (node (lf 68727329415253) (lf 1130534361642156102) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 6789041407241773760524) (lf 4630814725)) (node (lf 15637880969) (lf 819754099167117364) (lf 15637880969) (lf 15637880969)) (node (lf 12953575599) (lf 7084360466799689891884) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 738675560167014408) (lf 942181) (lf 942181))) (node (node (lf 918820095354028164) (lf 3522871) (lf 936857583674245134) (lf 918820095354028164)) (node (lf 91276186993368266130636814) (lf 1135019269370642508) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912455614601) (lf 864786791201767470) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282160193960349040712) (lf 698140415546802196) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5838921751) (lf 3490145) (lf 9002803831672416895012) (lf 5838921751)) (node (lf 31339638464533) (lf 7379508363183486566428) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329734856) (lf 8265096207105371308084) (lf 123159329734856) (lf 123159329734856)) (node (lf 61030076637231) (lf 882802294390292528) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 123158188507292) (lf 918820090991370268) (lf 1062977069367787624) (lf 123158188507292)) (node (lf 12953526455) (lf 8855220868584682405918) (lf 12953526455) (lf 12953526455)) (node (lf 778323) (lf 8855401031261475225664) (lf 778323) (lf 778323)) (node (lf 16443547861) (lf 1130538761970434152) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1543626759) (lf 3408153) (lf 6789140486433576091660) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 878307492667850806) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 565315) (lf 864785691690139692) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1130531058946473992) (lf 1925283) (lf 1925283))) (node (node (lf 96217938911367) (lf 3522881) (lf 936845489448812564) (lf 96217938911367)) (node (lf 7010555477762724118670) (lf 1135023662652096579) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7181279307) (lf 9298077843139431333934) (lf 7181279307) (lf 7181279307)) (node (lf 1908937) (lf 1130533258775068692) (lf 1908937) (lf 1908937))) (node (node (lf 3825393685) (lf 3309933) (lf 1062963872409681958) (lf 3825393685)) (node (lf 134702591025301) (lf 7527136358968959959068) (lf 134702591025301) (lf 134702591025301)) (node (lf 46734814781461) (lf 7527172402059630149686) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856913457) (lf 882806692436803640) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10773348927598900822020) (lf 1134992876326379548) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1548459) (lf 7896026205547059920926) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 9298122893429356281928) (lf 1728715) (lf 1728715)) (node (lf 16577781943) (lf 7305550239107557474312) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1122313) (lf 3178789) (lf 1044949472155336716) (lf 1122313)) (node (lf 90673421238057828838834188) (lf 963875884313002048) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 117111747322053) (lf 963864884029276204) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 882790748511567884) (lf 16443580645) (lf 16443580645))) (node (node (lf 1204243) (lf 3391821) (lf 1044949472692207636) (lf 1204243)) (node (lf 11879702701) (lf 1135039058432458864) (lf 11879702701) (lf 11879702701)) (node (lf 114912724082829) (lf 7379517383576880857140) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792429613) (lf 1130534358420930582) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1269899) (lf 3187075) (lf 1044949474571255856) (lf 1269899)) (node (lf 30239992635415) (lf 8855355975473992138780) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470204565) (lf 8265096208204882935862) (lf 134704470204565) (lf 134704470204565)) (node (lf 132506789224625) (lf 1130512371275055172) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10847144907794593103878) (lf 963857187447791646) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362575917) (lf 8855337962174994251806) (lf 4362575917) (lf 4362575917)) (node (lf 8389369885) (lf 9298167931624653324364) (lf 8389369885) (lf 8389369885)) (node (lf 2056435) (lf 6493992579054663139336) (lf 2056435) (lf 2056435)))))) (node (node (node (node (node (lf 548871) (lf 1139548161054703836) (lf 6789194527430081380360) (lf 548871)) (node (lf 15503581351) (lf 1134996726899245086) (lf 15503581351) (lf 15503581351)) (node (lf 8389107765) (lf 8855355976573503766558) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 1080981565829988430) (lf 16980353237) (lf 16980353237))) (node (node (lf 13490004101) (lf 3326245) (lf 9076861010750892507148) (lf 13490004101)) (node (lf 130303739125901) (lf 1008911876090257472) (lf 130303739125901) (lf 130303739125901)) (node (lf 8412670172895966150788) (lf 8265096202707324796972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 138002669076492) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013707411) (lf 3359055) (lf 9003056024455457079316) (lf 12013707411)) (node (lf 132504104607919) (lf 7379409283991684235292) (lf 132504104607919) (lf 132504104607919)) (node (lf 130306155323589) (lf 8264961099116549947444) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091627) (lf 792723704772952100) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10478164998020038606860) (lf 3441021) (lf 7305793459875714990136) (lf 10478164998020038606860)) (node (lf 93696104730989123407855654) (lf 1134992876326469660) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856248672326) (lf 9298122883533751631926) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1085497268139327664) (lf 1130533261996294212) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 936857583271591944) (lf 7158066364012550996100)) (node (lf 15637880999) (lf 1135014320024813612) (lf 15637880999) (lf 15637880999)) (node (lf 4362592311) (lf 9298239963929923944478) (lf 4362592311) (lf 4362592311)) (node (lf 778271) (lf 137998104748044) (lf 778271) (lf 778271))) (node (node (lf 3020136461) (lf 3244337) (lf 6789194530728616263694) (lf 3020136461)) (node (lf 26941189349415) (lf 1008916274136809539) (lf 26941189349415) (lf 26941189349415)) (node (lf 40136939708425) (lf 9297969756748374245422) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 1130511268139532302) (lf 15638257863) (lf 15638257863))) (node (node (lf 117110136348821) (lf 3539287) (lf 1062963871335940118) (lf 117110136348821)) (node (lf 16308953267) (lf 6641611578635998052380) (lf 16308953267) (lf 16308953267)) (node (lf 61029271330887) (lf 9298059832039456702516) (lf 61029271330887) (lf 61029271330887)) (node (lf 9298240007368016167116) (lf 1130512369261789222) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12819095703) (lf 783715955829489692) (lf 1071971073677705284) (lf 12819095703)) (node (lf 9076653869361651826838) (lf 7895981169550786134046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843415) (lf 9298077853035035983936) (lf 1843415) (lf 1843415)) (node (lf 13724936101522781798484) (lf 129756331606043) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 10000375941) (lf 3375377) (lf 6789068428839538032652) (lf 10000375941)) (node (lf 1044936280432230536) (lf 954862087988478004) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 864796144030826654) (lf 8264952087519248678956) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892581) (lf 828747552714588168) (lf 1892581) (lf 1892581))) (node (node (lf 1171471) (lf 3391803) (lf 9076861011850404134926) (lf 1171471)) (node (lf 97318524510375) (lf 123158389325902) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035269) (lf 9298023799943902789678) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 792714901499109396) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 118208171532435) (lf 3309923) (lf 936856485638996004) (lf 118208171532435)) (node (lf 93091568025198314593337380) (lf 8855247889082935050268) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 9298122882434240004148) (lf 1728595) (lf 1728595)) (node (lf 131957436268774) (lf 138002669371440) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 417827) (lf 954870333855924252) (lf 1099008065410072684) (lf 417827)) (node (lf 1515701) (lf 7527082316872943042590) (lf 1515701) (lf 1515701)) (node (lf 614427) (lf 7822338331533634011208) (lf 614427) (lf 614427)) (node (lf 9298262528114529304756) (lf 1130538762238869612) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4765048839) (lf 3391773) (lf 7231916387398939181068) (lf 4765048839)) (node (lf 24741897609229) (lf 1008906378532118582) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630403) (lf 9298023798844391161900) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1130538755527983112) (lf 7315726437) (lf 7315726437))) (node (node (lf 95668115988614) (lf 3293509) (lf 936849887495389204) (lf 95668115988614)) (node (lf 8781505959233624260750) (lf 1135024764781297750) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679437) (lf 1135002771931119662) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 1130494776001740822) (lf 15906726059) (lf 15906726059))) (node (node (lf 153935386165268) (lf 3424627) (lf 936849889374437424) (lf 153935386165268)) (node (lf 9002857885867424759972) (lf 9298023790048298139676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544200348022960848916) (lf 8855337975369133785142) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7584161841) (lf 1130531062167699512) (lf 7584161841) (lf 7584161841))) (node (node (lf 15369412773) (lf 819744752982736926) (lf 15369412773) (lf 15369412773)) (node (lf 1564827) (lf 7527136360068471586846) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 1008918473160114252) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2023669) (lf 6789068426640514777096) (lf 2023669) (lf 2023669))))) (node (node (node (node (lf 1204357) (lf 9335178535360133824700) (lf 8560081958509419560968) (lf 1204357)) (node (lf 100617059360903) (lf 810742501865848876) (lf 100617059360903) (lf 100617059360903)) (node (lf 95509714830349899516968988) (lf 1008893184392675358) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16980353181) (lf 1135039055815114830) (lf 16980353181) (lf 16980353181))) (node (node (lf 5033287691) (lf 3309863) (lf 9002677718788222386190) (lf 5033287691)) (node (lf 130304007577741) (lf 1080971125838446656) (lf 130304007577741) (lf 130304007577741)) (node (lf 98531217785703672605851654) (lf 8855401020266358947884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1130538755796418572) (lf 1892455) (lf 1892455))) (node (node (lf 14161436819) (lf 3490127) (lf 7305658333195195957270) (lf 14161436819)) (node (lf 16174817457) (lf 9297870667660967264284) (lf 16174817457) (lf 16174817457)) (node (lf 130306155323533) (lf 7527136372163099492404) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639725) (lf 882795697320525860) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14832345237) (lf 3359103) (lf 936857586492817464) (lf 14832345237)) (node (lf 93696104730988573316399126) (lf 9298113862040845713436) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12618104422856248573974) (lf 7527172407557188288576) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16443662547) (lf 1130538759554515012) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2483101701) (lf 3293443) (lf 1062963870396416008) (lf 2483101701)) (node (lf 15637815461) (lf 1008901980485435427) (lf 15637815461) (lf 15637815461)) (node (lf 4228309039) (lf 7527055302971760164908) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 138000520839195) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049483) (lf 3473717) (lf 936849887092736014) (lf 95118293049483)) (node (lf 61026184060967) (lf 954875282128011340) (lf 61026184060967) (lf 61026184060967)) (node (lf 12101532526851584983048) (lf 7822239238048180518958) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040911015) (lf 138002669092878) (lf 16040911015) (lf 16040911015))) (node (node (lf 954862087049461892) (lf 3473755) (lf 6494001601647080685604) (lf 954862087049461892)) (node (lf 31339638579237) (lf 783712102304301084) (lf 31339638579237) (lf 31339638579237)) (node (lf 12322920480632667160590) (lf 8855355988668131672116) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9298226494919463764140) (lf 1130533259983028262) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 8191210140077751713934) (lf 819740898585133084) (lf 9076861041537218084932) (lf 8191210140077751713934)) (node (lf 3825655861) (lf 6641611579735509680158) (lf 3825655861) (lf 3825655861)) (node (lf 1745097) (lf 1080969471202017344) (lf 1745097) (lf 1745097)) (node (lf 16980549875) (lf 138004682899566) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 13221666949) (lf 3490065) (lf 8559955859918876213260) (lf 13221666949)) (node (lf 3154468875) (lf 1008913530995081268) (lf 3154468875) (lf 3154468875)) (node (lf 11806208975238779568176) (lf 7379517379178834346028) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876131) (lf 1130511267736879112) (lf 1876131) (lf 1876131))) (node (node (lf 5301723143) (lf 3277117) (lf 6493992585651732906004) (lf 5301723143)) (node (lf 131403519221903) (lf 963886879429279828) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595131529) (lf 8855337970971087274030) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145189) (lf 828747553519894548) (lf 16175145189) (lf 16175145189))) (node (node (lf 819742003734659206) (lf 3228009) (lf 1071971071530221604) (lf 819742003734659206)) (node (lf 93091568025198314593222676) (lf 7527091322972686172188) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14295916691) (lf 7379562420672666271798) (lf 14295916691) (lf 14295916691)) (node (lf 131957436235950) (lf 1071953475719790619) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1466531) (lf 1008895937198424092) (lf 9076870070726705397868) (lf 1466531)) (node (lf 516147) (lf 8855247890182446678046) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 1080973869248528456) (lf 1810635) (lf 1810635)) (node (lf 7986798679) (lf 6493884492663606050824) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13355786375) (lf 3522845) (lf 7231952416195958210572) (lf 13355786375)) (node (lf 59926672416781) (lf 1135014320695902262) (lf 59926672416781) (lf 59926672416781)) (node (lf 46734412161093) (lf 8855337969871575646252) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 1130484879725854732) (lf 7852630117) (lf 7852630117))) (node (node (lf 3288457225) (lf 3293511) (lf 936856484565254164) (lf 3288457225)) (node (lf 62125695688749) (lf 1080987066810892384) (lf 62125695688749) (lf 62125695688749)) (node (lf 12249052438445024641036) (lf 8265105211006091182126) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1941613) (lf 882790749182656534) (lf 1941613) (lf 1941613))) (node (node (lf 237595) (lf 3309941) (lf 9002839867066505691184) (lf 237595)) (node (lf 9002857885867424645268) (lf 7896107269240841109532) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308438262509764628) (lf 8265060179407863906358) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507192107185) (lf 1098979471933243419) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 125906229436549) (lf 878307491057238046) (lf 125906229436549) (lf 125906229436549)) (node (lf 2056371) (lf 8265006123018195828766) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 8265096220299510841420) (lf 8389402717) (lf 8389402717)) (node (lf 2023609) (lf 8559955857719852957704) (lf 2023609) (lf 2023609))))) (node (node (node (node (lf 1204359) (lf 1024097) (lf 7305739390291907379208) (lf 1204359)) (node (lf 11879637157) (lf 918828892922937388) (lf 11879637157) (lf 11879637157)) (node (lf 16980123837) (lf 8265096195010743402526) (lf 16980123837) (lf 16980123837)) (node (lf 6510338127) (lf 8855446078252865290324) (lf 6510338127) (lf 6510338127))) (node (node (lf 13624254603) (lf 3457325) (lf 7305586271203111387150) (lf 13624254603)) (node (lf 130304812884109) (lf 1135014321366990912) (lf 130304812884109) (lf 130304812884109)) (node (lf 127008023044231) (lf 9298239971626505338924) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274535) (lf 1130485979371716622) (lf 7047274535) (lf 7047274535))) (node (node (lf 3557007381) (lf 3424597) (lf 936849887629606934) (lf 3557007381)) (node (lf 3557187603) (lf 7084324429206577840156) (lf 3557187603) (lf 3557187603)) (node (lf 8707854109071898132676) (lf 8265006135112823734324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823917) (lf 114360216412196) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1302559) (lf 3473791) (lf 1071971072872398904) (lf 1302559)) (node (lf 135801968418983) (lf 8855446047466539712540) (lf 135801968418983) (lf 135801968418983)) (node (lf 14967038103) (lf 8265042170506912530496) (lf 14967038103) (lf 14967038103)) (node (lf 16309182643) (lf 1130531063107223622) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 9003056017858387312648) (lf 4630618117)) (node (lf 12416589961) (lf 1080971124630487086) (lf 12416589961) (lf 12416589961)) (node (lf 516143) (lf 8855220876281263800364) (lf 516143) (lf 516143)) (node (lf 15101305041) (lf 1130481580922486792) (lf 15101305041) (lf 15101305041))) (node (node (lf 112711552835717) (lf 3408183) (lf 9002839848374808018958) (lf 112711552835717)) (node (lf 61026049810447) (lf 1008918473160097859) (lf 61026049810447) (lf 61026049810447)) (node (lf 110514274869385) (lf 9297978763947629002798) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 1130534357884059662) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5838659603) (lf 3408225) (lf 7305703376888051138596) (lf 5838659603)) (node (lf 64324987412517) (lf 9297942725255005323292) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178579145) (lf 1080962874132250676) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584210991) (lf 828759092217905179) (lf 7584210991) (lf 7584210991))) (node (node (lf 15101075613) (lf 900809546141335580) (lf 1098992671576195142) (lf 15101075613)) (node (lf 106115288719541) (lf 7822203200455068467230) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 8855392024062220468288) (lf 761939) (lf 761939)) (node (lf 16980549861) (lf 1130533264412213352) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1543577607) (lf 3424531) (lf 9076464693983683182604) (lf 1543577607)) (node (lf 15772000427) (lf 1135014320561684532) (lf 15772000427) (lf 15772000427)) (node (lf 12953559217) (lf 9297978762848117375020) (lf 12953559217) (lf 12953559217)) (node (lf 1892515) (lf 114359612276744) (lf 1892515) (lf 1892515))) (node (node (lf 43433863667727) (lf 3440961) (lf 6789194534027151147028) (lf 43433863667727)) (node (lf 105015105872015) (lf 1080980466318344259) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560226109437932765320) (lf 7896125293534955274286) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145161) (lf 1130512368053829652) (lf 16175145161) (lf 16175145161))) (node (node (lf 963870386419851398) (lf 3506539) (lf 936849888703348774) (lf 963870386419851398)) (node (lf 134702322573461) (lf 8855256896282189807644) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 8265006136212335362102) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211053) (lf 1130537658700693552) (lf 7584211053) (lf 7584211053))) (node (node (lf 10773132750418740527108) (lf 1080949679992627228) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11584834534455200006170) (lf 7527091324072197799966) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1827019) (lf 9298113886230101524552) (lf 1827019) (lf 1827019)) (node (lf 16577880279) (lf 8559919828922833928200) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11208417415) (lf 3473695) (lf 9002839847275296391180) (lf 11208417415)) (node (lf 90673421238059478307651620) (lf 918841539252813888) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 97926681079912863791333380) (lf 8265060173910305767468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 828739301008433164) (lf 7852564517) (lf 7852564517))) (node (node (lf 149536802717708) (lf 3424585) (lf 8707754996888236507156) (lf 149536802717708)) (node (lf 7583703085) (lf 1135030262339436640) (lf 7583703085) (lf 7583703085)) (node (lf 12249124504285601103884) (lf 9298167915131978907694) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68727060930637) (lf 138002669158422) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1286299) (lf 3309943) (lf 8560172052492199690288) (lf 1286299)) (node (lf 31339772698647) (lf 7822338307344378200092) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443416773) (lf 1008906378532208694) (lf 16443416773) (lf 16443416773)) (node (lf 132507057856721) (lf 1130538758749208632) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 56628540203047) (lf 107212987547678) (lf 56628540203047) (lf 56628540203047)) (node (lf 9224227824150015983770) (lf 7822320294045380313118) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820701) (lf 8855401037858544992332) (lf 6241820701) (lf 6241820701)) (node (lf 1908921) (lf 7231799291609604079624) (lf 1908921) (lf 1908921))))) (node (node (node (node (lf 1335435) (lf 794689) (lf 9076626821371245559816) (lf 1335435)) (node (lf 12416589991) (lf 1008900880973979692) (lf 12416589991) (lf 12416589991)) (node (lf 12684992669) (lf 8855401012569777553438) (lf 12684992669) (lf 12684992669)) (node (lf 778327) (lf 9298167937122211463254) (lf 778327) (lf 778327))) (node (node (lf 1155085) (lf 3440943) (lf 9076473702282449567758) (lf 1155085)) (node (lf 8707709976289488486540) (lf 954873077803057219) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8486466154191170060422) (lf 7527082325669036064814) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 1130500273023090702) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801187861) (lf 3359063) (lf 936856484699471894) (lf 46732801187861)) (node (lf 12282405043) (lf 7895981168451274506268) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 7822320306140008218676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590605) (lf 828753601303609382) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10551960982613777399830) (lf 711654507528044572) (lf 936857587298123844) (lf 10551960982613777399830)) (node (lf 7010591510958326464662) (lf 7379472335485979164702) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 7822338327135587500096) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329415221) (lf 1130537660177088582) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 9463472261) (lf 3358987) (lf 936826797213990924) (lf 9463472261)) (node (lf 828759099600830600) (lf 864790095440904244) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12953575583) (lf 7379508371979579588652) (lf 12953575583) (lf 12953575583)) (node (lf 876647) (lf 1130494775062216712) (lf 876647) (lf 876647))) (node (node (lf 918828891447050372) (lf 3178809) (lf 1062963870799069198) (lf 918828891447050372)) (node (lf 91277957943850287122169894) (lf 116553870327875) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15638012103) (lf 7822284274044454305838) (lf 15638012103) (lf 15638012103)) (node (lf 1621353597059760200) (lf 1130485979774369812) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 30238650327059) (lf 3514795) (lf 9076590807967389319204) (lf 30238650327059)) (node (lf 64325255864357) (lf 7527082315773431414812) (lf 64325255864357) (lf 64325255864357)) (node (lf 131955422757064) (lf 8855392017465150701620) (lf 131955422757064) (lf 131955422757064)) (node (lf 7449927727) (lf 1130511270421233712) (lf 7449927727) (lf 7449927727))) (node (node (lf 15033958558) (lf 918841536836894748) (lf 1071984268622545000) (lf 15033958558)) (node (lf 12953526455) (lf 9297942726354516951070) (lf 12953526455) (lf 12953526455)) (node (lf 778315) (lf 9298122889031309770816) (lf 778315) (lf 778315)) (node (lf 16443547829) (lf 1130534364192292972) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2617368583) (lf 3424537) (lf 936838891842076684) (lf 2617368583)) (node (lf 1417261) (lf 900827140072210486) (lf 1417261) (lf 1417261)) (node (lf 581699) (lf 7822284272944942678060) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1130533257969762312) (lf 1990851) (lf 1990851))) (node (node (lf 783713206178758790) (lf 3547567) (lf 8560081965106489327636) (lf 783713206178758790)) (node (lf 8781505959783715651750) (lf 1135023667417153620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5167996939) (lf 954858784151945262) (lf 5167996939) (lf 5167996939)) (node (lf 7449976939) (lf 1130534358286712852) (lf 7449976939) (lf 7449976939))) (node (node (lf 3825393673) (lf 3285391) (lf 1107999868683468838) (lf 3825393673)) (node (lf 103915996881045) (lf 7822284264148849655836) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327672045637) (lf 900819986267308086) (lf 64327672045637) (lf 64327672045637)) (node (lf 7584210993) (lf 1130511270958104632) (lf 7584210993) (lf 7584210993))) (node (node (lf 12148121765) (lf 1135014318951071772) (lf 12148121765) (lf 12148121765)) (node (lf 1548443) (lf 8264961087021922041886) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 8855446071655795523656) (lf 2056403) (lf 2056403)) (node (lf 16577650871) (lf 936826796945555464) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 73735) (lf 3195173) (lf 1062963870664851468) (lf 73735)) (node (lf 90673421238059478307602444) (lf 963875879145463872) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8412670172896167502018) (lf 1008900880974069804) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 1130511268005314572) (lf 15638241477) (lf 15638241477))) (node (node (lf 1543675923) (lf 3440973) (lf 1062963871201722388) (lf 1543675923)) (node (lf 106114751783085) (lf 1135039060579942512) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886871749) (lf 7527091336166825705524) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 1130537656955863062) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1286173) (lf 3219847) (lf 1062963873080770608) (lf 1286173)) (node (lf 65424633258023) (lf 9298077833243826683932) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002017000365523092) (lf 8855392018564662329398) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919587536) (lf 114362363183131) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10847144912192639614982) (lf 1008893184392585246) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362575901) (lf 9298059819944828796958) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 9298239989218691383372) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 936838891573641224) (lf 2056427) (lf 2056427)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1139548161054703804) (lf 7231916385199915925512) (lf 77978150488493595035746308)) (node (lf 12282290311) (lf 1134993975838007326) (lf 12282290311) (lf 12282290311)) (node (lf 4094009373) (lf 9298077834343338311710) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 1135024762163740750) (lf 14832803997) (lf 14832803997))) (node (node (lf 109960357789828) (lf 3162407) (lf 6051198666989325418510) (lf 109960357789828)) (node (lf 97318390243469) (lf 1008913531800387648) (lf 97318390243469) (lf 97318390243469)) (node (lf 1630279) (lf 8855392013067104190508) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 1130531059214909452) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161191059) (lf 3408207) (lf 9076861015148939018260) (lf 14161191059)) (node (lf 12953460909) (lf 7822131141761518780444) (lf 12953460909) (lf 12953460909)) (node (lf 114912724033677) (lf 8855256909476329340980) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873101) (lf 1130500274499485732) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 85837127663780156267462668) (lf 3473789) (lf 936856486981173304) (lf 85837127663780156267462668)) (node (lf 93696104730989123407855638) (lf 7896161312436369653788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12617996332616565440534) (lf 8855446061760190873654) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986913395) (lf 1071964473856475204) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1089541) (lf 3187075) (lf 8560181037701221892104) (lf 1089541)) (node (lf 15637733513) (lf 878307492130979886) (lf 15637733513) (lf 15637733513)) (node (lf 4362592303) (lf 6715398563727063498796) (lf 4362592303) (lf 4362592303)) (node (lf 15101321375) (lf 137998641618964) (lf 15101321375) (lf 15101321375))) (node (node (lf 5167620109) (lf 3375413) (lf 936845489046159374) (lf 5167620109)) (node (lf 26941189349391) (lf 1008916280780783688) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729259986953) (lf 7084369475098456277038) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 891797947900542990) (lf 15638257831) (lf 15638257831))) (node (node (lf 810733704834072708) (lf 3359067) (lf 1098992668354969622) (lf 810733704834072708)) (node (lf 16308920467) (lf 7084333436405832597532) (lf 16308920467) (lf 16308920467)) (node (lf 61028197523471) (lf 7822338320538517733428) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368016167084) (lf 114360350629926) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14966579351) (lf 810737553593761820) (lf 1098992671441977412) (lf 14966579351)) (node (lf 9076653868811560468630) (lf 8264916051025648255006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761481) (lf 954868679756595264) (lf 1761481) (lf 1761481)) (node (lf 13724936101522781798452) (lf 129756331991148) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 11074117765) (lf 3408145) (lf 7231790286609372577804) (lf 11074117765)) (node (lf 1044936280432214152) (lf 963869287243235380) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1581121) (lf 8855247897879028072492) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 1130504670667014152) (lf 1925349) (lf 1925349))) (node (node (lf 3154239499) (lf 3440955) (lf 936831195797438484) (lf 3154239499)) (node (lf 97318524510351) (lf 138549404860494) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912455598217) (lf 900815588220796974) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145191) (lf 792718756500865044) (lf 16175145191) (lf 16175145191))) (node (node (lf 100615985488007) (lf 3342691) (lf 936857585150640164) (lf 100615985488007)) (node (lf 93091568025198314593337364) (lf 9297969746852769595420) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 8855446060660679245876) (lf 5839167571) (lf 5839167571)) (node (lf 1080995317913796782) (lf 1044931880975925296) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1351843) (lf 963859940924637212) (lf 1108015264664830060) (lf 1351843)) (node (lf 1581241) (lf 7822230222052832739358) (lf 1581241) (lf 1581241)) (node (lf 12765570287955020955674) (lf 8265060189303468556360) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 2023543) (lf 1130537662861443182) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9597689991) (lf 3440925) (lf 7305703363693911605260) (lf 9597689991)) (node (lf 59926403964965) (lf 1008913531129298998) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663171) (lf 7527172396562072010796) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 698136016963354636) (lf 7852597349) (lf 7852597349))) (node (node (lf 783713206178758790) (lf 3342661) (lf 8560117993903508357140) (lf 783713206178758790)) (node (lf 1450033) (lf 1135024762163740739) (lf 1450033) (lf 1450033)) (node (lf 42336231399437) (lf 8265096203806836424750) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 1130500273559961622) (lf 16040943819) (lf 16040943819))) (node (node (lf 153935386165256) (lf 3178869) (lf 8560118009296671146032) (lf 153935386165256)) (node (lf 9002857885867424759956) (lf 7527172387765978988572) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262509879316) (lf 9298059833138968330294) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13577312605488510992432) (lf 1130533261190987832) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 15369281669) (lf 819741998096760862) (lf 15369281669) (lf 15369281669)) (node (lf 2056383) (lf 864777995108745246) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 1080976068271784012) (lf 1810525) (lf 1810525)) (node (lf 16577896633) (lf 7231790284410349322248) (lf 16577896633) (lf 16577896633))))) (node (node (node (node (lf 1335429) (lf 974959) (lf 8707655911099364409352) (lf 1335429)) (node (lf 127005875364007) (lf 864785697394393132) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559221) (lf 1080950779504345118) (lf 12953559221) (lf 12953559221)) (node (lf 9298167940976408625308) (lf 8265105231896812109908) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 80396297311661228071944203) (lf 3326247) (lf 6124994650483552600078) (lf 80396297311661228071944203)) (node (lf 103915460010125) (lf 1135012667535654947) (lf 103915460010125) (lf 103915460010125)) (node (lf 98531217821732469624815622) (lf 9298122878036193493036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 698139315632504846) (lf 7449944167) (lf 7449944167))) (node (node (lf 7748434236364146507923) (lf 3539279) (lf 936839992024809494) (lf 7748434236364146507923)) (node (lf 1080969475564880044) (lf 6420241642551826022428) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130306960629957) (lf 864790089736650804) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 891802896575283236) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12684861581) (lf 3383707) (lf 8781541992974418231352) (lf 12684861581)) (node (lf 101717107957927) (lf 8265105201110486532124) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134471) (lf 900825483825446976) (lf 14430134471) (lf 14430134471)) (node (lf 16443662515) (lf 114362497417243) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 1071971069651173384) (lf 4630585349)) (node (lf 12416491657) (lf 1008901984982138926) (lf 12416491657) (lf 12416491657)) (node (lf 4228309023) (lf 783720898397323308) (lf 4228309023) (lf 4228309023)) (node (lf 193520556818524) (lf 138005084799003) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 112710479093899) (lf 3506485) (lf 8560117990604973473806) (lf 112710479093899)) (node (lf 61026184060943) (lf 954875276826345539) (lf 61026184060943) (lf 61026184060943)) (node (lf 1477237857281671176) (lf 7896026214343152943150) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16577781959) (lf 1044920335231418382) (lf 16577781959) (lf 16577781959))) (node (node (lf 954862087519248516) (lf 3539291) (lf 936839992964333604) (lf 954862087519248516)) (node (lf 31339638579221) (lf 7895990175650529263644) (lf 31339638579221) (lf 31339638579221)) (node (lf 12322920488879339945998) (lf 9298077846437966217268) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298240007367613317292) (lf 1130534359494672422) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12953313437) (lf 864780749122306076) (lf 1044949476047650886) (lf 12953313437)) (node (lf 4362543159) (lf 7379481342685233922078) (lf 4362543159) (lf 4362543159)) (node (lf 1843401) (lf 1135012667535769664) (lf 1843401) (lf 1843401)) (node (lf 16443662549) (lf 138005085552756) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13221798021) (lf 3522833) (lf 8707529812508821061644) (lf 13221798021)) (node (lf 7181033515) (lf 1080962874132160564) (lf 7181033515) (lf 7181033515)) (node (lf 12953575609) (lf 7527091331768779194412) (lf 12953575609) (lf 12953575609)) (node (lf 1925351) (lf 891797947497889800) (lf 1925351) (lf 1925351))) (node (node (lf 3154370575) (lf 3350935) (lf 936838892378947604) (lf 3154370575)) (node (lf 96218744414351) (lf 963886874261880899) (lf 96218744414351) (lf 96218744414351)) (node (lf 15638077641) (lf 9298059828740921819182) (lf 15638077641) (lf 15638077641)) (node (lf 132506789388489) (lf 1130504671472320532) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 963857191810515078) (lf 3260777) (lf 1098992669294493732) (lf 963857191810515078)) (node (lf 134702591025331) (lf 7822239228152575868956) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309215443) (lf 7527136373262611120182) (lf 16309215443) (lf 16309215443)) (node (lf 131407344877742) (lf 1071953478740197424) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1351717) (lf 1008892084880957468) (lf 9076897092324469669996) (lf 1351717)) (node (lf 516139) (lf 9297969747952281223198) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 1135017065582280776) (lf 2056413) (lf 2056413)) (node (lf 7986798647) (lf 7231754255613330292744) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 10134610055) (lf 3359007) (lf 936849886958518284) (lf 10134610055)) (node (lf 33538124849165) (lf 900827140743299136) (lf 33538124849165) (lf 33538124849165)) (node (lf 55531042086981) (lf 9298059827641410191404) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 1130485979237498892) (lf 7315693637) (lf 7315693637))) (node (node (lf 3288440841) (lf 3342663) (lf 9002893894868871446548) (lf 3288440841)) (node (lf 4362477615) (lf 1080987063388209219) (lf 4362477615) (lf 4362477615)) (node (lf 12249124496039062568972) (lf 8855401021365870575662) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68726792478797) (lf 1130511268676403222) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 253979) (lf 3342709) (lf 9076626843361478115376) (lf 253979)) (node (lf 1499191) (lf 8265042150715703230492) (lf 1499191) (lf 1499191)) (node (lf 16443416787) (lf 8855355989767643299894) (lf 16443416787) (lf 16443416787)) (node (lf 132507192074449) (lf 1098979474550980664) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8412526040113556504708) (lf 900806791725080606) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1400987) (lf 8855301933377975222302) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 8855392030659290234956) (lf 6510321693) (lf 6510321693)) (node (lf 2007273) (lf 9076464691784659927048) (lf 2007273) (lf 2007273))))) (node (node (node (node (lf 1335431) (lf 1024065) (lf 936849886690082824) (lf 1335431)) (node (lf 12416508069) (lf 918841537910636588) (lf 12416508069) (lf 12416508069)) (node (lf 12685058221) (lf 8855392005370522796062) (lf 12685058221) (lf 12685058221)) (node (lf 794719) (lf 9298167936022699835476) (lf 794719) (lf 794719))) (node (node (lf 11476787339) (lf 3506477) (lf 936831195394785294) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 918844288233209928) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1035945575462789314) (lf 6715425586424339398702) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927751) (lf 738675560569667598) (lf 7449927751) (lf 7449927751))) (node (node (lf 5704491029) (lf 3473749) (lf 8560117995003019984918) (lf 5704491029)) (node (lf 7717953587) (lf 7379472334386467536924) (lf 7717953587) (lf 7717953587)) (node (lf 8117504253868195217548) (lf 8855301945472603127860) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091597) (lf 138002669273124) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 34636696838159) (lf 3506559) (lf 1098992670636671032) (lf 34636696838159)) (node (lf 105015642742935) (lf 9298167905236374257692) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577650887) (lf 8855337980866691924032) (lf 16577650887) (lf 16577650887)) (node (lf 9224480056519836713138) (lf 1130533262130511942) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 9076861008551869251592) (lf 2483200005)) (node (lf 15637881009) (lf 1135002774548742190) (lf 15637881009) (lf 15637881009)) (node (lf 516127) (lf 9297942734051098345516) (lf 516127) (lf 516127)) (node (lf 1843409) (lf 1130484879457419272) (lf 1843409) (lf 1843409))) (node (node (lf 112711552966797) (lf 3424567) (lf 936856484162600974) (lf 112711552966797)) (node (lf 61027123585063) (lf 1008918479804039244) (lf 61027123585063) (lf 61027123585063)) (node (lf 14027399367) (lf 7379562416274619760686) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 1130537656418992142) (lf 1908841) (lf 1908841))) (node (node (lf 3691241495) (lf 3440993) (lf 936845490522554404) (lf 3691241495)) (node (lf 64324987412501) (lf 6715425576528734748700) (lf 64324987412501) (lf 64324987412501)) (node (lf 132506252353741) (lf 1135006070466002996) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856700463) (lf 828759098861748272) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12886196380) (lf 900805692213452828) (lf 1107999870830952518) (lf 12886196380)) (node (lf 12416639157) (lf 7895990176750040891422) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 9298113881832055013440) (lf 761931) (lf 761931)) (node (lf 16980549845) (lf 1130534363923857512) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 2617319431) (lf 3522835) (lf 6789077436038792790028) (lf 2617319431)) (node (lf 11745452171) (lf 864791194952532022) (lf 11745452171) (lf 11745452171)) (node (lf 12953526449) (lf 7379562415175108132908) (lf 12953526449) (lf 12953526449)) (node (lf 1990891) (lf 138002669043720) (lf 1990891) (lf 1990891))) (node (node (lf 81605370723245044522893318) (lf 3473729) (lf 7231916391796985692180) (lf 81605370723245044522893318)) (node (lf 131404458746023) (lf 1080980471888609364) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663051) (lf 8265060175009817395246) (lf 1663051) (lf 1663051)) (node (lf 1974505) (lf 114359612375060) (lf 1974505) (lf 1974505))) (node (node (lf 7896026205551422750854) (lf 3195245) (lf 936856485773213734) (lf 7896026205551422750854)) (node (lf 101716973625493) (lf 9297978754052024352796) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 8855301946572114755638) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 1130538758212337712) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10773348927599370608674) (lf 1080971123422527516) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1564861) (lf 819741998834958366) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 8265105225299742343240) (lf 2056415) (lf 2056415)) (node (lf 16577880247) (lf 6493893499862860808200) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13355901063) (lf 3490079) (lf 936856484028383244) (lf 13355901063)) (node (lf 90673421184014633310388236) (lf 954868685058244672) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 97926681115941660810297348) (lf 8855355984270085161004) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1130504670935449612) (lf 6778560549) (lf 6778560549))) (node (node (lf 149536802717704) (lf 3457353) (lf 8781541973183208931348) (lf 149536802717704)) (node (lf 7583834161) (lf 1135030259721961539) (lf 7583834161) (lf 7583834161)) (node (lf 114912724082885) (lf 9298239972726016966702) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930605) (lf 1130531059885998102) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1302683) (lf 3342711) (lf 936857585955946544) (lf 1302683)) (node (lf 65424767508519) (lf 7896125283639350624284) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295802005) (lf 1080963973643878454) (lf 14295802005) (lf 14295802005)) (node (lf 132507057856689) (lf 891820483057057819) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10846928735012479320070) (lf 954852741804097566) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1548349) (lf 7896107270340352737310) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 9298122895628379537484) (lf 8389369933) (lf 8389369933)) (node (lf 135256306679992) (lf 7305586267904576503816) (lf 135256306679992) (lf 135256306679992))))) (node (node (node (node (lf 1597579) (lf 8389533793) (lf 936856483759947784) (lf 1597579)) (node (lf 11879637129) (lf 1008913530458210348) (lf 11879637129) (lf 11879637129)) (node (lf 16980091053) (lf 9298122870339612098590) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 9298239994716249522262) (lf 6376054815) (lf 6376054815))) (node (node (lf 3020005387) (lf 3457327) (lf 6493992582353198022670) (lf 3020005387)) (node (lf 8707709974640019669132) (lf 963880282359513160) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1035945575395639430) (lf 810743595673223214) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 828747553117241358) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516339626131) (lf 3408215) (lf 8560172038198548529174) (lf 99516339626131)) (node (lf 12148170899) (lf 8264916049926136627228) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 7896107282434980642868) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590573) (lf 1130504672680280102) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10551960982613777399822) (lf 774708756574732316) (lf 8560181070686570725444) (lf 10551960982613777399822)) (node (lf 9076653869361651925158) (lf 7527046288075924013086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 7896125303430559924288) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 64329148440629) (lf 1130538759688732742) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 10000343173) (lf 3391755) (lf 5534689831825006821388) (lf 10000343173)) (node (lf 1044936280432230564) (lf 864790088998453300) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12819292335) (lf 7527082324569524437036) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 792708304429342728) (lf 942183) (lf 942183))) (node (node (lf 918828892453707914) (lf 3211577) (lf 1071971070053826574) (lf 918828892453707914)) (node (lf 91277957943850287122169870) (lf 117653516173379) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13490512009) (lf 7896071250339426730030) (lf 13490512009) (lf 13490512009)) (node (lf 1621357445551800392) (lf 1130493676355878932) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 47832446984211) (lf 3539297) (lf 936849888569131044) (lf 47832446984211)) (node (lf 64325255864341) (lf 7822230220953321111580) (lf 64325255864341) (lf 64325255864341)) (node (lf 131956429430988) (lf 9298113875234985246772) (lf 131956429430988) (lf 131956429430988)) (node (lf 7449731119) (lf 891809493645049904) (lf 7449731119) (lf 7449731119))) (node (node (lf 15033958556) (lf 85767142006812) (lf 1099005866386817128) (lf 15033958556)) (node (lf 1515703) (lf 6715425577628246376478) (lf 1515703) (lf 1515703)) (node (lf 778267) (lf 8855446067257749012544) (lf 778267) (lf 778267)) (node (lf 16443416757) (lf 1130537662727225452) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4764852231) (lf 3490073) (lf 6789149493632830849036) (lf 4764852231)) (node (lf 26941055131685) (lf 963870386754863158) (lf 26941055131685) (lf 26941055131685)) (node (lf 614467) (lf 7896071249239915102252) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 1130534357481406472) (lf 1990819) (lf 1990819))) (node (node (lf 86871016292486) (lf 3178821) (lf 9002803822876323872788) (lf 86871016292486)) (node (lf 8781442908838841073806) (lf 1008923970718318659) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15772262603) (lf 963865983540903982) (lf 15772262603) (lf 15772262603)) (node (lf 13355938164705535279146) (lf 1130537656821645332) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 3825377289) (lf 3375473) (lf 9076861025044543668262) (lf 3825377289)) (node (lf 134702859460773) (lf 7896071240443822080028) (lf 134702859460773) (lf 134702859460773)) (node (lf 51132995510293) (lf 7822320307239519846454) (lf 51132995510293) (lf 51132995510293)) (node (lf 7584194665) (lf 1130512370469748792) (lf 7584194665) (lf 7584194665))) (node (node (lf 11611185285) (lf 774706001822973982) (lf 11611185285) (lf 11611185285)) (node (lf 2056381) (lf 8855256897381701435422) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 9298167929425630068808) (lf 1728667) (lf 1728667)) (node (lf 135805189939383) (lf 8559928836122088685576) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 73733) (lf 3227941) (lf 1071971069919608844) (lf 73733)) (node (lf 97318390292621) (lf 963877535526600768) (lf 97318390292621) (lf 97318390292621)) (node (lf 7822338331541218279556) (lf 1080958476085739564) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 1130512367516958732) (lf 15638241445) (lf 15638241445))) (node (node (lf 5570207763) (lf 3457357) (lf 1071971070456479764) (lf 5570207763)) (node (lf 132503030849709) (lf 6346391615862070296604) (lf 132503030849709) (lf 132503030849709)) (node (lf 112713566560397) (lf 819754093462863924) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824881924623630630988) (lf 1130538756467507222) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10478020865789331144716) (lf 3375485) (lf 1071971072335527984) (lf 10478020865789331144716)) (node (lf 65424633258007) (lf 963856087936253980) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 9298113876334496874550) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587504) (lf 114362363895876) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 88859811120685952352403462) (lf 1008913529518686238) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8389140541) (lf 7822338308443889827870) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 963886874261880910) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 6789149491433807593480) (lf 2072701) (lf 2072701)))))))
set_option maxRecDepth 524288 in
private def p42520 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8dc89b5365855607ea9b1c8ed269a07ea9b0c189008a4aca97ed12f03864bf49ae8235226e0aac3b0933103f54d7697e912f221644fc1ba935d26414d7e2c187870fa54c660e19318a6bb1d7c998d331111d0a2e145827f07e94d6e09d848ea6b306240df5357818e001a9aac4a9005e116c98d894b02ba057c4be910b219e23840c484770aae4aca9a9c15d22154d4646788eea69f002400a857906b604b29a6c93111194d2e33286bca6931aa43f085958cae1d3a2c8c5950b2217929a3c6bd25b64d1695c8948a6870ab40fd5341a1424cfe0d18150a67b44dc07692e521414cee03c9248a6731a1c2ba92c28e9b118c3a65337808a4cd60c492eaa6670e049905331919e254c35c532f894212cc35e866922894cb634d8583091d0e96357806d09390e8e1d183e107494cae01e92f680b7016c0458006a56b070495a532183864c82994c1c306ee07f496586bea64f166424e5325801a00240a653238012053a990c69500c207f298fc465092d0db6039849a86d30db41ec836882ab165c24b415182aa00540a8472f8206049a395c72f0c8e1caa98ec987112b258c44a531b8d261af298cc88711d207ec06992dca62f092c15f53158d1607ba989c6e10e8d4c4604880b8a61f02a483e530d887e0e72985c103029d4c2632286470e8d4c1e47d8983120d4c160698737217d4c0e0548b78a6030d5409352ff8d06486297ec6930d2a456297dc10302594be60928366a5ef024405e52f5a2fa45fc3a9917aa5e70724978c6b1042513d621d84f4a5df0e1c4c988b792f222da976c6510f894bae04880baa5d305ec0ba80baa5cf152c3cb496992fa25a2972c09101bd4b8e0e5825300494b861bb81fca5bf005c33052dd8d3e4b6e22e848ca5b31174032848ea5af22044b5c95d12d54b560268128a5a707243568660a5a3042c2c88554a59f25c445252cd8d7607ec965c74b12914a2e00a928aa593094416d52c79ee20cec76f52c5930a24564bc8914a587118c265804309054b0633087fb0f22179295fc00710f625ec41252bd88b611d295dc0330076411a95cc97b11d107660e081d8a56f01a4043478d8ff61e342f252b5867619ac01b81da8f831f0440452b3820604a2061c4d90bd613b205fc0bf0016030a958c16f085e04dc0ce52af82de10cc06a819ea55b1b5429a878489eb094417e82e089df13bc2db84f4a5571624954c83510e54a9e4098c20a54b4a946df88131b814a9640d88171c41202e304880a825f0c143bf412b8256003409752a3809a11fa415c007105620a2950c6e709c5127e03b849ea53f24dc42ec97910b9127e232859d0d5e127a94ec67d08f94a6e3ad868f0d7d4a6633581d8a4d3119493452978ee6039294ac68f0eb21afa04bc097059e0372949c41303714a463e9863b0d794a3e0d1928d829e4a2e00d80dea4cb06f430081b6800b00140009264a5130c941fa5287863a0e7a942c1a3250a037245fc87d117d4a1600d814ea50725ec4a4526182ea4982940c10302a549fe4ae88c0a4db1194936527d88aa0fd293dc463038e013c01246358c6a140c29d52798d06143c23e496d8a0a1de429e482f905e25b2759ceb51d66179293bc87d129549d6345804f090149ce49888e4a4e3068c0a6801b01b921f64be887ca4df068c071526d8b3212dc24c526b8d4a4972934c599096e1272933c103249b012c1b0812c910b068c92648339066221204dc17b0135499633486bd243a11da931c0a701522c82930c5e507be064a92fc46509314976232849aa4b71aac35982dca493119492452599032205464a435386a61a243c787c4a4af077c01252558036055a91dc43b08b121be91d886ea4a714ac928c83710e9493e3428728a49b037c00d814ca4971b843a252498d66126a923c1c9042549162078458a48704240a652418206053291fc25105f60b8291ec17d037d2416482923b931e24ca91cc17d037148de12882e0a46b119424f523388ca1acc24f523183921acc109522f931e24124acc97112b148b69168e210e36324a916c7170e463242458c5fd0a2d20ee41d88b0933325c44cc522b883648a63fc880aa44f25f4470491d931e2472485c84d126920de41b890aa44b24d4449c9831125248e49e8922906b20d4490522386021162910c411240d487e455897910cd4876470897d1295486e0bb817b01bd48663708726a42f22ac4bc8984a42b094416e472184a21c840f08298a427194432b8744a42319143238744a41f47644c4520d886e2f4a4b0c83712c1482e1f482e4a413072c0e683f4a40f094414e5205910e25ec46f520385ee0bcc636520187b60b728ffc7f9083e1c8c4064941884a2502432c8d3109b260c4324839907221328fec1dd082e0a5a8fdc34711a622a64c188a8a3f3119c23485e4a3ef0c4c1a344fb89f617928fac5470b1147ce03b849aa3e31bdc13c49819302260c42d51ef84a2105c1fa51ed82da17ec0c1494186260e1a3a6c68709051d2e4bd888681cb1d2c327874c81c7038c00980e491b720ec46d48a39076228a413c8271282190a8f5c2bf23d3265444fc963113d479e03d82449133263c44c51e5930626028f1c06701bd478646891df931e21ba8eec99710ef24f443b498d931e26328edc4170531476641c886aa3af05b4052818523ab03d48e9c8651306211a8e8c4df0a29) (q (ReplayFast.packedGroup 6 0x90c9aa857f091e23b4498895112ea13fc885859b00ea45440af931b219e18ec9a887d326c20dbc3f5939ea6ab132435b8243227e3ff49cd807502be433c98581a321421fac02293610aee4d449aa9144a5e301d40e4839b25e14a4623184c90d264c6c9a58663272e452a4bbc695038607f444788cf12a625dc94853d58312049a9a1c1c326854f462e38921924225e449553cf8d2a4d929b8c6690d1e1d6c35d534f8eca1afa99ad3711225490e333931a89371d9426440979ffa132417386b70482091c3f687f322a2453c3b286910cce1ae44a4897b11d2025c8a3846500f21acc9ec80790d66119426491510d22199c3b286b92486169c24d524388ca252c4be88e10992199c24e84b3228a116c01784770ac24cd48674097899211742538059265a025c8854f15850a0fd204bc39100ea3c5c78a80ed01de428482e81a324e2490c04b82d507ea063c22981b6a66b00bc264866908b6252c4be88e108ea1394077933520b948ce03c923291cb132434884b3228a116c250937311ca24c44a8932ea293487498d48bd8cca1d8435d44c9a29222f43528465099212849a793db1ff94d3e8a488bd0d4a119426484a123e64d3c9e7838127aa45429a9c88f0c86233c4a344bd80ee12f22b8c5710bc947ce8f9910aa69f4f3c0e1805727aa454434e81fd111e233c4bb84c90942452445e86a526a611949e8807722160564867934f229e1e1c9ee87d2a7bf119403b859d09394f762bf8496a7ab452445e86a508ca4f5426453cfa29222f43528465099212849e7912ea6a722f48a486a509921284232935327b701b424d53d98942126a9a9d13f1ffa22f49e8807726a54f562508154a76f015c34e93b6a7a322f426484a124d645229e7c079093522f68a493cf1ffa22f411d913e917b22f49e78ffd00d644bc034910b06ea451c34f805122921fa43f79151229e160c3c387d312e62574445934ca79f451c2649149094a45143fa936b279d4eb622381b692af25f44ab48bda2921fd489f914722924f447fe88bd047244da45ed1490fde453c3f491510992128445e93d5225d22f6225806506ee4b84443897b117a0ecc19f93aca7af19cc2b087a8a7ab089c8a4484392f6210a381c26d0cde13a438153d3901e45329c7d38f219d4f4689f84c9229212948a293c526d719f49b553cfa78a44fa4b7c88f0f52233c4b753cd8346053a9d1c06527454f2e075937720b94f268a293c78086021a9e2c15f219d4dae2bb936a9187263c46183d4a737442c9b3d13f09ff05747fe44c9a29213fc264939b00e642840368ffd01da4d9a9cdc06d1ffa01dc9cd53c3a6a24b0c8a244c9a29213fc3fa84c8a6cb070c9b253c1816e04a29b6c18920b913268a38051099201a4035912f22161fa49bf91508993451c7fe913f08ba01449b6939b00ea01bc89790a10fd21fbc8a8914f01d24b8482e93a10cc619cc33691452296132428853bf8cf21b843b48728a6e74d449b953bb8d2e149c96d53b988360d8a9a6c37526e913fe8a484ff1ffa4ee427f8ffd229208ec8a3913f2776442c1138239225e44dc9a693bd89a6021a9cfd36924814d3634f80650386002c006803d20ba03ac85081a301ba05349cf82a306de4d3447653bb89a6021c01f815b219d4ee623286a50982126a9dbd2e10f0e4e463e99391111d4ed63ee83a2a75b433c9d5c03f010d4e9e2318482a7474dd4970836f274645429a6d34d03fd4dde01e808689ff45249bb84fea4ab495406e539986ea07f227fd39909fe451a9cbc513090914462318049274d13fe27f815d02be442c867810326a24d8482e80e9275a428489781a30a22053c2cd9150a6a315dc2bc9397228913fe9cc84ff27554b860e192e089ff117402c87e922a213fc897837726ea4db428893a121421fae074905c89ff088427f451180ae0ddc9bf93752216223c9a8869a89ff44dc077905d01da428436d86c909fe1fac1129151225e015c28893b489ff1b2436d807b047a1fa48a884ff276b49748a347038dba1c0a9d9c18901754ec60c481b6897b1a9423284bd264d4ebe0d180dea75b03bc1109136a7574ddc8a3469b83461a6c02c939f88ba123c2bf928ca6ff11741c0932d26ea4cf69a688ec8a23070c34d93ab11da24c4446937503f60dbc1c082a324e2442a27fc1c900b23c5c78a913701da03bc850905d01224eac475897d11c24dfc013802f005645148678463266a009428884ff020e17940d5933ca6ff11749cf937ea7571174996910b2753068c97253a78a2612029d2c51109fe17929d1c59b02a54e86444897d11c24e7e0ae815f2216433c081804503124dcc094539d854603829cdd353227d4cd602280ed266a42829ccc7f5227d4e5e339914ea72b1e3c1fa4395872a0e641fa5393a142057c86781a326154c4e3b49312a723233c4bb494392fa250c321538f82b2442a417c82f11c94e3602692faa7170244070427f808a0624049827f01714e260e1805725c31a7497053878dc21ca29c2c45b005e11da9c1c57f27030dbc0a9536b88c64daa9bfc225227d4df64268870a6f709641fa537983861a741c081fca6ef1a9423284bd09354dae026936aa6eb070c34f81fc907f20fc04753738aae15dc23b9144a6e3260c9b7c9350c5d4db6013802f0056433c8a2857708c619f49b5c4c909054da60d190a0a6cf) (ReplayFast.packedGroup 6 0x4a449a048a5897e221e036886b8d564972414c4bf00da49222afc4c9012e016c28891510d2212fc9d0806d227e3ff4924912e8a2312fc23285970749126e3708724892f08d404b4483832a06f223ac69327064a0c98d405b812e11d411a91370906016c86742138d06144202dc4970942025c26491470946451402192b7221603f410984c9012e451c24b84a3228a010c25093a103e2070c349845d010e019c85082ab25fa07ec8a588890d0614444be905d105200c402d44838426132489b8097228e125c25191450086118c25093a103861a4c35b857709061914323868322961d8435c894912f6221c0fd82a3055a45343c28748892f025c23a9341012e125c88593a10426070c26491470d26117498d894912f6221c47481fb091e0aac2bf88e52141125e9d082130992451c23bc1c30d26117498d894912f6221c474935b03f911d610981f1228e025c264913f08ea12842519145008611dc867815b0abd11de04b804308c64e84264857709061a0c8a5939326b911d62648213227e4e848a38693012e3c4c9b38ffd2636433c4a4815b12f6442c246888700d24e8c8a2800d0996021a109c4c9228e025c897806b0426128425193c8873321ac1ea893d1195084e89784970426088c04b4213812e4d5c8679355227e025c03581c90992451c349845d05ce4c6c4a58949129a253c4be897b12e2257447088e9114a2304247857f273e1ac43f2849b08964e5c885813b07660cac9b182a304260e6423a914509964eaa23ac32b26aa025c23a812b0b5a4dcc9bb803520b911d68a784c90d6e3c5c0c6818b0312202422c905d006a11dc23a87a309d2370c8a587830dc21d3a9b1d35526c6025a9cbc103272d4e7e26491470d2611748679355227e4c6c4a4897b11d2123c2bf894f12ba230404b803f00d61adc8a8932d2216040c0a9836f0fee112c2bc83b3065604b224bc097225e088c04b806b228e44fc0ad910b273e0e6c2cd821f092e054489b91450346132c9e590a0a787068c06e53a1812e13243338669229e4ce48a2539f812e4d5c8a8913f0992451c349845d012e1adc3fb844b0eca4ce435f9145129625244a78669007225f44bd895d11c223a44608477091e046c3e883b2a737233c4475399888606f29c1c1c308ba221c47481fd2706123a9cbc39b02a54e4e01f92b6a71f00fc9b6c06b010d4da6270851aa6cf4d5404b84c90d261af44a4897b110e1a6c885806902064e8a9b1c2f92756132c2d6914502564db401a80a908e94d5e10f9136a6ab025c26486630cd24f0a9a0c235226d4cbe021932780ce021a966c00b01c14a460e182ad0eb64b32947d2cb0d7547ce476893112a224863b286ba8abf4adc885455b8f8e1fda246c03908ba252c4a4897d12f62384474847508ee123c246855f0ab6186c26c85c7124216227fed2e112ef4b2c35e48e580d24a3a24bc039099219a4349845d0d7a252c4be88e108ee15843f2914e812f3ff426484ff094212a42539145228e118c04b805100ae0154897910b0d664c9a04bcffd099213fc254914508c6129c8a384a1012e44dc4bb91f30aee013424186450d0e453c24b857f0b2e16648a8910b0d2223943c387d312e62574445932126a947ce4bb8ffd099213fc254914508c6129c8a384a1012e44dc8f9859900ee087424e912f0d1a1aac8a69291111e233c4a987f3229e199c978c7590d714a462318077093a1aac8a681c30d1a07f40fd836f05724d028f9d38f1ff90556357815492ef3ff426484ff0952451423184a7228e12844bb8577009a120c322936723e525de89f93c51ff9244e4c1891290cb2194226463b8f1a1794085855489ff025c89b8ffd099213fc31d857f0b2e16648a8910b00aa057489f88e512ee4d52472c38126a918ee04b91371ffa18ec472805726a9239631d84ff012e44dc7fe84c911ca442c97891510d224a44867802b00ee4a3c85084c922a21a4494890cf08ca0874897932f093a1aac9e9532f83861324259932f228a252c4a4845b0cd225f44bd88e11052221c23b81fb02264d5a948c07709924a041b78391225e070c94881fca6a3116c23b48e58c761324472912f0d2a4bc48a893332523223c467895325221af2978c7ed0c7523969cb863a8fd71d6435d463b9ffa44fc31d805100aa014c9c9910a8c77132489f87eb22a21a4427f939b0c761acc355912f229a1d64994463b89fe01dc3f5915108ca3ff424e815f0966433c8a2930b005e068c472863b21411fae04b91371ffa1fac02b805500a644bc88590a105924bc23f5c4ff0d5e3ff4264815f02ba433c885807727be040c98584b302a6068c8a2836f0736428422d8669005e44bc3f581c30d2a4e840fe5319838607f234dc1c30d2a4e6227fcffd0992451c22e869300b213fc34d857f091e23b4498895126364a4633387f3229d1a6e8a384ff1ffa0164264935122a24d8c885939f225e1a6c1b793750fe6223c8a788cf12a6490a34dcffd02a21a6c476893112a24a443f593688d373ff402c84c90d261a6c85087eb252225244bd9318a5231324921931b229e19a48a2857500924a429cfd14709fe4e5e04b821d226d1a6e037869aa6c74d448a8914709fe3ff402c8097226e4dfc9aac21d225d4d468a387ed09fd25d60e193bb05724d8a31dd3610fd513fe89f8ffd00b21324349845d0d6e))) (q (ReplayFast.packedGroup 6 0x441c8e3823523364e7c8d680390456454c33b833b03b621ec3a5823923961a5434d84a303f644ac8dc82b911d21aac8e6539fa73e08ac8a9539fa6ce441c250823523364ce48e7833f010a431402e80370cea076c43d874b273a08e48e5539da78e1a6c034912aa6ff21ac8e6526ba37201b49355367a6ce46e403684bf27554d9e04290c500be00fc10f915f272e4eac11a8069047208ac8cd912b2396454c496866b111221f49b184a3238e46b49388577239e11fc19e850703b600cc842536386ea07f2997c87d03b502160338239046a472c8cd932f235a02149b184a3238e46e49d5910712fa056c8955363810a4cbc8d6822b22a608e48e59363210a00cc33582352336087c9bf9367007e471c3a89107256a220c93992bd09ca14f2042c08526fd4cbe265932ea72f13448e3537fa6fe471a9c1c32b067a473c9c0c57902594dfe033935ca6eb21f44a586bca6cf00cc335915f0d2a466c8a791c712962524913887d26a24ad40ed8557220e0cac01f936726e7006c0965367807e019c9a391b90976021a9b1d1c700ce00f49aec4d1010d4d6e10f915ea6af1d648e653558a0e150a9a7c2cd2715147e45a83868a3314642e6851ea69b1d2c9a3913f00364e0209fc69f00ca070c22e874b25724d1c89f848f011204fc00353478d3e01949a0c74b273a07ea99ec2d9265b1ab4923457388820e822b8c5730ae14ca63d68660850b0a14990c6e525a14c5621c8458a603225442a52fd84b21982978c447090515ee2bd8484a5cf1a4c3349346a5bb193c39252d18126096a14ac28505294aee31681b8a55f17fc40252a380c21a6a950c18902554a762ab93608243048408752998cce1af2948c45907b20e72942c67326a14a0e9418bf7026e3582941c13b02722f4a93cd319267a123a93ac63103591eae09d848e8d8315dc9d346bf836e0c1c05c466d87ae0e9a31cc66d10021eaa07ec31f021d022e36086390d7d00c607e8031011620aa938c57b0e9949b6036925ea4d301b44bc523189c2026a8ffd14f0cd200e44a5922726a147c634992daa3af01749e751518d2a07ea8a7c6690d754536355849ca19f433c7fed33d227d23be47790ce931f1b4c3f487ef0f2e19824c1c6a1249523be477939b03f525ee359849c92f31a9424e463ba3f218ea4bac695265125ce20391d691c3011447049658d2a4a424b1c695269d257634a8ffc92ab1a5c4ba494780de49c24a2c06f250922160378884928310248f842a188c60a8249ec075272d24ee1bb93b68e071d5c381493180ca4dfa497c45d265924b6032934c92570414980492983824a623e0c7f90f81060e0b68182833305bc0cc419f82de067a0ebc1c103ad07560e081d483b707040ed418582da06120c3c16d030d05fe0b6817e830305b40c0447188b611c2239c45b08e511e622d847891bb0eac4a041a182de06820cec16f0339066e0b7819a83ff070c0ff41f7838607da247c45d091d07ee0e181fa83f3070c0fc472185f61c82429c8dd10a522ee46e88ba90f3237443c486d91ba21b2430c8dd10c1213e46e884e904b24f44124919927a24ea486c93d1231240649e890c919f24f4480485f927a217a418c8cf106120b6498882c91db24c447648ff92c623fa47bc96311ed212e4b1884a8f1325e43c4484192f2210247ac97911e922ae4bc88aa918b260c46248519306214241ec983107920fe4c1883e91f7260c47d48c7931e231a080c98f0201023e4c7808e9167263c459440d92ba1032493c95d12e5001e4bd80068f1325943c446df92aa1b7a321c9470c8523364a286428b8f24bc2e348cb9256171a464c92d0b8d231e49385c6918b24a42e3440d919a10321eac8cb07a9215e46383d490ab23241ea4851918a0f52080c8510201214e42b810090832154080483d90a60402047c83d011d2096420808e800f2094003482d905a001a418c831000d452e32b8726a28f1aac98f514580be4eea89fc06526e90e9623283a486db11941b65137838e4c52897c7fb25cd442e23492d0a19f019496e50a1806e4aea82ec4672541202e3fc880a9e2f188c9574f1388c64a8a4bec07724d925de231927892a7118c94e48e980ee49a2087c179021d1e5e3fd879684b7072c12d44e388ce138a0c9c175032507be0e381ee88ff118c23f448588c61212375c7fd0dd520263fc8808900f1fe440348058ff2201224ec46509390ca60e683288aab11a42aa41ad82ee06b2406c7f910191206231848088fb118c23e48a58d5e4f7a447c079246113262319274893318248ff42a18a0e120204bc3e907c60e7a02dc499228e016c032912f00be428404b82a100d21324442855f8296080407144c9812e12648a3805b00be428447282a08933025c25f8465012e0a8403485990931125e03493c683fb1a540e1897703f90a8604b910b092e01ac264913f02b6433c9d5910b012e128425f855f00c6451a14dc29b07b60a82264c0970446125e885912f11d2025c030805b09921a5428891510702125c89b9321111e233c4a980972742132435c875b114a45324b8c06d010d23a6885912f00c2157c250912f227e025c030805b00da23a4435914c91d30dd4264869527424c8444788cf12a64bc214ac29507e923860c488c1824e20a600d80b88abf025c02d84c9274214448a886910abe22948a68829225e) (q (ReplayFast.packedGroup 6 0x12348dc91cd010a40dc397918301da259486291c722be01cc35991ff896e4972397d1c708e6472c9d991530cd64d5c24691b9239a1a3c9f4912b27b212f48d6872f220e12dc31b85990b62155c3ac91fe8e5f01140c493610e5e155c19593b726a14fa6042903702b20574883919b031218dc22b81bea7b3191447453b3810a40dc9d9910727b243140af80ed27bb466c1149182a7b34ecc883848d237201cc9729397810a40dc0ac9396a76712348dc93d9218a011c23281c700e6024401281071f8a3f0c8e392e50a1702449d981ab0a1613ea9ecd3dd27b2460a9eec08501da40da9eccfc51f860a1c0c4827f11c20d741a8936707ea44ac22881a5036d4e8615c9150a6af12348dc8085206e00b40179153235a1a2c8e384bd89620a82246c085206e01648e6847323961a3c7e084bd009201148d691070cd24d5c35d815909194d5e2399357239512f6042903700b2473423991cb0d1e12f48628955228a457c476895101da460c10a91530cd61af235fc66927d11a5e2bb8f12898b1a2c26182a0897b02440429037097a00bc01591ad220e4ecc28391c6897b12f48d691c7098618dc283853a897b473423991cb0d1e19a425e922712961faa25ec09108e6472c33492bd09ca4ecc8838473239619a4042903700b247343478fc102b212343f54473a38e133c23944b980de4eba239c085206e12f48c191c701de421426291ad005e1afc25c91b927b211cc02391530cee1a5c95e84e527d51a5e02391530012024446f88e7268e20cc9d0915e88e7021481b84bd2306471c0779085098a46b401786bf097246e49ec91cd0d2e01649ee915f055a07ec444888d244e23b4247857f27d6139423985570c6e16c29f5c6370a754f760429037098a46b401784b923724f6404880710436454c33b93a1110649cc95e84e501be4bac0d8853aa74319dc0429037005e076c0ec832b04ba238488393dd2741131633e84c5054149c602692708543012415053e9a6a24af42f8854727cf13c447f88c8a6871a649a146bf8d7e43129f2c57f24694f7e19e93de8d7f021481b84bd01da460a25ec6bf09794f6e07490c48d7f12848e3877b279d12f68e6822122be1a6411b919b045a454c0429037097a421401486bf238e1dec07490c527b6237c0af9107099e18dc9b58543235a13949f1c67725794f6e3a581fb271e4f6a25cc6a509714f860af919aa7bf19d40ed53db854649bc89546eb89be1baa9a0c31d07411afe042903700ae08848af44bda39a021481b82370442466c8af805702ba057c35f912b220e431425e804523724d044aa53d9810a40dc9a084a5009246b29e7c6370a814f0e0c480b8a73b01bc9e146bf8122021481b815d02be44ac88381a3008a062435f5397834644aa09fc13f225512e625c836ca6cf021481b815d02b2466c1ab9106a683021481b84a1094a4d9a269c62d037d04fe0ac9106810b04fc04291b900da12fc9bb408589a6466c042869326810216269919b010a4d0611d91ca810b04fc01e84d3233602148c19341002601ac033915f218a475c444887d238e13441179153272e128c8d6850708fe02f42bb825d220e00dc4945397810a460c9e7934100d6457c03390c523ae1d2c4a48920a68304fc01e9397010d04fe269919b010a460c8429341225608bc11d822322a6472c8af826900661a54030892910f61d2c9b290c500ce4e7425084bf027e46e29cec4d32336088c8af808523064d0489580610476472c34a822f22a642140198269125221ec3a59365218a019c0fd82a327074b340435341a10a134c8cd8085230608bc11d822322a6472c8af866b0d2a4e7c43d874b23ae43148e384d126824dfe4be91b8a4d74af490e86baa49301ac9bb44d3a492457c9bf91cb09a64e0c34f926aa7074e749c1539f806609a40ec539da73e454c33a867727394e7e9bf823323954e0e9bf91cb2492457c9c1912b271e222443e939f0466454a9cfd37f23964e7c8d6933926d6473c883833f27b14e7e042918300764f740ed81d9220e0cac19e8269239e42142bc92a0a7074dfc8e58085230649248af84bd237201949cf90c526ca222443e93db235a08cc8a993dd0076441c0ed803f02064e0a9eec0390676076a9edd37f23964ce49b591cf220e08cc19f915327b300dc0ed539fa6fe472c25e91b909a649248af934180ca01a40429183010e002c0138041007a454c842826903b24d0443d538f80c20dd498c537f810a460c924915f0d2a4e3c8dc806d097e4e7c9e786b912921d2c9bf806122564f4e2cc926ca79f19a4333939da35a4ce48e7537f8d2a07ec156937ea71f49248af8695010a460c032938f235a4ce426591cf0cce4e749e5c74b12924f263b286b8a71f49248af80650d2a3f0433484a3263607f41ba912b091a01a423a8103220d49269cb9248a65f245446552498432454c924833b271e441a924c22723964db40218041235a454c334806b278e4cbc92491b8a78f00ec25181db24ee4c6a997c4a1097e132c8dc91ad263600ec997894aa78b105c90353bb90fa252c35d53b791ce20cc0ed53a392924ae49a6857f091d4e86112919aa73f1d6c9bf5375831206e29b3d1c7235a19f4150535b8082021a34dc3e3053902169ad8235233602149b39107047208ac8e591530d2a4ad43359374810b0214862805d26ce) (ReplayFast.packedGroup 6 0x9daa11c303284550ae20380a5030950a68d0902b094a46ba9c3c76b270d509e30387b7283d5096135834ca847080416f5421840e0e8a962c5f30f46200c962941ca83f1084404541d8a8e159a04ac0950bc93f0e2fb8fc327e54fbe30693ee85d30fec174941c85c71a240f742df85c60f8c16f541d849609e2a0dc7170a2950662a388c6a82f08041d154158cfe07baa09c73f057d40061249000a82317fc91451eb8e7e47ac408540f8f460d1aa06c4152451068631284370fa20682a05c2ed04961be40558278a81322944bd839ea80f02741395405857e228c297540384be0d0a8eec075248106860a0881123ba0682a00d3fd057d4ffe42888b507054ff643b88a0a42f485c1a253fb83e208fa9fcc6890d0a20329fbc313075a24361a388a7115e230c48685c30acd4fd612582ed04f14fce37e93f18bee200a9f7c42124514fb646d8902a7c3224c45493e0a7d71b5c12353e989b213c29f0c27907a20d1a9eec7b910114f6e2dd8566a7b3083498653d58e2a1c24330534f883e4d3a9e7c1dd06c54ede18e8366a767175428d53af8d064e9a9d4c20707394e5e2ed851aa6ff107c9b3c5ff10114d5e0f88384a6ab22dc439534f8bfe48d299ec86d12354a160ee8364a4f30f841b3526989b214ba92ac2a5070948d638c9228a397494429751c78d5e4c7a8dcc6230282122492981a0a33704540c15183a42e0d1a8afc3e30531454e2de84f0a2571bf45cc510d88760b82883c3131185431619a827aa10b3fc42765037880217c4055811d030d40060f882dc9147228c4874ff191fe21a2491c923132d262646789889f8b138c2f24fc3930e23fc2784fc184aa1c922afc20105b5142e03b925e898302a406782eb033e11de07a8265909621d202ac05504ca01940318ff084cb015480080611fed015602a805700b2443209ac4c124d1021609a8265010a471c3b793ce84df1a7c0fd4265810a133c8e34085810a09bc8dc421d820a0ca2042c085206e472c253821d04ca454a166c071267909fe0d1806f24a9099613f8085206e09948c180ef210a471c02382cd002a01bc895936702b24f5488342cd84fe02440238fc51f864ebc06f912b272e4d9c88381890a16041c093426584fe021481b8229042a466c8af815d02be44ac883806f218908768e5866b04de46e410e827f00de44ac038915f010a40dc253805908ed08760429037239609bc8dc84a70d26016413f82cd210a03bc10e915f04ca21ec3a592b9227e123c2bf813b269a44aa10ec085206e03bc8c1827f026a4cf416c821d23360574895855f12890b3604281cf04fe04d4048934f04820b64070426f826a09fc8e784b7238d09968e58085206e00b4494826504de097433581db026a09fc8c182cd039e03143988fc103e21a5412192350e96252435d875108ae0c3a91ac69500ae454498c8313085a215615f889f10a9473e039886a82af068c0ab51ad8ac24a12862c1030d3e021481b805704fe068c9e692410afe0dbc93c492b9186229c1a345938cd21af2145c0770b32054a13fd0c5010a40dc0749085051603b48c1827f031201148e392350b2646b40178fc51f8618dc0dc81bf087a11541fa8105125604a409391cf0aae0cac1a8867326a24edc8a95235810a40dc2c991ad0952472c8e381350ede12849e74593a18a164c8428135010a40dc0769183238e18dc3b99234a4fb230c4488278a4d71dcc3a44593810a4f6c81b428ba20e021481b93e1220e1fd48e585932306021481b802b0516457c8628053026a03a484291c708ae18dc3b981bf246a46b429f86690952139405b92bd061e237c151874b22a148d62619354891b1a2c24651cd8b3248d22c9c0850b2640da82ec3f50fd71e3c194472f809211fa360c4b30d810a2e04290370516460c2c9c0ed218911ce3b2914e872f1a2c0278484812b025482e439384b60fd2145d0c5026a0b2c3568085206e3f147e180e9210a471c3b993e9225601d410e924723360e5c1c9815f0516441c187827f24f904fe253931a826b1fac09a912b010a40dc9ab8085206e04fc842859301d243144a491cd08e6472c397915326fe49ac8c1537f8cd61a3c3ad93bb273d1fae8e6859308e6472c39791530cd61a3c3f5472f826a44ac04290370e5e4d5e02b805922be46e48e386b311d11cbe0429037027e421423991cb239a03a407791c7218a460c3ac926b12921cba935c1352256473423991cb0d1e1d2c442926f06de0b2498c915e826b021481b813f210a04d48a9815d01de4f72397c593239a11cc8e5868f0d76453c3318667235a473c2618575091b013c9d34135810a40dc2c9813f210a473423991cb0d1e19ac8e3848d23721fac22e81c100aa00a44a5894910fa4ae4494848f026a027c415448d88e6472c3358593010a40dc09f90850052473434784b7091a46b431b85410a761d44272926a8b271cbc2c9912a8e5f11cc8e58085206e471c253937e8b27128423991cb010a40dc8e384a7237212a48d68fc51f86056488385770c6e3c4c2d884f70a06163e2c9858f0bc9123604290371f8a3f0c07490c500e618dc92f86350a76164c2c784f70bc904fe23991cb010a40dc24684a1094e12a48e391b9235a012428384bd08fe19142bb88e9027d12362468085206e014402a805322564ea4862448d88e6472c9d991530cd6)))) (q (q (ReplayFast.packedGroup 6 0x1c4972474987de0f940bb82dd01c6177a27fce310bb23e9c07386790dc21da474787250e4e143414984ff1f4e143435087690dc21d241518e9305b2177a749cfa70a1a139402c8f27298e09bc90293e289ff01ec27f4e8f9f4e38c4292817502f602ec39180b89253006496f45d99e86039c2678fa70bb2143471845d99f4e039c3ba8e8e8a4b0024a3980450bb23b1c0738525044a3cda292c0e700f614922ecc0e712523a4c1128e9702be0024a3980450bb13a5e0768e9e9d2700240b594729d1f18dc2a1492992523e9c07389830012516c0768e9892533e9c07388831252260e3b4898291df1a7c477492983e20024a2d85de91070024a3984cf1105223e7bf84a51f21220e3ba850d0a7914960049473008e517a073c07b1f4e38c407384a10426149425384a929163de44738009008a51ea419c1c7008e0092073c0e70a4b38c47a381770a4a002407692e51d5d14967d394b51f41141e02484bd8a264ba2073c0e71c62149441984bd125220cc232848729520124a428f7e897b38c4073852508ca12f4a548049008a011c79d8f870eb6141a25ece3101ce14944198fa702f205ec441927b097a016c7d58f431e4e19ac4474883a4363cec0768ea2897b1a0c25e48339f4e531c00492e88a4b039c7188fa70a4a002403994b51065149644180e70a4a24a674789292436177a494cfa707de0f944944e8f9f4e0fbc1f28f431253515ca5e4525910619a4718807b0a4a3d0c47380470481239ea5a8fa68a4b486c0768e990a4a223e02b89649107039c2328e312952011c441807900f60fbc0ba83e502ee486c170888f048e0eec0db488380f2517479188339e86177e0768eaa8bb33b1c0768e8e8a4b178c2ec85d10bbe525a283c1771e1a3b443358f870d1e1aec4a5887d256a05647ad93251dd905ae0bb92e481cf38c4283816b01ce009c01794c91f4d039e03d8fa702ea05ec07380bb296a02e4419825d0526239c29284fe9067139444146bf852602e2073cfa70012011441986bf09ca039c9138883a982531a419c047008a002412e80e710fa24a40768e9681cf039c0bc817711d603b44198693091e15fc90d814f1d1e05647494833a4363a9a073c17b02ee016402b805301cd1afe0ba80be82d73cfc02c8fa702ea05eca628fa702d63c3a292c833125105ae349809d02d605d4024804728f23cec7828525017e0974494887b11064ae493992db091e4af426c861b0d7d14967d3850d1e85141e7188fa70a0e3cfc7a780591e1e009c2924f0fa96a3d0a292c693013a3e9c0b581750092011c79d8f051e86143405f825d125221ec44192b924e61492283cfa70bc617642e885df01da141c7878eb31f56530ca5a4f0f8d263e9c0ba875b1e1e531c97480bf004e0124023825d1e1a19ac9dd4f0f8d26016404e816b005e4dc44a58949244e4ae4292d2db091e149429086be8a0f3e9c0ba8f991f221434a5a8507017e009c0238f7904ba3c3c9b892771251532697494c78a1a144c7bf54c5804e00bc0168f3b1e0a144c14980c0a987002490d47ab8e964ae43d5913ea98319a495e54bf85461d3a9c3c645270d12c625894baa97b1b84355876b0e9152ee28284c8a97320bc9eb54b781a23aaaa5ac50d25d152ce3bb86790e5152c60bc817b0cb2196c01254af80764f8c473883303b1141e024850725d152b61f783dd02ea05ec05d80bf008e0a62a55c4a525b552a60bc817b039201e401254a7807a02eaa52c5e302ea17440bd80bf0172012428a54a38c4a067aa50c6650d75527e7a18fab26863c9aa4eceab1d0603a472a548d82ea05dc0db546b8fe62022a32d48d1cb138c6a4e946b293e38c4a349464a93f5274a35817502ee03bca338e54a93b51aca39806728d23aac0758e82a9372edc0698c0aa8e705d40bb81b90c6e526a515c5271455131e3418043098e51ca962c11b2589516e1f783e528b5526e741946b01d6486c75554999dae05647795497a4363acaa4ac7ad0f2d06ee0ba81770375524e3d68808a8b70b74a2d4e7b805200bc73d549187720d9aa47c3dd0ba251c2a1ec04b2879296e1bb844b14b5523672784a31c95522e72a84a91efd52264a586b8a90f1aac3a254859e463de2a3dced102b251ec7764e97a4363a5aa41c06512c9520602c848ea8ff05e40ba804b025151f637092d2a8f705e40bb8599029d51e6334866b1e76013c78254778d221af2a3ac683098651ce2828480a8e31fbc404546f8f6e2022a36c64f0e5951aea348f429e6f057c79b4c67962e029c6334fa79f4e51a60ba817728cf18dc0dc546581de3a0aa31c4e909524af2791c6ab23fd039e75380e71e45518640b8c62a8bf1fd411e545d82f605dc073c2d901cd256e4ad927325794c961c89324a8b705ec0bb80e6a8b31b6426a5457a4360b6aa2ac0a714294eee9dd8928a8a704e40cd5451849609e493e8891131a2264408837d05791f06302841b0f81513e0558184a89b1c1c3898660a8971084306941f24521eb4a1a44918daa1f642488743040a1ad2a24c8b711a9511e3fe86e70bc951160e581c905b5510e2f7919aa88305140a48024a87f185c0b685ef118950f61b082e2a877095c170543988c6119c28a54378bd64fa2a1ac7110e0a1982a19c7170a3950c62f7942aa85f213c49f542d8d0e49c49d3827d8166064a13bc27d0796) (q (ReplayFast.packedGroup 6 0x1b5c18481dd047d541618888c2aa0710cc0cf550181a636aa8f7c179063e47baa7fc3d10719536e06d94da93132624a27427d824609f2a7ec23f00d6091aa7dc1cf06c553e606982eb0bf625caa7bc2e929eb225443454f3a5be2d4aa78d4d50cc2092c51954ef83ca0da2a76d169100245b204ac191016e0252307c60f0bc953ae08f8123004911ee23d8518a5f3106497c544f8bee1bf4a2754e98a8e171aa73c0cf1841539617782f719e551fe1b3836528fe0fd29e0c0452781538e04e8e3aa9c307741b454df87d20f6c1f792fca9bb0fa41ed8364a9b7036401254d99b0204e45ee54d786421e5aa5cd4b91e75535650d8a1f0cc1534e5768af10cc1534637b8c74a99f1474261851aa8233824a088c20a99b17dc2fd8b78a9970c7c01254c98f7a1fdaa63cf1708665002a62c5f323ca200aa61c8ff27d236aaa5ec60b032552961fa94a50bc952d610180db05bd529626f84e104b5178e2e885e3294a146a97ed20925fa0fd2a58c2ef05e630caa57c6d90efd52ae36c8784a953077412054a18daa1e0aa4fc32107e9525e067819ea9232e244198deca9170fd490482550cc15216a428ce101a22ee2a42c0cf01a63032a3dd1f925c551e68f0844ca8ef0124242545f8036054a3c8c7910cc1517605b81bea8b70344311819ea8af0bdc1798c90a64b180c9925453824a064aa27c0a927d149ee37e927aa86702a407a542d84aa1baaa0fc41d016e0a72a08c0d1033d4fce468844ca7c7073c11f53cd88820fd29e3c19120e14eee06982bea743050430f819ca6cb176c28a5325837e4c4e20b8125016e064a973c2570abd4b7e2fd942aa58b1984947820f073d4ad60f28660a5571ff437283f4a51f1f5c3ed8660a50b04ec0b3527b815209e293bc07b01f149ce4678896a437073c1888364a2a745448a9520d857e481644c88d0a40306fc0c483628ae70c742b951b983ba091a8d6c41705fe07ac8cdc2510531454e181877ea2a31d043a18660a26f10bc8dc44c188661302749c3031d25392e21d8e4a9f631a54a504fab8cee4f1a7d3c4a325cd3b463df8ed09d471a1c7514e7b85fe39ea7d0c61323e93e6633394769f230164a554f87880a4b127bfc61f28a53de630494329eb7100c8cd4f4f882e4a127a3c06f27993d0e02b93a09e7f01749b2485382e2214a420c171108104060b88100907b05c441e482582e62092047c173011d20fe0b9883e9ddb101c7764e418836390271dc40b1c7509be032826e9e7700e48d64f3788124fca360c04d0d8105562328154925f018c49745df8d0a177a2ecc3550bb1149634385249e4f1054a084f0f8c1a507a4bdc07912f53c3602791369ddb17e4a274ed78992084c14b4ed1863a0494a484ec78be6045c20581829d5f08049864eab8fae1f6ca264ea787f60bcc2264ea388fa3a7e305942c9d3317d4a1548338bf220ca74bc251083a0a5c14c80b1015a0094749c203047e08f43b4806705bd3a3e73d86610ff60c848f74e7b840a1d0c90a4e6ba5560672730c19f04ca03da72cc61f02720672727c2f512e5392e182920108b13916218920c8abf10fc2af45c789b217c42e34e418f72201a71dc5fb030925561f183d706121c6c14e492181ea211442391df11f6454c0cf48ef80e24bca473c7231015220e31681bc9067029c0c2474986c6047c97146bf86e20aea2efc047052607ba287c4fd0a1e17921c5c68128f90e261c583cd0711066e31192530335176608287ea8af7015c8a84525809a15ea283c069250105ee0bc817b1065132e3709486844b08a41b3416ba51e07ea018c5050e4900ae015803100da12fc112402b805651a472a4031a8d200c40158e54806305ac11294691f2251a403380311d55039e354874e806305ac07394691e8601ac03480510a4a3e9c0ba817b006238c410980b901761d247bf825d09ca141a018c45d1f4e128c7bf8f271de61a0c96182130386475c2bb8e83111200c476b40e7a8d2039c7d04225a6ee51ca0b5c0e7044a132c268852502d63e82292c009007a51ca0b5c5251f4e05d40bd86bf02d514960b584a102ea05ec05d84e5017209747bf85078cd252bc02d44ff80ca23ba25ec06512a90896073802b1f4e38c47278e59044a141c26a42258d2600ac7188e410942130c72586691f4e14340ba94b5017e011c12e8e3b097a21f44a5892082d7020ca3940e78db600ac1ee83e507d6039c0b5821b291e1fbc113822506ca39047308e3b1c8a116419e844b1a2e204c68c416b9f4e260c718816b001205d40bd84ff04ba02e227fcfa702d6002402894b504263e9c0ba817b01720a4c02d8f7f097a21ec3a5949e897b00ec33b81d882d700ac7d3947302d600f44418e5482d73e9ca3980e70cf200aca58948f0e4a14340b540e79f4e1dd401580e702d751cc9bb8e5481cf3e9c0048e3102ea05ec05c871b017500ae7d3802b01ce1284a34888f042638c2073ce3101ce01cc0b540e79f4e119429294a901ce0fbc1f282db097a119401584a109fe3eac0aa880f1f6113fe7d38525296900ae292802b11ce38c2015c02b1f2238c427f816b0bbe176227fc5d900e6177a25ec6a5262500ae07384ff005200ac25e8e7b26d639aa25ecfa70a4a13fc016802f1d1e12f47864e8f9f4e14943a4c17502f61afa27fc5251f4e38c4a5a84ff1c6217643a485df02ee) (ReplayFast.packedGroup 6 0xc660dc843d2a164914af680a5080e092c0b6863d2bba103c3cc832b0bf64b7c431886910ce1efc44c8895122a250413c827315de2bac70a95a30df6073c21a941d1186386c188836306320aecac981f100f6020412186db1bb90c6631480c50196031c0d6814b2566563c0138319257f4afc0ed55ed8c7a578298ec4091e6e4c7493d5245861a4912af5c629029606b2922c1b9087a4912af4c0d318f9542e0dc843d081e1e6431e95e52a15579e39b94c6abcb0c3422c5491880e3a64a4855e390262e52af0cc932bbf204c64855dd85e20bac64855db8dae1e12aecd4f504e51afe438887510a2227c35f550b99ea2cc46198cf32a1617ec20586f7201f21b480755d7ab2233d2aeac0a52b2519ee340867b0ef9574e64980a5172d57460b68398ab9f21a444a8276ab97218c21a91df292d18f631e95cb2b9e3c3aa7ec0ad051a53f401255cf8f7218f2ae6c0d301e9572e8af81beab931ac43fb55c789e257162e08566ab87151c735c61f1cd5570612882fb053156fe07a958d057d56ce2fa95b2ab7b039435a55bba7de06faa3dc1a7028e050ca3d55b99e1e06faadbc42f1cc156d62fa83fd2b67045c0c151e1a3c2525aad8c06700d60b6aad7c44103794dd60749004a2bf105c18383c108b207741e08307082e0f841f1843d26e93c568af8458869f1fe420b860d1e1e4fbc1ad834f1e2a064aad6c53f260956ae6738b3119da56a608b941cab4f12141cb8049052d569621d82fd08b107a620b81e90cd555ee32986590e891d9e3dc8e410dda1d9c27886b70b7a55ec3fb55a3972a045c70a55a1887a1162acfc629029206b2ac3c7190efd560e5ca8735166155ce0538180a403102c4195011a02221ca353c40b23d918f631e86a72b0518f61e286a70c7a0f8c1f0841703ba48048fe46a78c7a113c31e86a7087a0f8c1f084172ae555de2a787d50f62535aab9c1dd26e91a9e228863daaee18f4ac38a83150e1a9cab995772549561e17d86a6aae7094420b81dd05321bb40159572ab0b128c81255778d4e0bf420b901d878211627ffc31d07393fce80e8ff307023ffa8f4c08102cd42564398081202321740b346a7878a1a9a807c98b10051d268088801201d1a9eac2863d082e55dc5438a832b0e0774353831d040e0d8c0df81230e911a9eabb81bd0c7a55dc6608d55085a5614ac381dd03e2425412386a7248e01c403a81ad0c5236ac6dc87d123d20bc436b8dbeab0f18f4abb959f1aaa06f418e839d15062a1cac3559f8c7a55dc660958503ba08f40de9095aaba18f45418a87037e1d24033808300da01a40d68d950c5236ac6dc80d3091204ec84a474983ba105c3a45577ab0a105c22c4749aaee47f41f48748ab3b1b1c3305533a90a54caacdd0a5128e4442accc3e9052d55760ee8417007e00f4aae53138c0e4c4aacbc3f50bc2026aacac00b01b9564e71d91d301e156464098cf2ab1f204c6c3558d90722282ac5c73f1c110d461a883f4ab13244ca0e51e98e7e1884aaa91e91021561e0a38143037e05dc20b958725c600941fa80ad0bc2068c04d5587882e07a40918362ab0b0c1cac1c309254955de0589576ab0302046ca557f80d2054aabec39f2af71f1c4085511819e525c39a951110e955e610782dcaaef105c0c480ad29960d8a9bac36326ea47f2abac4a10d7955ce34787091d1d55c6123823f00d64bcaab7c247047e4cb6035932caadb00fc1b4463d888e18f2aafd5150cc24a3ca8cc209073d4ea60a393a8a35b0e1c4acc8b310b118f631e92a490ff54640b1463d837e05d420b863d04a20bfc40b8af515f21a3c0ee82990e123a3c1f083c51d2e047c1b1468f8e2a46b2335c0b1052d18f63a881bf082e0974195881715ea2be467a82ef03ba0c241e286d72a0e091c035863d075e557c6c4463da262459c33581d710fe220443e895912d6252c35c863d0c7e1a34348868f0e021e9c923916f22d645a48b687d7071555ae09881acaad3203c1c255558e7e5552ab3c0d31c1555963ee814b0741558e09b8386aac301ec04082410db2377aaafc31d04123d3c1b187b10246047c9ea92e3053155768fe83e906c554f605b953ca8a7181ca29555b8c4a4ac2aacc24f0e720af2aabc0d301ed555606982c0a5af04ec3e883888f534b5c3d45553863e0d92aa8c6c70481553e39a9400aa9b2e9ca4b8c32aa971c64720554990ca05faaa3c1cf00f6091aaa2c6ed22a5550e052816d2a8609cc0e7836306d20c443df88c31c2e218c74c554382da224444b88c323b20c4474c83670f7e385aa7dd4fb04e555063e38731102154fe04e953d83ba0c2414d553b8f723c3aa9cc09d0152064c3058dfaa9df1ef4a7755378e360a6aa9ad45b01a211da490c5f1124154ce07190a4aa631c649f7552fa6fa20caa96c1e306c554ae0e78364a7771c5c405520599264eec9028ea6aa531c6c14c552787fa20ca9ddccf51926382c12593baaa4b08041cf55238852516aa90c50d0a75547e42588d70899547636b877eaa370734a65551982620e829d9c5c92765545e1f08362aa2b1ff412a83f483d7105c0f587bd06c9525e3129496a80f1064449885124f60c44a038df8aa271bdc1258274aa23227c16054e7a9ce33caa87c0b7297954369288530a80f0d8c30581cf280e064aa85cc3325be2cc2a79d4f318a55426244852aaa0f))) (q (ReplayFast.packedGroup 6 0x4dc95887c710e221cc449885d116e058c03d80ef048a09ec0f894fe8583035c029807f083206bc4af82c11772092c21a86d70fee1f1ca428c0d108b18848f542c180a610640d7807f01ae257c160824b086a033c18688448583014c20c807f0c4a10dc186845908720b024b0c0a90dfa09da0b0c87310ba05824afc2e705d611645dc842308721894160ccb10dae1fdc958877f0f8e21dc39889971021035e31e8c3300a606bc5d384332a9a21dc4cb862500fe1b5c3fb87c72bf101fe06b86ed00a601fc0d782c105d6092c4af8c23081225844bf8e9f9132504c60649618f32200c2f987bf1829257e029841900fe18f406b86ed0582092c17584350f32033c4af809d0152514c186949710e221d48f2889f057607c44b0860b032650f436b823e92c337b46fd85f30812200a4afc0cf04960bac21a895f292e0c3443888751126212c44f827701e20aec0e781f12ac1257e2048279112222548ef8987033e16cc40142c180fe014c20c81af086a035c376863d0f32324c5d380cf2a9a1894438887510e6479444f883710ba0b0404e9453190a17cc40183cb12be0aec0f8830d0dae091403d8e6092bf02740d78ba70c4a033c17380ef08b210e4629813712be182c0c9811102c5257e63a8c7d12431cfc934484188da158c2e084ea8b2308fc123806b248d0b0603f8053035e10d431e954d10ea212c5d380cf01ea01fc0298419035e10d431e954d10ee265c43988b710ea227c43891e511f62e9c0678c9301ae1bb43cc817505ce11641f3843918a604dc3df86d7190a17cc40183cb07920b043058591032650f411f81f10586203c1c64591974e189428685010f061cc416188110342038c1bb8c8b0b22424a160c6ed2a8631d206bc0530832035c04e81af0c7a210416080a91242300c3058193287a038ca42830d215209c484f4921861a01fc1608841019e092c21a88458dae1dfca4b873128010b06420807f086a18f40298419035e553443b899710ea227c5d380cf061a2e9c31284590872314c36b877f0e62204416080e306ee4292420c07f00a610640d7843501ae0274a29863d05ce0bac0758459174e10e4aa6862518a621d436b88370efe1cc40d08c7d191614bc26b84d90b4e31d474f860b0a39035e186805300fe06bc06b431984964c7206bc4350c7a035c18c824b0dae1dfc39894852b7d0c6621a8ba7019e11dca4b40d7886a18f417586d7174e1dfc06794970c4a1cc443a8c7d109620dc29780f309b2020463a92ad18d501fe67a807f0dda18f4619840900a610640d7830d17721e6422c843919621efcaad8ce7298a21c203fc63d00a610640d7807f01ae0274a298ce70be630cc0548cd7013a10245dc879919c2038ca42831904e2200c4bf91df0ecf10dca2d43198c16064ca1e830d213d035e186807f0c7a30cc3cc8053083211640d78439177232c4aad887110ea47944258f3719ae4ab46658081290a03c203fc63d186610243cc805308320b9c22c81af08722ee4658955b0f7e21c443a8ce723ca212c2f98f371006521466b826d01e64ab40408cca80a706fc02991ed0632106c404860916f224845ca863d163e02a405f85e7100e1bb43e08b8916620bac3fc84350e6a035c585843d12c20c4403f907320de1b849c3874680ff18f458f80a905d61f045c484350e6a273c4e5832b28fe211444888f912be03d407c827709e213bc3b380cb018e01fc0ae815f0b8211bc4c98841257d51fe31e8b1f04960bac727c8992a0928c613c927d112e1714516c8cf09e125861b2947f03ca1b943944921861a47b420d884388b210f40dc413d85de0bac6304053837e18f4a9580532bba47b420d83190f82201c40486ed0bce1824a488c9118ea029c31e87c1190a10d439a81172ae6218c434898d11fe25843b340d7819e2482046c6ed0df220343048cd680a718f4619952b19e60bd40528407146228b48f6841b06320cac3e088071012339c37685e70c123a6466b886310d2212c44a88ff1c9e13c407c84ef04f209dc9f485c1011a014c016846f07a2073c1b4836502220c7465881db10f6210c00380d7027a0402a95d1ed08360c643e0880727761bb4a9595d92923101c05282eb04965244af9d4f504f15766a95831923da106c40485e7100e1bb49dd863d086a576443895e52a99576631e8c75014e23ecaa1d3e918f954ae18c91ed083620242f388070dda4eec3e0863d1866335c052949110d223fc9f48ce0a3db47b40df524583e20e7a8f6d1ed248a3772a82d413170147b60df95f3081e0c6431e92452bba541418e836506ce073c08891ed1926574c20395d8a3db577420591ed10d22254aef80a5049609caa82c63d2be64914aee840f063257f412595051b1210b4052840702da550c088817f10c621a44618895062254ac139550584960294203863d2bba05b496f886310d222541398941039e361c1b2842d2a0957f631e92452bc157ee03d808104861b6c63555d9849657640bf55f990221cfc63e55f7885a2264afad55518f957ce92295d6abe31f842cd95ef8c5206b2af2c43d2bc90c6618c81beabdb504c6d555a38dae1df2a09c43501a6504a18cc7b90631564e433885d02c5559e37483f4aa1702046354319a48a0c646eed5e3172d0c6631e950b248a5774af6824b014a0c6471084350e6a56fc18c95672a15) (q (ReplayFast.packedGroup 6 0x2626a6c863d827604dc60d41ed8222064a091c0532bb255340f6863d15ea2be40de92bf024518f640b863c82474a9c18e8989087e10640ba83670246047c0c6818925ae3abc0d181a70abe0fc48fc52d7804a536c12b9596a57f0c7420c843f02ea4decac652a7887e0724a2281a31ffd18f6aec954d03da014c0de831d13122a0c5438419087e05d49bd958d06ce048c08f94db0c7926260a393d88c7b4b9c01241ed83da553495242118d021c9a0f6d6052a9a5764029863d04220c441f481ed192636246e0842505e606f41d78ea711a2235c459884b13120b6c0f892d70706387409895ee931318f46498053018a06aca62831f07da0734272827d254e536a0f6c2112a9a5814aec8989257e014c0de83212c1a014c3a1831f064207348a886cd03da536caf841ed824607b41b452bf931255340de8211063e0fa40e696052bb2014c40b82e1150e536c09181e306d1262602982112a9a0c843de960b04221e6402983e92a9a06f4b0295d90c7a0b8440b831f039a31845438dab29b609f46d089891e6d0b4636195c884235814aa695d9083205d4029863d04222bd457c8c931b12370421283fb05e606f41d78f391d4e0fd446988d50492224c42e92bf20c654e40888123023e536c85280e902d10846b02954d2bb2014c0de821128760b4432e960d8c96582a168d54d2bb206f4b02821108320d9ca1d8053023e048c902817506ca071ca6d874305a2192436695f1abe25322168c74306ca071c9bd86610dae55dca4f825705a216c4aff8024a877581c20c8365038e0d9c08f812300a6536ca1d82df04060092108d54d00a61ef43d882112c175824b039150ac13205c5414211abb255340de8053083258140ba937b0c7a0844b03c817150d0846b0187b10f7a106433086c30efe1e0c396850d0a1209f40c9811f29b650ec16f821100495816aa6939900a5580e0e581c905b958068b4913104e2418aaffc083048957f63428726abf3081416f55d9aa9a06faadfc7d11021563618e87bd0f624b129bdc7fd26f55596167930caac3193c393554f828e050c012554d80a6550e207923aaa5b052c645552b885e516aa4fc7fb293d544e022804706d1540620d93dca9ff4c0c58f80a718e953ee188927ca35b46b40b350a7a016429c0749068a607029498154cf818a55aaa62d4331bf509f6305841904f952c6ac6955680a70f1402954918aa21792a44c419024654b2a3fc37902c5501e0f8839ca80321cc9e6c85d02c94ea63cc811128394be62209564a56b2acc55b8024a54f05d48fc860b156d48163df92f8a3d72ee4aad8cb09d3f324c1758cf480a73a7c0295119834e18ea88bc441073d01fe9c38daa80a701fc95292a700a647ac31e807f027a445c1258435102e446470551eba54e014c03f863d027a445c12584351b564466069862123d61f1c1aac6d70fed014e03f92a500fe4ad46e08af915ea4a9c21a863d00a604f488c9117049610643df87b1279a182ca00819306aa048c08f8e0b01a61cfc31091eb240a1f1c1d78d8908820e840a5839f2752082401285b1289a1384a67540180a601fc6e083fb086a092c31e813d1c161cfca09920511360ebc4498d89063a4afa9e6c24b0c7a04f46fd8e0b270f10d4069873f0c421364a0252bf883202740c494faa56b18f4029807f027a4a9c88b879904964c7495f88170f7e1e6420c8db31b4217cc3058193022236aca09889b1142244c41c941d1b724ad4aab52bf813a062440b824b08121064a808dab2826092c44d889304e6073c1b1831d1aaa10d4310941323d622843e888391b7203c495ac5a72b014a9e9538cf4a55711049d452a780fe205c660521b863a4f328f6c0d7292d04f6a58813d1981446603f81bca22f3184854c817192541ce12595e680ff01fc74fd53b00a53826a098c7c838b049497c836906424ad203fc07f00a606bc31e95e1038a33d4611895f9c421afe175824b06fb10d4067837c838b014c0d7807f254e014c20c807f038a1afc21a863d2bc2092c175840902de257ca4b88711126214490d951292bf092c175949710ea227c4b046bf80fe56420e2c07f00a606bc0e282c1a54e308a0e2c63d00fe5784aeb82eb049610d406782c1038a38841bed54f292d071606784350c7a578412582eb02de1e64029841902ea10240e2831d292e21c443a8913113e0aec0f8839f1026501c08881251c2a1f742f9941d1c350716af08409019e10d412582eb02de525cac7887110ea04dc35f8851113e0c440e2831b05760df44af868125561c9a4afc2eb049610d415f82bb0d32257c4a390b10dee2586a098e0892bf446488d86f70df61bc43f18aef1286522488b42c1819e10d412582eb292e21d444f82bf05821cd471042c1886a10e4a4b80cf04960bac0b784092b1e04dc35f84512b35035e43b83d480ff035c029807f083206bc16086ed12be2ee461182eb04961024186845907c20d940e782751d3e22424afc2c10dda035c029807f0832257c186845907c2108c21c836506ce073c08889610496525c43888751126227c13a84092826382a4b0ccf51962189409b92b10dae1fdc438887310ee1f1c449885d132e20444b081630e62335c04087830a6a332a4afc2c10dda035c029807f08320b9c175845919ea0f842118439081218941b2836719621b5c3fb81cf0222) (ReplayFast.packedGroup 6 0x4c748b68f0d05c6458402080470cd211e4802906311be01f404f800692c3512486a9303025615e4a768eab0fed21fe21e8e0884f70dfc15492df10d2225442580a508120f1c0298961061a1b5c93b8ca1022a53e413d83cf079a587c96f8869112a0294204937b067a4f6213dc30d0812029496f88691096225436b9277022a10f422c83d925f233b443388ab10c626340b68e4b04f6230c12f834b25f233b430e8a33145e1e643d187f719ce16b43e388110e621dfc3c18eab0a7509ee08a861d25be21b44c5886710ba21a444a8863131a029420483d1065a0cc413d8f370dda335c3bf87850a6a1cc4665881101021f1c43f4e4b822a4b7c43388ab10d2225405294251c9553e696f8869112a029420494492b9e53ce1e8832d04e549de175824b24ee09ca4b0c37f05524b7c434889510c6226405295d705d6092c4a0896085530f1c15452858402025c15a9416855310f41548c331c130c0422c83d907b63abc15ac1a30abd0aa60298c45163e100c2fd816d087a10d4aef830d0dae11641ec960d25f20454431886710da322c4c6885d115624544c5861d1c121e8c64285ad2a1605a415a83310551382630e941d10063214376877f0e6220443e383a1026216b4a8581628553263421a88c3055220443e383a10fee04c43cc81632a8e0d2a15ac053188a2c7cb06886311320ad41e88e08856b014c6228b1f2c1a219c45588691096218c44c898d022a1b5c21a840302da230c94287990f461fdc64287c70b5a2044a8582b501ed4a1621a8053188a2c7c201834b039e08fc0f895f486ff0f1c1bf9285163e577c0298c4518a60c4c201830d0dae58341d6811510ce22ac1a383430f32073cab887f6a50b0dfc02994f906fe0f1c942840919622d4ca7982eb049602944348895128209e41398d870dda073c36b830d2ade1dfa942c40906fe0f1c189928516620bac12583ad1bba10b41868f3527f7214444d9504a6af073c9fd528586260dfc1e395d1075a575c725c6d7061a587a2a5c40902da0e6496f437f878e0dfc6298053188a0c4c58f8403060258341d6811510c6219c45988ab068e0d0c3cc81cf2bbe1b5c3fb823f08621f1c9ab437f878e014c2a58d05087a0c0422c83db00a62d0c96f886710ba21a447f884b10c62634052959708621b5c6998621289e34ac1bf8e4b0e6220443e883791a8216842d38d3b1a42045c824c08102c5392e02982e10f06031429a80f3010234821bfc6d700a64b7c433885d10d222544258863014a05b4204830120920dfc725900e86ff10c44c680530dda098c956812f11863484398808110220dfc0b34e4b8dae10c4180845907b62634204879910021fdc3e38e4b10220f44398827b05c2073c062824700f603ca824c6d7060229245269449022e34ec824916d201e1eec3d79544a09310243cc88010fee09e43e383d11c95152e1e3904916a6578c1d6831308121b5c5c08621250a152c3e88b8f0b42169c5c48b6f023652d6040834702d2180e42f88ae8a970c0421e845907b62e0431083df075a10c418989cd13a210240bb8e4b114e23e41a38345289e046c0e78b79171208fc30181f1040a0e1445b899310221cc4170877f0f0606aca2684f90a954a161d683130f321e8c3fb8b890f8e16b42d08e4b16de2e3c42c8081250941261e395f120920eb4ac75049875a4b7c43488ff060210f46ba944f1ada18845318a67022a1b5c433885d112a212c431898d014a412480786ed26f64ab409783cd1ac61cc4040881101e61f1c06287f702c604c40d686290b621ebc3dd9150a6f7029480792df10ce22ac20495cf04d60d2a824c3ad1aea188436b84090f321e8c19e88010fee35ec13d87c70b5a16840aa83cf1022358c6c0873101021224a5a937b1fa24eac82455cfa5be219c45588691096029420495cf069649de0e79277048d573e19e95ceabe30f1c180962125be4764052816d0812014c08a944905ea361c18984312be2097c1ea562186024b7c43388ab10d2225405280530dae0454b0f9449284b58842049425201d58861e8840910024312725c431116626341c2881103e21cc4725561fa5be219c42e81152be2073c123807b02d158763cc87f6ac370c94b0cc7af225d0b161628096ac2f1bb495656158f8e3874b09c61d1021584608a817e88f714d423d560f84be512683188e121a92376a2488dca81f0474a07560d8bf63d6aa24d4490899581620185f5023a060a9d0c42f274157c620295f125bd573e05292df1002573aaf8c1152bb3219c4558342a6ab00fc00a81268283050430f838726aa067291dc30524755746125840925be10b4ae854f99a922d0c6508c4529f234caae4d21f068d565e029958d9026351aaa6c7bb0cc1403e2fd840b201e38eaa9cc01d001e02eaa90cb1f2b6632121b5d06f202e03a48564225844a0daa9bac0830b61048e83193752149014e091953b037e0f040295223801204a2029c0530876048c20d9222a9b30d9c02583648a97152c2f254c58026002405e54a38876488aa2bc01f002202e2a22c625086e0672a1dc43729455046610862528214f66400827aa6f71dfca908782a5cf398c4008e5ca57f1bf46fc412382464afc0298303254948c612b80af24614b5e05e8192a57f048c1808052a54f515c63082f51b7d048e1e28122a3c70b7416f825723c5))))) (q (q (q (ReplayFast.packedGroup 6 0xb54102962127a958ae17d8201087e4852b14c5530f2d4bbe21895bf0fa204ec97753bda77a08f2b13c7c50fed589612287f70f8a588e2d68086ac431fec19383f4ac3f0efc01283232abd585600d800d0175584e00d80baac2349a470155fb882253e2afbc3ad068503d617880f4abeb150c8b2437d85e20df2adfc61d2b7d01f603e81b8abe3046c5c455eb87563622473c41f11cd01f603e81beabd3071c0e4823eabcb191c3a755e3ac122bd2aefd4e505e236faaa0d5411a8d51be302946e866f0f441888336ab930474ae455d783be02d414d558bab1633cc3998ce0ab171cd4ac555d3860e57462089450ab9f0eb46c455ab86460e82ad0c6452abd01f603e8307087a565e208892aab071c5c402557d882a51428b6d1df22d9551e231846728ae3de238ec6090e3955161d58d8692c308fc4b082449c9f393c5f6552d877e54b47575541876236fa03ec07d037d54b6a0b83d92a431f6c994550b950e206c578408d8bf24fa203ec07d29fe0232a82d21f02fd53fe20a94f988760c0449554ed882a202238ec71d0f6a2012994c60910162024385871d2651023604681b8a8a310e4a24c3bb08b1509617a95dd19e5500e10483a2a7f71a9433053d987621132981c3d907414c063db8804a4ef00240704b959a2a206c6a3408d811a06fa1bfc4412bd50ac619d832f260209ca13dc40106fd03c60698972811b01f420a843d011a272c9e6845718662c7c0298c450806105408a827b18a60c4c1d680f129fe18244048799068e22bc8ec930281e3014c62283ad06260454aee8435080605b40bf886310d2219cafb88c3109622ac0f882b1068603c40e795fa84f7014c6228b1f087a105408a8c910e6a5774201816d02ee1fe493b94ff0c1220249ec827b04920fd419284150c12202458f8b950f6e246c4369520a7b3014c6228b1f0806218c981c7b72a4149de0298c45163e0454201817f10d2212caee95e901e92e5621e8415143e05dc3fc92090c12202c404870b0e3a1e643db8661251e321410485f5283a54b41d1427b9132263421a88c3057e0af418880c503e257ac1cf827b1915272e186892b878e1162046c3c700fa1054af2807d279a115c0468b3104960bac0298b43080201f44e58b5306260eb45ca930316621054029860916862d4c189843510121e643db8b43171204ac08d8ecb1255215e4558856972b560c5988435172a105493b824b24fa03947b449cb811a014c03e89cb260618240bb87f9082a10f4904880b10121c2c34086092b062d0c4e881770ff21eb43db928f0cc22e24095820902360e8c0d3814b0c7613e407290fe939702345ca8b3100a601f420a927704960bac5a18401139609e293bc6ed0df2202c5bc408d80fa02349bd9277279b0f1c20a95a0a6f710d42188cb0a4ef4dec22b9276a6f70b9c20a80531a8e32846828735279a092c052840702da09e4a2888970b664764a155277814a101c029937b19620c4c20a83ad022a05fc43388ab068e1e64404860924ed4dee173937a811b01f420a843d077611640528053011a4f6421a8ca0a7b30b9c1e78407082a10d4679811502fe21a444a82790dda1be44058cd6811b0b9c1dd80a5080e05b420a843d00a602346a38ca10e6a092c9e6827924fa224444b8311131a22648ec82bd285607c42d9957ca79b1bb437c880b1a55023621e83bb082a0294203805326f633cc08a817f10d2219c4258895122a03d406295eb279a202404685e70c12181413b80bf025656ac19e9044a79b1e643db8ce70bea56aa9bdc0a5080e05b4029824b2c221054431886911862254a79827904e61bb4199880b281a49de05f8605025641127a9c4370c4a0c0421d820107763d4c43b899708b20f641ed839f2a820b728b6c8d11d4d3d4e1dd8301086e1894a1d819d018a04c471fce3f0abd3b1639886ed0efd3a7e21788b323be0e0c0cc81f1018a0b6a727cdab1b72392e0688f7e9c7f0fa4757407d80fa06e2704d3cd10cd37761d683b11aa9230602288c080fb01f40df42a9884a3a9a03ec07d05511d26455940285532e5cae982a91b12014c6a48313078e100c0b68c930e92388418683ad022a05fca24886310ce22ac218834310ff097c461474980a6352464982f50e9233d418083ad022a51223a4c053085a324c1258d490626100c0b6811508f30e640bf42a9972e574c1e380531a92100c0b68c9310fe33d474f824b086a0aa4710830d022a51240bf837f90c621a4461889529e50aa612580531a92100c0b6843d0e6a0aa44319610855310d44c6889911860af418881f125f258541cf427b8f8e584a03ec37f055210241e3843d00a621fc13d8b3116863774175824b061a10d422c83d9255601f423c8749067e057c19d9505113621447a98f031c7e258602082e28e931b5c23c843504960bac0298b43139a274420489610f321e8c19e87f7171216b45b780811c124c0ca828eab11361d2442893ab1d89382612582eb04e6272e727889092c310d436b824b05d6014c5a184092a0a226c450889311524794428883924ee0d2c2dc8271100511e612582eb00a62d0c204832d06624c745bc950511362284449883904ea1bb49568b6f17020204aab4337873e07c415e407d886a1b5c12582eb00a62d0c4e689cf1396274420491671e6a25849fd811902360c5419983372262) (q (ReplayFast.packedGroup 6 0x588a160d41f0efe1e141be856e812b0c341e38413035e5144a7c937b0dae014c04a862509f621dc4cb82c10fee1f1c40887310efe0e2cab881ef0012010497982448717191434285908583104c186945129f20f1c36b805305020e2c160872d0cae193c3e285910c0e1652160c30d08265144a7c83c70dae0a0430582c10f8a19442c885958bbe50f40c942c18c161b5c1e3841329f20c34a2882c10f0615e40c985df2add0b06186841312560f9c0d782c089f74deca4b91ea87171b5c18687850efe104ca2894f9078e06bc49583e700a60a0427d85950c0e0e2a2cac30d08265144a7c83c70dae0a043c280530ade19442c8943d05c6011c0c9456f80a61f142d6853a89f7014c160838b8f8a0df632885948583182c0ba85a10af215bc31584fb03250a0632286890b2102560298bcb174e2ee45ee82eb0581020e0288095010606f206bc3bf1d5d020e03e842101060c1ca2893ef0e1a239c3768f0f0d021e64306805329f20f1ca37949326f6035c9bd83c700a60a045268a491796328468286610c4a0bc406795110d9207c48f395b685030f1c9bd838b0bb2189414082f10e6a0df4a4b951112be0f2c438887703e222a44cb881106ee299c5318d7b0cc2046c36493e306950a0666b8ce723d60a042f8887111f6244c2d388411995257e1e395328bb32ee45ee82f105830eb4a9940d79a8e30846c3955b29a6385418983ad026e21c443986c9023622a445b834926ae0e0a051c603068d020e9f78f0f084218343fc94f928de1eb4041937b078e1e640ba805301ae0b041c58cf30e6a257c0518ba7182a2f74200824b02360eb41a388a711863b2c7b485d90dc2209c1fa4cf3996230cc67391eb0802046c1d68aeb90e222a41a340a381ae0b041c5937b078e1e64aee873512be27fc22880a292bf0df4a4b83cb049621c46428c531152046c430c3ad068d028e60a8bdd02360eb40514827a642096c0c9873980164dca1c5c3d106262f741be8cb081af014c6a38d870626035a041c421087205d478783c729f24fbc34080830e521b84ac5948501c614fc85f42c180a631145e586bf19410a065dc8ce719da335c21b8e590be2046cac4887081af014c6488cf329ce351c6108401049610d4a1d816f01ad020e3fc92090f5a1a04029870b0106194c4ff8a3315e253c41be40838ff24824a37928f26521b2410483a32c8e042404185992b79020e0a785b10012020c0d4c2e30485025603e805100a60b041c593ef0e1a06bc5418a871e1e1a04210860d0ff205d4a4986610352110c12882fb040a0b6c16e83f50bb21fac0c9810d035602520d4cdbf19821cd4aef8f0f1a2a355418988e71bba4bbc6dc81a90fe6169cafa41a999824fbc787860d11ce36fc21087f902ea0a3414081930bb20fd40d480e52b5a36aa1c5c07d00a206bc16080531a2a4fbc78786810f321084306838a8a0302c40c9438b91ce36843868a83150e51bca4983bf251e36cc33085f10d9208241d18131029636e408d941d123621840b1807b048a0a2412142c180fa0144160807d035e36fc787842128de36ac39980531a2a35541898db318c210043cc8ddd02364bbc1a38db9115e217c198c5a72b0205a2160c1af1b7e2a0c0ba93ef1e1e1a043d6842128de014c22082c11b561ccc6d98a871a2a046c1989329034e0afa198cc611b421ca429f80a90dc243fc0c4907e834f08041df8f0f0f5a1084a3793ef0c1a1fe4a9693292a42052c0a186c9058a15542d8844102ea069c0d185e50a1e0b9491884f90a02132caa78193007e1352160cd1518c210049538dbf15062a1c37687f919820c3c12584350e6a0afc99486611b421b8437280a91e9a53ec1fa42bf877e1b241048245047e01040f740a3a2d64354370838b287a1d1c364823e80a301f4b2592a500fa104c02982c129f20f1c028830708b2514421180a319ea35247108d89019e0bc409b83ad2b35028e0b780532b225634ac780cf292e10141898137075a21c44398851116e0e0c152959a80a301f420994f905825784028895f19e9014640980a3257e1cac03e841329f2564421a95e104961024029958d284a0f1c160816f1bf20144054931d278e0cc493e40a380fa182c4098050813f21c443a8851113e0c4492282ba80a30b0403e841329f2564406784352bc2092c20480532b1a50941e3816f02ea2bac577949710e221d44498851113e0c441898317062a0afc15d958f0e7a1ce40f88439073a0e7c3ee8945104e53cc196809d0146027c13a81930df64c2c32180511061209e18b831108123a841fa8827216209d43728335042242d2413c6fb1002209c85a89490fc61ae4857564b835e4a92908d211093553461df928f25094afe95f86f529a14afe95f8c90aa5f54bca2d5493883e524ab24c41f07e9591e1df839eac8b078414d5255885a22cc92a88c291bb0eac46e559d8da25672b21c2970dc21a1439255c988065724b025641803a005c06e40998132138aa03c3d10622501c15d563f80360054070563d89be1792b1dc3ad070d16fe15f9405113616fc4285639885a441a90fd21f1eb558de1898398abb3100c08a95d91eb558d60228126ac67077ca6d560b877e58ac21f820105f64a9436b8741047e0784947962f2c15503e2019605243e503ab18c111068558be192839eac5b0c4c1a242d584a2) (ReplayFast.packedGroup 6 0x171648e8586865f020c04a8a83150e014c6e0832f2c16138636b83bf06060804122823f008210fc5418a8705c607bc3fb86850fba1dfc3c28db90e62134430e8dab1b2a4adc24480d707d20c8c16d94db018a2fb4a86943a865f020c04a807d065e13822b7cda1124236aa270c1bd1b82014c2708da109f610746e083bf0dae2a0c5438d1502ea15bc37687090e2a4a3c3fb85c5064a4f543e282090b5a091411f83a30bb3010495b45c588820efc5418a8725f2557c6dc87af1f0e36ca2b7c4410dae05d43bf87850ade0efc36b817507d20c9414e8299016202b40f0961f040e57fc29d456f88820efca8a874f0ca2568227dccc118c204f412587cc89c30efc36b8a83150e014c68a84e11d561c6c38387130fee0afc3308325132113863058441077e1b5c5418a8702ea1e1419980b7283e575c14d83e907e20954a3d81e1251e0e82199ccc118c204f4125856e865f13ec041809519820c24630824b05ce10d46e08dbf0106025436b83bf05ce0c246308cc104961f346d083d915062a1c0298d15065e3aac4c887f6865f020c04a8cc105ce0c24630824b0f9a36842b780531a2a568c2e280830612025466082e718c2092c1df87cd1b4215bcad1873107b24be46dc861d25560f5c21a80531a2a101403e85d911260cbc27082750666062c87444e181060254173830918c2330412587cd1b421bec378863c865f182c6308cc11a2a0cbc19694f3013a146428d8f0d1b56138406980e10316421a31ec0830612025466082e718c2092c2b795a30e620efc97c8db90c3a10d436b8a851502014c68a87510c7a591c3e38e209b7f2fb4a4b8dbf10e913ee0418095037a020c04a86d7077e3704173830918c2330412587cd1b422a0c54380531a2a13ec3b68eab0e261fdc4c88325289a1f1410485a10b5a0e8c28586b493232a1c5418eab0dda11041df92f9073e36e41048f87289a1ebc6d947cd80a6345420280a924f64c7444b87a3107236cc2d6958101f113ee041809519820c24630824b05ce10d40298d15080a0efc36b807d02ea182c2b795a30e6213ec8c987cd1e9a1fdc3e387dd1b72187440889911f4a0ce27a6c731198210d420287991b56034ca098855113616e48f2895e89f7020c184809519820b9c630824b0ade568c398807d0c1610d40298d15080a0efc0ba84fb0f9a1712710c811132a36fe44f95ec8b8b1cc4660824b086a10146d580d30b7f21542e285be99e7046ca0e47cd88823184660831125f236e430e85d9112653cc04e851b0bb617542f094a48adf14d46d595812962504a27dc083012a0c2463086f10df60b9c660843500a6345420283bf0dae13ec3fb87c70fba36e430e856f0f9a1cc44088991067220047b6456f9b7218742208cc10612318412582e7077e1b5c1b78a851502014c68a875106224aac2b787310c7a20441ce8993132a04c442e8835113e059c2c69413057a020486744fb810602541848c611982092c173843500a6345420283bf09f61f343988773130b36ac0698f6110a9227632295e48f9b3304630824b0f1736ac069873f1ed2215227dc30918c21bc437d807d0882330412582e7077e1b5c5418a87150a2a040298d150ea205d418892ab25f236e427d856f0e6218f41cf928f0ffa559a31ec61d062e0c4417383bf03e2085415e889d113e21744ca88110f8e1f341d089430262252c0b286b9066645022ecc99111360cde40887c7066d15be6dc8cc12b4614d46d5925f1b2a1cfc244918e89f71e643dd8db30be6046ca0e8911113257b204ac09500f90d2e43988b70b290ce6125840110a10b0638d941e812b104c186945100a653e41e386d7012a4eec3068f0f27de1c641608193287a091c11f803f265a01ac14042c18dae177ca628247047e00f49968281810e13443c14095812a0c341e386d7082624ac1f181af28a253e49bd805305021fdc3e39571039e0b04376871b0bbe0ce40c985e70c0e0d2c31284fb10e221cc43b88a923ca22dc4cb88110ade328439f8d328adf26142b7859586260eb4ab1456f9b121e8c6bd434b9796308c2ca87a318290ce604a8413061a5144a7c86d7078e24ac1f182810fee55c4160871b0dda077c0e787c7035e4dec02981110ade189427d887110e621dc42e88b7132e204439887830bb2005409685a10b5a0ce46828d210c7a412219cd1e511520ce41a545d9a5e609141c6c4d127550ce62d085ad067201ec12281f10bb20c4c31e838c8bb302046b143398bb21e2c19c81688f170c4c45495f68bb3360409c81628adf2f2c6118bdd0b2a10141d683130f460d0c60a88a70b4222cc31e83868583507c3bf87850a76169c9a44281812a0c341e386d7082624ac1f181af28a253e43a880530f320a0416086ed0e36165431284fb10e221d4454891323ca20dc2b786510f161ebc2c881cf0bbe17640c985e7130a328469580cf124234ca4c2c34b12be046c70b495f880a200a2ecc1cf0f320444926834b003600540818ca11a9234146958d3b01ba491c06781370bee15b484e908f2126426423681f312e915be0298413061a5144a7c83c70dae24ac1f182810f8a181c2b785df0af2064a1a5c5d906960d2420295ce8bb30f241898d8927e235b22cacbcb18462f746018405075a0c4c2fb8803130a22ac1a383450236073c60a856f852e091c11f80b100d6))) (q (ReplayFast.packedGroup 6 0x1f0c1b250cf8bda17bc2f58b7c8f671ecc89750b5882e522a857c5ed0bde17a45c6509d839208f284cc84d1dd9423e341847ca10f1a0ca3b504990de067280dc1a3021d401624e86510aa93fce1758cbe9f8710640ba8fa5a412532c1fa4df18bda17ac2f48df09edb184c2c24f698026517a7b0c6fd08123f0a7acc24b14611ebe3d7954c9e9b18149804e9f86260ce21c7c3f5071e0b6a74bc4132891393e1048244869710bc1a54e218cf2486270ac3bb07820ca2490d641124219826eec0672b2a021a04bc3bf0402025c2af4dbf8d0a07ba610c3ad21252e561ba909695e357ac6a44aed878a53ba335c1df0cd5237621288dc95d700f49754991801649da4c2c00b0012037a494c01b002a03723c8d1f90f221792490c929003e037238fc71f0f6a201a0a0c42f02810ac631080d3124109ee0b6827b0562061a4c0c41d2a1d209e09b8e9e8fc710c4adf47cd819e39823c5c435292d138618887992b910cc608a95f0857f494493441618862189409b81610339069e3ee814e812b0c4cae4407f882a51ba03ec3f9068d014603f8053034e0afc03e8051034e025403f881b06623c3c3cc842128de4fbc22380531a8e361c70a83f909c24a9c3c58c210626556c08d8aea8f171eb43da870d29a608141288d471b0e0c4c21087f902ea110c1fa82db242a1fac39884cb0d524bbc084810d1c3606ac2cf44e180a6351c18983f9084251bc70a8f0f0f3210ac27043319e1e1e64210946f10360bec21580531a8e361c70a8c9107f20c4c1988ea683b3012c14b41a780fe111c0ec81a68df70fe41fd8c448adf0c8c06b41a780fe206c028807d1e1e1eb43da8095087e05d43fc8421241251bc9f78201077e0dbc03f84471c2a069c2b792a711ce0944b15870d1bf2569c26594d30a7e46343649155230e01948c8846f08da07f22b7c0531a8e0fe4578842b089a23448ef94110f6a08041df928529a21f8c3868960834f014c6a383f908560b9c22688d111a6477ca088053087e05d43fc842124123c3c17d93ef28de32441738e1515e2351c3768799034e046c6fc80a927c113ee0e1935303f1025603f8053012a13ec15fc81b057d13ee03e80511e1e1e64210946f012a01fc40d94e50856014c6a38d871c2a0fe418984e1889a0cc619888d2857f55146a3409580fe01f402882bf01290e2e2ef8246857f111c0ecc0531036550204ad4e500a60252051d1e10899025678787ad0f6a1e64210946f27de18343fc83bf0856111c0ba8b952a16206c0de83f915da3854220844d0236234c454834706220fd4aaf86e5104d020e33a81d880ff014c04180951a2a0afc6aa831300fa01fc1d480a308423c3c9f7946f27761e6437687191b66368463085f1023610040548347298622b2051c083012a01f415f807f0752014c68a8d550626370427084fb01450cce8c1895e81470c0c0298d151b820ea436b8d5506261dfc3768dab0666107438d8da10bee028c1288dab0752014c68a8313086236e43e8813b070e22d445c88fb10ee4fa4727809d08860a5c10b921486671b5c181878300a634546e0831318c20e2c0298d15062610c43e8813b070e22d447d944f1b4214d4ac0833289c3020c04a8dc100fa0afc03f8d5519820ea40298d15062636ac39f84e085ab1f543ec93d480ff1b5c5418a8700a601fc18182d51e1e4fbca258719040a258216ac0531a2a37046aa83131bba0b5427dc73109c34bbc1c5c0a31b710cc6454811b068d028e0298d15080a16846d987a30236028c19842d580fe0c0c36b8a83150e1dfc1c581bd083a0c0c0ba8443247e485416a96331d2d0e2e6aa86d71b82014c68a8ddd06061dfc3c1838b1b421bb463080a91b4210146d5853b09b23f0c3d185ad1b650e2e37680531a2a0c4c29a9581066636e40298d150b4236cc3d185f30236257c4c08330866710c43e8813b235901fe660807f1982014c68a8d55062610c46e0840509c20ccc5f6816f0c4a033ca4b887110ea0ce4428883718c20924160856e870b0a941c1433389c2370436b80531a2a35541898ddd070a1cc49778db9066613ec1c586e10e9e194435486f18fee16843e244fb9aaa34546ee83130e624bbc6dc86d70f0a13ec31ec5a70a7513ee36b87851a2a0c4c39892ef1b7218a45418a87283e575c29a83e304a609543a795812882194432286a90d5a06b4b1280671fe50cce09e833322c90e166aa80531a2a37742708dc119821b5c189877f0f060ccc20e871b1b420e146d5873f25de169c6dc43858bee355468a8ddd19820c4c6ca958109f618f41c28d950bee1bb420283130c0e25dc6d987a308da200c4078f5924aa25fa31ed2ef203636e4263918908da16846d943858dda10141898431055a0e143fb8799100625fc4599568870b0c4c3e39571070a073c2ef88b5032622a4b1844fba2ce45ac802880f098e45bc8b084a30a22458a199c4fb06663682270c3091982318412582e700a634546e084051aaa0c4c21884fb1bba368419984e10e622612270cd151b82101418984310f150cbe35792c080ff10849f793bb0e323684630813d049601fa15fc083012a2a0c54380531a2a01f436b83bf065e108478793ef28de512c9dd87b50dda1c646d987db0412368415f8c6109c20e8c05482e70eda100466081310d6a092c243859904f236e4448861d0a8e) (q (ReplayFast.packedGroup 6 0x1849c7837526861a340fb94bf1f6d000625a92b90e9608bc115821907ce0fb446f8001073a141c8eb869511ca3bac74a8e9b1dfe0ddc89f81f91de20ab425f91cf1df53a6e2888ef100ca09bc4ad9343054615fc9a48efa91cb1a543fe8061271e4ccc0fd93431ed63dd415180e68a0f08641f683e7045e00041ce822b096a237c95c80410ff63b94283952d1e4a018c497848f1e6615fc3f086a92a223a6c033935d1e51141e020806d097e021a000c219045608bc25a88df2a66252c91380010d1a1a54283952c80030864115822f096a237c3a587fb000223948eb81fb26320a8c1b78eb91d665566357954d8b3a1f82759d2b90e964d0c98c836f03f60a8c8eb85e10ff6175c2e785dd2a9a1f8435489471d6555362bf848f128e3aa275cc36f045e3ae4937c9471d413ae625a874b25c2251c75c48e5843217642688f288a171664285450787da0f9c10c822f0a220e7c23287fd0ff6071c9f286611e421a247988f3b1d861664283400191ca14444728219045608bc25a88df0e961ff400080652a9a49bcaac82ad01ce3e6aaacc1f906de251a937c3f10ff60f9c15182dd03f21aa475ac36f0b361f82000c219045e2394000822b096a237ca99894b244e0fc41f38eb505ba1aa49f28f2129821aa49f28f211e4a017c74d80690ffa1fec0e381a325ca037c3a28e71003e454427486851e593ad6792805f24de3a6a472c219045608bc25a88df0e96239475a954d1e4a017c74d554da3ae01947544eb587da0f9c75a55459ebe019478f48e591ca55061f683e7043208bc75ac39f110923964728219045608bc25a88df0e96010475a91d71d720ddc7504eb59e5212ec95b48e587da0f9c10c822f073e08ac25a88df0e961ff41f888e505b65504aa291d7055a4f4c75a55458ffa3a6c15793d31e5d55060fc9541195123961f683e7043208bc1cf822b096a1d2c1f888e503f2251c16e91cf2a8312ec79453d38d561d3a472c2a307da0f9c10c822f073e251a46fc74b1e363ce49518ee711be3d5c1bb913f1e8212fc9e948df8e963ce49518ee70e9614442cd8f4104de44fc151836f26923d4425e934d1d3912d611582190466252425a8f491e361a5494c8f550d7a19a499c8f3c896b252410c8233008254cc79584b51f2a237c4988ef71f46134495b48df84660864115822f129254cc79584b51f2a1a7c03281c71f7655040fd888d11da256c2bf95450d524f9446f88e4aa8b3cac7b283f107ce0fb416e8fb7097a3ac47d180e303460e7477b837509a232a2472c7fd0ff60f9c1f687e10cc20e747b283f107be0f9c22c844b144e239416d48df8466086411789492a663e0c79588df096a3e5434f80652a8207ec44688ed12b615fc7dd80410ff60f9c1f686450d1207943f08fb9073a3cec0348ed90206588c096554184663eec10c8f2b0ffa0a8c15680e71f6d4f963fe87fb038e118c3458660896b08cc25a85111f7512d61198219045608bc25a8f8308b611947958f650ffa1fec1f383ed038e1f1c34e8377073e550433086630d0a1a247da8fb90f0e13ec7db94bf1e560ddc34e806d03f2222c49393e50fa513ee15686dd09f55506795837707e20f9c35582dd1f6e0ab425f8ca8896b11947958f650ffa0fc42f087fb07e6175c1f385cf07da071c34584b5065e19847dd839f0d560ddc16e8fb7055a32a245ec8bd25323efaa99c765011554b634986951e495486045875101c913fe15684feaa234ae43a591d71e5e4514792550f9f2a3e0c2528e5aaa1b19a43338f8aaa174cc48eb5507878648eaa81c66909464c6aa7dc6950d7952e619f94b882d71a540b554f1822e3824ad9507381aa41ca9eec41b0bfe4f72a77c13725620eb4a0052d9805e19bc9a8495b8d3e4b62381c4e9006a256c38154e78fba35628cbc05b232e53961a090e4a9a3103c92a8458a44700549114f1588223c52a66c3e308b1532e0c094c3921618baa58c415100d52962f48613266a5072a4bc60103254df6353937d0339522e7ad937d1cb1521620a93baa8f70804b2354778d4a4c7aa36c7171e99517e06a91caa8a70354af354498b4a06e28b8c4030305402680484a9094e45c2a21c30b2b0d50962fc9572a82310d4aac5409878a541a38fc41f0e3d4fc62f694cc9da3106476853e38806510a9f0c3272c510fbe1f7802b0dda0f7414e402d805a016a23ac06508e94d36037934ca78f10049f0498f8d92263a9bdc07728114dce2188ca6a6af05e4b10535386ca49c41b15321880e061298ec3d707414c062ba8366a5e710a472c52c180ea4c2a95fc0cf2a054a9e85380ed01d63f4a93bc44507e945e60098009017145d63598660a10f144c843500da026128c80a5009a2ea12948bc5007a01a401c2519008a4ab0f841eb8364a4a302a47b0523f8036003405e4107820e04a28f5c1c723d51ece306880c8a9b1064a2941218a9a0482190c3210f65486e0bb921a92e717bc4b9521980924e9a8f5c1cb0531479e2f585e91b392b762f685e915b94786376802aa35b453c90e94c0a31f463c58a82ef161d463e17982eb164d4626264847d1e261a1c1b4518380e209128b7c669290545ae33e93a6a2cf17b42f48db6a2c717bc2f585e916e9458620c951b06ce0d940e394eaa2ab182c28a5141838e0724121509d838e4272090c31f024144be322946ca1d3) (ReplayFast.packedGroup 6 0xacc7b2867f27f50ace78f81c700aa0004723805703ee3dd434e83ed07ce0e7c23286b70952091415986ab1ed612d42c9d14f0ea21d4c4728f66896b015c15bc9490e9607ec7a182a324dd0ace334869d0002391c22d805703861ff43fd81c70cc21a143448f671ee212d43c3894b1292250c3a586dd03f63dac7b182a324d507de23287fd0bc21fec1f985d70b9e22942ce86af065e12843f086630da60dbc0fe8f6480ab00043fd83e707da0e740fb822d00aa391c78f8f651dd61a5415b8f750fa624c47ae85930f560acc7af47ab8d2a015c3d549318002391c1168f650fa61a5402b87fd0bc20fcc2eb85cf038e118c345832f1ebe24c43d5c7ab129124c69f286a91ed6013c0008e47045a3d943e989310fca3dc2498c6950cce1aec7b1875328ea3d9a3e9c4a9094e3d747af86af27c90ade00080551c8e3c7c77581f7045a3d941ef83ed26661d2c4a482b70fa6128425484a71eba3d7c3608f0d260212323e9cf991ee250f40ac8ece896b19a4240c4a90d790ade0fb822d00aa3d9478f8eeb26661d2c4a486950002391c18482891ece0adc2538f5f096a131c7b542b78cca3c7c77593330e9625243e3869509021aec25a87531ed500a6014866528c501560fb822d00aa0adc49d8055101e01540fb82b70fa6057477d87731de91f4e49888e50fa6199452ec15d1df11f4e34886b912921d2c3e9938914c23cba3e9c7d300ae2572498c6910ea223944988f2d1dca3cbc3328a610d7a252495c892f14b929862538a5d896a3c92498c75111ca1a4402b92e10e9625240ae8efb1df24d2c25384b51de123963fe87f911c912d63fe9486856f08b40008e5b1c7a38e415b8a5d14b6397c3558e51096a24c252ed3330e9625240308695000225d435c84a10cd2199c7268e630aea123252dc7fd0ff21d443a98e5d11cb0a24afe42b7a6661d2c4a4869500021ff43fd81c727ca393433495030d7239443a884650cc21a1472e87530e8a397a02ac1f7045a0fb41f3839d00021fec02a82b71cca0ace35782b2856f1f4c47286af056d239602b84650ffa1fec0e393e50cc2198c472893b05664d8c77f493b82ba3bda472c7fb11ca0acc7dd48e58ff612a47c682b38b2e1f8202ac1f7045a0fb41f3839d00020acc9f280552a1e2394496c4a709523dea472c001096a394202ac05511ca24b472d8e3d1c9a0dd433481fc925b0574472c7fb1dee3bfc7788eef2a5a1f842bf848f11bf4d14a8142b380020acc71e87d382ba3b92159c00105661aa473282b782ba3bfa159c00100aa07dc11683ed07ce0e7415983751c7238a477b8ef11df6129c15b894b1292489c95c895b23e2186c2908ef50fa63bbc46f815f0aee3af246fc4c309191f4e2538669005e4d4495e854723ea17c49e845d9891a15dc76c44b58942000472d8e390946056c7268e370aee1232159c68d26321d2c4a48645045a00043fe87f9096a0adc15982fb06061c9c0ae8e5b1cbe3974263c6650ea61ae225ac0011de2057472842b38d1a4c643a58949045a0b9c00082b705661d440ae8e5b2a061ae47268e570cca013ca3a8e5c856f38e477b8efb094e4a52159c4b50566057472f42b385720acc15b8735108a35da25ac7f91966204c65a41f78002091436481c707da0f9c1ce8001048a19fc3f487fd0ff60f7c2eb85dd27ca1984232859f0fde1b6c22c81f7096a131c2ec8f5f14b63d022ecc5d9094a3bbc7ae8f8b0b0624ea2ecce471c720ddc2c18a60898f39947cf84a51f1912d671e8f25094a3c82240cf1f1dd63d7c4988f7483ef175c2ee84650b3e0fb41f3839d14ba2a843e88f751e660dd477f4001843208ac117800103ee12d424084a10a2217649f2848d0aee131c7af8ca71de1131e28885d90aee4ce426386a90fa63ce4764815b1dcd1f4ea9693cb0fa63c7c7b5954526851f4e3e98ee502b63b0a3e9c065125a3b9c9a18efa8bb354b42ec84a31dde3c847ae8f3d25461d2c4a487e52a1a4f222ecd52d1a05120625a81f700021284117822b0432175c2ee85d92a5a167c24088df11ca1f4c681cf5f1e823c947788f7b254619a49e547d38942128c7778f211eba4a8c1ba85830c6e222c0ad85b1124e3b4c3e985790f0e3e2a472cf9f09463e32240c5d70bba167c02083df07da1a2c24684812672155c2bb836703de26044728f751dfe056c77048e587be0fb41b383e7073a239478f8eeb1ebe3b3c1c085831a0604545a848e5aa5a23947728f251d863cc41bc8583067e340a472c37711ca3bf475e8ef10cce0cfc3c3896f227d2396951888b124e23942c18ca782b63b52472c3770ff2056c6c28d030fa61e7476f46c18d161b0246fcf9309463e02263c6650cce54347d784c71f7d07de00081f7046608ac7a4822f1eca112c11982191e5608bc7b28ef706ea0f9c1f8822b0082000425083ed073a4c9c16d8f491d620aac1ef8459194d1766000806d09424d6a283c7fd27a512d600081f789421762000c233000212d40fb8f94896b000411984b50e9608bc7b282191e5608ac7a485071dee4ae4032869f04de44fc4ad93431e7e0a8c1b78eb90afe4d247db41f7800208cc25a874b045e3d9410c8f2b04563d242838ef70ff6237c75882ab00ba3cfc0fb92e10d1a0dbcaa68fba91bf08cc10c822b045e00047a484b50e963d9479585071dee127caa045078ffa)))) (q (q (ReplayFast.packedGroup 6 0x118c1978f950fb24a3c0ab849f82be3b620abc4bd1d6201bc0818156850f1f94000846b093e0a1c7da88e50ef23e8a24fc4a1114a543a143cfb906e20f7c1f68287093e0cac1b38103098e3a1c27f929d25b113fe471896b26c2155c31c44c781d23ac42cd8f46893f1bb47dc846b0bc2173c2ee81ef0096011c76c857d1d0e147419f856109d2349a143c28705f63a1c0748eb10b3625121b8c05700021fec32286850d12079c34581e51f6a3ee47c1849f1f2a543c34f83711d6a4c6224fcf831f72015c3fd88a50b3a12843f0836f06e24c6431f94b91db2040c2d6812c86e322249138f3b25b23b6415bc55725f507f69458f4683ef057c2ec40898d92071c33f8089051205ac3fe87fb07ce1fe41f693e50cc207f479287e9073e3e7c1bb81f683fb07f425287f90dae1b6c554881315550ace7fe895a83fb07f43f48f8c83fb07f4790428980ba05ac00081c71cb619fc36487fd0ff6198414487e91cc90a2671e81fd87ce0fb43e38377073e1fe40fbca6d0dae204c53440898ffa1fec23293fa80bb05ac02a800107ce0fb435b824503ee07f471e8e4d0d2a19a40448e510512017471a849f073e39941bb82b329f61ae42508a5b239e397a159c69512921d2c0fc82a30b3209fa144c0010112394434a87fb051225243a592e1263239941b79558851300040448e5100ee19a434a8599051239944ae86b90942296c8a68e5e851355d445240898002540c33484a300ca2574732845b0d2a070c7118131129625244a892270e964ae40fd9319091e47c4151836f06e215fc30d93491cbe12f4290873b1c6a250c037938b268e15247198089006a20b49a892bd0be2171c46588531e761e220fec1f700021adc122816b00aa04c40fe845d0d2601642538289005e19a4a818fa7129625244a8815f244e1d2c95c9385257a123c2ab85f10a8e136430d81731196231441a89350b1218bc9c48ec31e5218dc025810300a604b20b9c17102e638ac0e1882c8513129c02c86931e420acc7c682b70512022a15bc4a700b21a4c4a4874b257207ec98c848f05460dbc2bf93491f1212f413f8ea485674e2496582b283fb07dc02a81fd1ef625f47c042b38d2a25d4144d34b0ea223947c241fd82d6015433484a905660adc0fe922712961af4a7d952d093e3cca0fec05502d60acc15b84a9098e0a240fe8f311e763b0a0fec4a90cd21fec02b81fd06de057caac8ed4898f19a401784a9257a13949c2855700aa05ac15982b70ffa1fe40258103098e015c0fe836f025a04a40f281dd0e5a0a2c7cb8189005239fa263c10300961ff42f083f30bae173c0e38f251e66119419781e502590ade254866907ce0fb43e38691073e1af44a58949244e1d2c9c48f251e6201dc79d8ec30b324a02159c4a90cd21fec3fc8689056e1a4435e894b1292489c3a593852712155c15942b78d1212a433487fd0bc21fec1f985d70b9e1fe40e382b708ca1984197868d0d7a252c91393850512155c1b087c4856f1f947cf4225850e4f0a0fbc22502d607dc15b42b38f8a0d8415942b79e52130c24685770567057c76141f7844a0acc9f2816b00aa07dc354859b0fca4f9434684c7056e129c25e84ff253225249a6815f1d2113fe0af8ede898f129c0818577091a130c7d68faf097a199c756806f08e907de1598225094e016424393e50d1a000435b824502d61ad40fb84c71f924a644a4874b03f60a8c94b8fb2898f1a2c3fd87f90aea1f141b0828982be3b820fbc4a700b225744ba86650cce1d4447280e51f7e0beca1e81f6844b0acc00086b7048a05ac71e82250aea131c246422580ca4f9400083df07da398c33384c7091a155c2bb8e37044a0cfc78683090512397427f8e6525c21e1c4b744ff8ff21aa472f8a5b1002352a263c4c31cad0ace00082b31ca24f943558e5f0bae1a2c0e384630b9e1ff42f083f3065e203c73242b380021adc12282b3098e3e5c47287791f25131e159816b00021adc12283df07da1b04259848d0aea0894786828903ed0ace02a82b300ee13fa159c66502d6000435b824505664f943468f250b263e7c263894b12ae4f943548f9b0dba1f947ce88010dfe139426485ad072d131e9f2868d0cca164c7cf86a9098e3e6a2c9d33127110ace9f2875111ca0acc7928f9700ae19943a98f9b0d523e7c4ae84a1091a15dc25ac15f1da90ace9f286ab05661b0415bc15f1db90ace3a986c103ef057c76d416b80aa00041f383ed038e391c78f805702d63d741598f5f03ee0e7c9f286ab1ed61a947b2868d00ae0adc25a44ff8b3212cc92f44b5a7ca1aac7b586a51eca1a347b184b1098e3d9a159c16b1eba4f941598f650d461a847ba880f1ed50ace0b58f5d27ca1a340008e471e3e015435b824509fe3d8c25387fd0ff20acc7d88f6705121de4afe42b3894e015c4a4874b257207ec24782a30afe4a5c7b584bd269a3a820b5cf1f0002391c02a82b31ebe1a7c25284b5048a3d940b58f6b097a3a842c9806f094a1a7c02b93a282d719a40008e47094a015c27f816b05464a5c7b144ff8ea223943af8f66896b000472382b31ebe129478f83f107ce071c116867f1e7212d436386cb0d420b747b582ad09fe1f4e3998ccc896b3ce478f87fd07e21fec1f38661096a0b747b582ad09fe28a439986d9146912d636b957a85671ff43fd81c708ca) (q (ReplayFast.packedGroup 6 0x40c98581531e8e4a141048ea50e9e149c7c4405780aa085c02b84a70d26016410a802f011e530479d855909ca490c4a492b929024b6c02e8f391d9e03bc0768e77266e3a8202ec4d90c3617c42ab8055042e085410d815d00ba38b47648f451dce231c02581030c6e24cc096862f00a501760ae855701de01747138e2926c2389202ec4d90c3617c43cc88cb106a156c8fa40578cce129c8a4405580020154114808900ae3c6c71e80e71e4212a43f98f310fda3ccc7cc894b244e023c2ab8f3b1d860d5c095818900b9039e00080571c7a01541148f1b0d163ca426182a100bb03bc738405780aa08a40008057078a0174726804f1cad017602b800100aa08a4721808900ba25243a591d71c6a039c72880652686397c13782a302021aa473293331c7201bc4a592270cd2128c23a81030fe638dc07d8e6282031ff43a740e780ae000402a82291c86022402e89490e96475c71a869501ce0dbc3f68e65266638e42cc933e81f7128c79d40e783f244fc15182ad1ca2141c72f405d80ae000402e8e4d0d16022434a87fd0ff2039c9a5808b1cba1d4439285051cad039e02b800100ba393402a82291c86022434a84a101ce1ae433387f31cc5039e3b08e572976397202ec00100aa08a402b8e4301121a5433495030d7a1ae472884a10eb6055c72f405780aa1fcc04480e72a1a022402e874b129204fc02b40e78112015c253805d0e96252402a8229050e039c9218f5481cf0154044805d0e96252402b84a7050e03bc144808900aa08a498d86670516013c7d7408f8cd212a49c2405780ba1d2c4a480890d2a015411487f300ae4f94073808f078a013a073c6650cce3d547ce8fbf01de12cc1098e8a811f3d147c986ab011e3eb202bc0550fe601743a58949011208a4a8680e700ae12a47c040578d2a1aec3a880571e8a3e4c4b282891f5a132c7d440e780aa1fcc02e874b1292222491380890d2a08a43fe87f901ce128425b8f411ef603bc144802f298239fc7cb84e50d0a0a4c39640e7aa1a1204a868f3d1ef6055c7c4808f8eb61ae202ec05701120154114805d094212a425383c5011e3cf40278f44811f475c9a1808f009e3dec0ab8f88809f013c786408f9f5a3e4c8e78eac809f013c1f883df02d5017604480550452017407d808f0202039c4b14101805e0892047c05700aa08a4044805d01f64d0c8eb869526320dbc2bd82a30566039c0478fc71d6e141c7ce89470f563bf2073c05700aa08a4044805d01f603bc4a4934323ae15ec1518f891d4a39f404880e726663bbc0378507268e3dea073cf890ffa039c7c6408f80ae0154114808900ba03ec159895101de252c9138957129e54342bd82a523ae1a5498c842d03860ea422d802f29824e1479d855d0ab205cc17882ef05d6023c4a1831b0f0e1e6c3cf8701020213744158133107a147a080c35909e20f54481840d10da0602047c0550452022402e80fb056600bc4a5922700ae54349c285590aba3ceca60845b01de25a42bd82a52686475c34a931903860ea432084db065e0d6437788b90f4e0c4c1b8933302ca2164047810110550dc6044857b00aa08a402e80fb054a0ea434a8057263210b4017831305de116c077894b2686475c0e187f9070e04cc3d5882b107e241c29683c71b5d0d6642f882502ca04cc415432f89b628b436f42b3aa1a53ea07dc69500ae15ec0e18f3d005e19a41128f550d7a19a4017845b1296489ca6093851e7613942ab8ec900960d5c09680fb1056031c0508e9d266e39ca112c6690ff61fe41ac86890f8a155c9a8921d29f50176044805504524f94112805d05661aac94a8f50856701747a092431eaa0a1e34587fb0ff20d642ba87c480bb4f9434a805726320dbc4a482871ea21aac3548f411eae4ccc773805d1d3a03a47a284c51ce50a1e7a18e9d12924ae434584630d2a015c98c836f0af60a8c3fe85e107e6175c2e781c7128e3b9c999813b1eae52041978f40844b015c9a182871f5a0a1c04493e500aa1aa40778fb3044a0a247cc828b1f52177c742428b8d161ff43fc835903ba3efc74585130e590896044869500ae4c6414393e50d520a2c7d9894925720892145d3e50d563e4a143c057268602248eb93e50af60a8c077828b0d561aa41438ea91f3e39fc9998091273a3bc2143d3e501121a5402b9343050e2524077828b0d524ae498c895b098a1f44746428b898a3a22143c05726864f94027808900aa08c414482870d5251d47de42878512015c9a193e505161aac143428ba7ca1ad42588fbc85131d847d84287a7ca15ec15195210d6908963e8895a83ef0624a3341578ffa0fc41f386ab239e0b6c3a7408980aa08c404481571ded05ae26294750539055e1e382310002396c1148f4901de3e8c74381591db218dc9ac4089800201541148231077e396c7a4888501da3ac202ed2b912b615fc99f405580020f9c1f6805502d601741448089048a3cac0ab839f03ee3e5424f8103051507de0b5805d01123cac1448055000209140ab8fbb06ee0fb41f3839f090e07dca8782b302be15fc7b481511db2068c0258eb101d2089474341f781120174144805502d600041228f2b02ae121c9f286b5050e07dc17d80e4850f0c240fbc7f7287a127a0abc2871f06055c25081f682af0a1c7c193e50d523edc2eb8371038e173c3fe85e107e6) (ReplayFast.packedGroup 6 0x21a444a8941061a534a283c43b0a0e15262628a4d080605f4143864b004600441e38459082a104457c8a1f03de515c2fd86a7014a21b44c581270a5b41148219041067a09ac4014507860a0142282c719233513161958156850f141c14386070a090a1e088846308d2055c08d8ad30afa14b454383b1050e119400c801108c616b43f98aa7010e1312296c46302ae046c569828708ca008c00c81af13fe14b42d685a1154e2b840a7808102723fdc2518ff48a5b046c56980190022588a143c15702362b4c00880192c460a1c283c50713a114869238244850f1414088846508c611a430385ad0b4215f45538ae10fde020414390268a3f004400f94852a6202f2283c11502ad1416569811b02ad13fe210819289bb0ed498a44b3881e12ca26dc6092a01131e20d8366898b403425384a9230912f63f78242896b1fe40ba860d23f112ce18e83b506cd12c618e83b5093f10e41ce4481878a538223ad269245e218a239c117299511c63a8853e881b27749a789a287e7119c231941a856717fc3fc846708d20aca1c3c01900224ba4a394371a99a0a5a1acc2fd24410d5e40b8aaa856705dc159432f865e2ae437e8a20865f1bd437b8a168637205454a42b788764b22159c6270bc90a8613882a0854b22fc1d942a189d2285a145c88112d61e9a144c819103a2a32143c489158909fe32c86530c96197413794d310262be2137c819102a2bf2114c6091011089656b881915a508562fe943883ff12a4ac241f9863a105c9e741f78032004404341e785fe4f120e1c40f2a0d05ce053908482d7219c48a856482af014c526413f8c8a193c3944133a012401a080c5ff29d9039e356874e81132054565405d8a8e4cbca0e40578c5e24cc02ad22f0561013e0da80be80631cfc39a8dcc8053395c2528f80800b24b472884a31c99000e0e187870702190c9cd81fe8003015400284a1267600140018055043600047288f9509523e4c0278f7a800b000c0148f9300aa08547a0821b1f2a00143fe87f901de39fc01887510ec23e5c342850d0e4900c6014800300aa08547a0800501de39fc10d8f95042e3d7c02e80010ff61fe401880572372022c4a59227011e05742ab8ef10f8a4d847ce85611da9015e0148003000a015410a8f4101de39fc02380ed1d52085c7af9311031212d2018c0290006001402a82151e8203bc73f804701da3aa402e821b1f2a19a401781e125ee139402b4029838e015401881e50d121a14359805d000a085c10a821b01123d2479c8f551e963d1407388e90051039e3fe87510ea61d147a84089838e015401881e503ce0784344868500f21acc02e8005042e1ff48e680e702660224080413380aa086c10b80050d6601e48e6893b1ec9040603c813302022972099c13326e23c8c7b541018052057477e40298116252c913808f1e7600a40ae85571d7a4a8473740e79ec6057477a40898ea21d843ad87451f79017602e80050006015410b8f7b1f023d74359815d11d23bba02ec00300aa071c3458031009e3e4a02bd2bd244e252c04540318ffa1fec2329174800b000c02a80011ca21acc03c91ff1cad000e02b8055043600040188e5b0d26085472180891c9a19a48f981c70ff61ff4001800100aa00c410d8e5b00ae001471c805d01ce1984011801f00ea12e40a98e35040245140808e5e81cf081410486ad1cbe451413f8e3480c71cfc65f405d8d261ff43fd857f091e017c71a805d0cc20824442405d803e12e2002c00300ae015410d80010062396c34982151c86085c72387fd0ff60f7c1f381c700c624bc8f8848f1cca15fc35887e10cc21164100844b0202289c39f8e5e8007015410d80010062396c0448e4d0cd2015c34982151c86085c723845d0ff60f7c1f387f90c8a1a1434481e703ca397473188bd0ec2252c9138f3b1c6e0014247857f000638e44978e650fc21164100844b25ce04043bf8dc28007489c79d8e3712d201740818e65025a1e1c2ab87a508e24d443778003128500163498063000a0adc71c4089800200c472b804f80aa085c10a83df07da130c027405780aa086c00080311cb6085c10a83df07da12842518e4d1cae013e24685750aee0d9c02740318062015410a821b1e92085c7b280ef01da057c0ae8fa31d0e3ac476c8ef7034607da018c055042a1ff43fd8693094e015c231868b25a602243fe87f92696022c3a880e725363eb40188fbc81cf1ff43fc8f4b00623d12044c08900aa015c9f286b10416082410287fd0ff61a2c23192d3094e1a4c10a8949257252042bf80e71eae3d4449791451dce09fc74e40e7894e1a4c4a492b9290215fc0af815d01de03b4073813f098a3bd209fcf6902a603840818e9081cf39b49408e6e8113015402b8217042a3ce47b184c501de39da02bc4a70d26015410b821500ae022479c8f5d1ee2039c0f181dd08e604ce017894b244e530427280ef01da39dc97b8ea08113015c253869300b20224017813f1c5e057c099413f81ce0d8401784a70d2601640af8e270267540c7d3894b1292489c95c808f298252042f885470ace136430d932e81cf1a243fd87f90f8a155ca81921d011d022602b8f8b02be05747698eef0af2499a02ec7fb0d620e6c3f04057894e1a4c02c8055042e085402b929912924ae4a4092db0afe3d743fe815f02ba3b4c777893d00ea))) (q (q (ReplayFast.packedGroup 6 0xe1c8fc83f3081a3eb42938eac881b11947c943f388ca008c00c846313ea16bc2d281f71532053c3518788870f16bc00f801901be07dc1c389f1296e2a621c3c46508c6223c72a402980523e4a10ac3f301ba08540da83f301ba0854300817500460064008840d23f20e1c2d785a5036229bc043814f14fe27b404081391c710e1e40b8386881b0fcc31880dc870f08541f980dd070e0fcc06e85a50b5e18c45748aab07e6037410a860102ea119401180190022118c8fc840d036228240a7808702721e22206d57b08ca006400884630ede021c00243878c6212d210ac3f301ba55ec2338463070e14dc2fe82150a2e1c6ca2b4387aaf61034186892d081a18e4abd83f301ba19643258011003e02ec1c386330c6224bc8fc872d07ce0f7c3c289318fea1162497c30b125d18e61f9863701b91036008801f081a29d44d980bb014e0fcc31c80dc925f0064a3991f907be0fc40008296925b0fcc06e86310c6655ec00c8011003e1fe49a791f901820f74a39876d2451103600f801101760fcc06e88170c720fcc06e957b081a26f455d80a5269e285a206c3f301ba55ec05380a9081918e631b8e831d0a18cc31891f887e718e4269863907e624b4abd48bd8046004400f88bc925b008c008801f063622f6210860d2a7654c4a37812d25ad209651c8abb144a130450446398c5a18e441281b88c73205430b83f32af606bc31c88bd2799190620a862d11c918e6237862d13ba18e43208a55061610441e1884291d31054472c30d078e210a471c60d0f6e04b40c948bfa8f24bca45ec30d2af522060d780de90af46448c384a32319137620784dc9057105437fc3c724751b0630a86fe8c83190455d89dd144a185c2add4c31dd90fceabd86590ca60fcc3b785350ed61dcc3a7855b0d820c6a2add3ef0ab51b063258011078e53e4208840f03ee07bc12343f3905655ec1f986d70d8220fc429c1f70d6520fe40a8aaa8d830c6c18683c70c5a16b442186c1081e20544ee8a55107b185c31c482baaf60fcc18d88258cb2194c3a787cd882653e218dc81d06351c0632c864b0e021ca23d5c15b23251e9630a862e865f0cbc57e8a250df22aea3cfc9d7080e17bc3cdd4c303091e260148ef08e77000414c422581ba089440c8ab913ae045ca124005800a543a15bc2fd056d1c0630487268dff029c23946ef8bde18e236fc3bf282d1b2e207901c8d8f53e414346c18bde17a44e246b388ca118c359942909461af6253901e8d671194231919d03fe46ba358d4370c5e23fc49c46a382722b02346d09912691a1622384d28cff18bc48595b2899f133c29d465d8db2021a320c5ed0bd62aea31fc11b29dd18e6317890b27c51786437862e8bb31e8c88045d782ea182c8fc45c7a60651422cec4332915166e17590428b2704eca784591822a0592237c5ef0bd626f2143c28711ce164400f865904b610840ba87f90c96008c008865d2a7607bc19483f5078e11442374591803e061c9f78287035e1964473825b0dda183421081750ff2008c008945108720b9c1fa8311063a01fc0968193013a147c5018a35144229440b784330496100493e451f903203721a7c4330f990a1e0c393ef0c1a10840ba87f90cb2192c011865d0e520c1c1438193050a0a4c1a7945106520fd4227846f8032194c9238011277a16421a7d3ef084218340c9829302ea0dc4227834e86e3545c22c4287830e4fbc32c864b0e520c1c78784210312008c2bc87f3249a0dc20c3cf0f0842183428f8193004600442bc953b0259055e38b93ee81bb055c19580dd00a2008c008801f030e183421093ef1e1e4eec38c80bd2702064a0c3c15701ba0144143846708c627440c38403150e10ac1d8846f11a621340bf8833013a3de455b457b883e1c64403455d883e48d22adc8e72a8d0fce30483f28ab3581499e856688df27440c38a87089a0b9c4e88187150e037402886590ca6192c008865d003e0bbc7538a3329aa0944473841f0e3202ec14e4469a5e604e4a0042f984960354a6340dd81ba581c57c40dd80a2061c4e8841302ae0be418683c708d203741d6846e81bb0c3414380dd21a911a60c389d10826014450f82eb247628ca17cc0510616061c4e88157035e27fc0ba844705f2181c234800123f218442ac40dd830e27440d789ff0826006400f83c729f2514451980dd14ce49040678137184115660c389d100a20c2c209828729de11bea288a6685f3097419589ff15f21d44143864b08ca008c00c80110cba118c00f8ad30f8a04b43d1898121be43e487792b508da11bc55386d9220a1a4c35d894d259e0be415180cf01ba4232234c0510616061c4e884130ca6118c23486070ab206242be87f30dae53e4a2885908ab30144185818713a2104c14b83e31255061e1e381868a931814283c7192819131642b8342830f0144186818715f210542838a33098a293420182870a92014438c940d0bce156c0c14549830e2be420a85071466287c2a4865d0c96194c32c94d305da1164562843d20e627fa2a4c5071466092c0c38af9082a1314526840302da521422c8ab7084610e4776963714cd061e2838a33050e061c353886323be15641eb85488ab7218c8ef855988b210f43c589fe830f061c1858050830f287c05285071466092c17385fb098a293420182870cb2194c325865d030e) (ReplayFast.packedGroup 6 0x15662fa811d0ab11dd609c95c28ea72454439473b85060a441fa470d883e524c38f92290e1a0dc2039c07324bd1cb637086ab06e11c9e36b87828e070fb43fc83df00020d8c3e247018c324124317435f808e0a3c1af82e28deb012484384850d0e2032008c01122c11b1e00890b48d670044a8d46a380223e9233bc0111f85198600894ea8cb300443d746538022553a16ac01105a9192e0089328838b00440e24639802253f2315c01129b5184600892fc8baf0044a6f45cf80223a3a293c0111d551486008947c8a3f00449ea44f580224b12274c01122a1133e0089152896b0044947446f80225102233c01128951196008943488c70044a2643f38022263a1f3c01125c50e1e00892d286e300443304025802200921abc40f06e10c6e1dc9286856715dc9c64289808611fa143cc41167e02ac693427184e20a1c61f86f5188d0a1e37e86f71a5909c66978c490df2352a137c011213a5672112c001044a3c2c78c833f1d7d0896963833d06823b3a10ac33911a505ee61780d1173504be097873f0e6633ba097ccdf0e6a3812018c0310fa6331a06ec1170301008e008829d0532024492b401f802205eca394019801a4c8a008c01101ba007c18d8289025e06fa008c0110566007c31884b5036d004600c8011042a16bc04382250c6e008a112c01f06ae29ba10ac6330c6e18c48fc8177070d04be21093bb117900a63ee86de804711942318028803f0fcc06e8271004609bc09782150032007c06f84f5050e06e2097c27100460fcc06e826f035e01fc473846f025e08921dac6170c5d019621c8064855b0ed494342a188760bf490a427180460c2c20882150ca60064a2882a1248e0f1c36b878304e20912150d5fb0045061e1869450811350bc317402380460fcc04488e907e6037401182a10bde061c40c883d14a10a8640c89d6830f022472087012a01022601183f301ba02244ee8a250bde50ac097c617298502261f9881501b901961da93408047022430683f3030e0ab420980650cb2192c011801124523c3c394850d032604b4143835b29450226156841300ca02241f980dd0ca6008c00c801115ba0a84097860b0bae14d43088087107e0204317893910960f9c28687750ef2064ca28812d2a0e0f0c29043e7842a119c231851d013a03e4173951c825f0a841f980dd042a1964325872d035e0f9c36a8617025e205441243e780ca0fcc29d432f886e3962156c1af02ea022430391f907e61684315427f861a0f1c9f54271803200449ae41f7882a24aa060c16f086e47b2032c06504e207dc26780c084e3030426780650022007c05c846708c6455432c864b0e4e10541f986c6818303041388aa907e6147a138c06501820fcc06e82710c1209ba138c065018209c435986590c96119c23185150e4e1054a38427180ca03040fb801926ed07de23384630a2e1c0428c40c1818207dc36b86b281830fcc06e8065290a20fa032c46304e20f9c8d1846523620cbc0608065044e09fa032c27107ce118c8d184e900b619dc10a91c308ca46c4197915b00ca149c11c917d055a4d0c444887d273e41f499590bd05be28aa293c46304e20f9c8d184652362030413f44e984e20f9c23291b108c6468c19780c1046609fe81684a504fd0f9e32c864b0e521b5c197c6590c960cbc1f38728865f09c4060846508c646c48d191bb094609fe54b8a130022007c05e930e84e3030410a86ed04fe1df4429827084ff1bb410a832f0f021bb413f432f8dda0c3413fc5cf065d09c65098a970df22aa2060c6590c9611940088463003e1284267872904fe1354060805b043208ac05e827109d218e48d0907b0a4e45ea274c21520fe45fc13684e88c731994008801f017a11943a98ab9144202a483c906929064182138c21508ca118c8d891c3234646ec8ad916f22f9030613f86590c96133c39482150022007c31c93ef018209c48e191bb20fa1d6455c8a210156275a138c6390cb2192c267872927de09fc1f980dd0d461d7c510861704e21e7a351c215237a1a8c3aa8a208d47004400f8271017a41ea274c21508c64694008801f142e13a405e907e8c73133c150427f8cb2192c267872907e609fc2e7c7ef29610f9e18683e68a4f19bc38144cf861a1b641f3c2150f050a861f9827e81131fe41f982a101120f9c13f4089854202243fc83f3099e14d413f44cf83ee118c3fc83f301ba1194002883e811302241f98019003e149c26783f30542149c10a86590ff2192c396877f07cf0f7c1f3877b1261133e18280e081131fe41f9827f0cb21fe432580890e5a0a8418683f3042a133c3bf408988ca0fcc0448ea90c723e5c293830d08ca00047888ea9042a3e6c1f883e705c23d0413582af1415149e3fc827e81130a843fc83f301ba022413f84631d4a1fe429a883f09461b5c75840898ff20fcc06e808908ce118c2e786390a3a0a843fc83f328ae09fc23182150a4e3e2400c85350d4612949bb8e5e8d4703440d789f08c73119410a82a107e20f9c3fc86590c96118c39387750ef214d417081f7000a2a640698a2885431fe41f980dd042a11947d68f9305423ab4293808885430a8423185cf08ce145c00c801f1102515a150c7f90cb2192c3968fa90022007c05e800108c6016c7c082a11d0910361f8873a87e718cc31b82150366006400f863101be)) (q (ReplayFast.packedGroup 6 0xd6e21081be842b049c0c5865b0392071c1da842109fe08541218f0f06b6238a1dac965037d0dee40e881915110856a5993ee824f062c4b281c9001e008403d8235098220341da80531436292409380a912d6108c2288a83037a0ec422081a50886415c82f8e751d4e298c517837b04290ed617385eb133603e442589390769266e4da80a912d6114440e8a0e901b062c4b28ab3101a26d44b58451134920364b2818b00f60b9c32d864d134e1ca407c8847109a266c3068421101a48ac47149a792ca2acc18689a5903a29c2260c18b046a01ec17389c509fe26d426080f8933f0c340df44c1936a2594423884d133613045248a0d2862269a4cdcab3137228542f793208983211c426896513ae267c0df89cd082a1e84a51899b134a186426049d7880620ca4e2c1cd038e4ee24dac9b51389274e2aa8fc492cb4f7404a47a182ee1fe44b2479d8fa6033c23b42b985722bd2321c7a10f3a190a4e3c1cd038e105c1b142b98b4a0ae24e0c3c5012926d6052945492eb1fb43f28368897b151c2ac42b9801e005c15c83a9102e206c57d86d722820e762d780868573025432a81c90cbe073425e87c70fc20ee44b783d7073a008400b814f012a25bc20b881715ca18745118975012a205c215896f082e0f5c0e4800f0396007405280b920be3a9c0d188d120762634408873105720b9451b44bd812a0f140108017012a12f40a989b5102e2b924dac81714d61f4409d911a897b07241dc84bd074526be30c92b08f131824ac1418b8f1224f41e28095037e062c3f989af1e1e2a424d7c3c5012a20545414969902a2a420c5c789127a0f1404a81bf001e00740c58969084218340c980bd27762074028418b8f1224f41e28095037e062c47089af11c625a24d7c789078a02544b48789127a0f1404a95b8935702940bf44ff8c1a13fa471c00f0042238a0d0c73f01aa06824d1c74f0f01263e8a1916904d241c24bec1cb039a10448f591e107e9259621e8415241112f60e48017004207340a7911702a50dd640b8374893f276440989d2844b2a444098a8882831f440a041a7832a06da04ac4bd0c9a003c0e580210cbe073404a81b50366049c2d587c512ca115c22a8451034e0fd41128a4514a6269c4f084370c4a26d49be8131026e127c51d4965812a24f61e387898392003c00b81c7277a57a22c9c5392941127e0e481cd093d05363e88962812b025425e814d0b562b621bac81b15f5053604a88170b5629da04ac4bd138205340db8789012a110440b81c9039a294c4b289d9080653c4098898e812b12f44e0814d036e1e24326865f0aae1f142d2809514a625944ec8a6b15ca100c2c940958042005c0a9800f0aae04b42f983750f46432404a89ab0276271a04ad5b5012a219c52f891528390dd64d38a3b148e0dd409d893c8f13155c51e89af1522268c2fa87a310ce2454a0e8a7b0f12295c1ba8313281d1e260e481cd0882052c3ee83a6829b270400780210aae04b4326865f097a1f1400b81b112fa1e2454889e90f4605344eb90c90b4a053a4ebc1c9026204e453d83bf276905364f48017004205344eb8a568f13205c50283b10c4a1e2409c85a515c9275e09b90c892fb12f44be49c1897a046c4bec97d147926d608b811b134d12f631b85af001e005c04389c10caa169424e85ab0c9a4e9c010812d136a29044e88117097a269a4dac5af0b4a16ac326800f274e005c32a849d010e18dc08d89d1153e151c25e89b5137a15643cc937f1422029482544bd8b5e003c00b80870392071c78787f3097927467f590f3094a43b24e0c5ab00421694007812d0b5e005c5228a9b13ae27dc0438081036227044de811513a23f2a4ebcacd002e00840ca8139029e2a6c0078017010e020431b8ff893a302940538a1911ce2ab24e2c99f015226e24dec00f003a02e44739538936745b4a2d49a3935e581453b498f877e0e724bec81714a525d640b89d886eb0eb41d78a3c834f003c00b802102ee05d44b78127034e05344ba837513c204dca348ef286eb008400b8177034e05340e481c706ea3c747848ee91d9a0e041a08f730fca3dba1bac1c9038e25f419d8ee306ea3c024becec106ea3aea4bac021002e05dc0d3814d001e05d44b7812713ca26ac51d81151d7604e4a248a5e834f0f940bb81c9002e00840e681a692df003c01081cd038e0d941b187bf0251141617f850492d705d43fc8421241125a640e881715e9069e1ce81a7073d259652983b11521258e189963a812b0eac04a495da14e4a9c7ee80ef2079256e4ad8ff9222a057c863495b92b63fac0ae90e492b7056c0ac901692af246445c494785c2148416d494585c2580c31549418026002405d493d9c121a9a391c723283d24ee2f988c4926317e408b80dd08da21a443388ff122a13b42e0856488eb11d441945318c36122429848bd85de57323cfc8bd1b0e1e7c40e8d56908317c4420492f823624b63d18752917b1e7c6ab85a50b5616bc6c18d7d1aca151c0d88bdf25e6187c09c8873106a161c2448d76910302040b4479f8f3e06d46c3479f835e2f7c30c8413110235f42f485e10f3d223e499862e91032054a378d8a90a7006c00a8010907f55fc00692b6904b038c81c47d38c324afa3d7c0a52be650c23cfc43728b635da3a9d41d0ea639623c4c429280206723bdd45f1e2d) (ReplayFast.packedGroup 6 0x24444dbc46108be1874463496f8b4a05cc53e81b1138227aa2b6c2fd09b912ae25585a502e6118422e896f14fa26c430e81b113d610dc09c856c92df12ac4ce843712de12ac4db89cc92df12ac2d2896e936f169430e8625139206bc4fd44ab936e16942558acf138206cc4fc44ab80fe06cc25585fb11e7281c21b8a00895705b42d285af08b6118422e845f13be27ec4f7861d0102231447984aa93bf1694230845f0c4a2314438843728b6396455f49b782e616ac53c48f589be062a22bc24308ae0902392c46108ba1c922b6c56d033923c60be81b68adb4aa42c3417382e615b42d285ab15622abc50189ed13ea27ca2b6c56d136e16942d581b111e2205c4fb48f18b5e06c447a862727760f5c4ef89ed139223c44df49df959e2af4478c61d11e126de2d2856d088e276440b89de91eb23d454e456d903616942d58ae3136e15b2478c46108ba117c4ff88f1245e247429594cf0b0d28065038ac913bb03444ee49ff88b6117404084aa93bf2b9c5018a06936f280c4ef456d8ada2752424d32f0ac915b64f68ad482e715b440b85ab02e621244db8a07036227da4dbc81b136e27544efc1b1140126de9a789df0362268247ac9ed136d212605482f30b5e05cc42489ff13dd2126040845b08ba03e425588f5109115b631288170ada16ac50185a5159d15b60b7846108be17c446389110b4a280c2b68ae69407187c16292a925e527fe0d889b690cb0ff41d888651eb527de4ed89ed15b527d60d889ba93e304ec2eb49ed88b611844f4c5f5022e05acada47258e4a247c2c349e582d63b1a4f0c84d240126760d981b5133905ce22d845f2a4e17e40b949dd88ba117c3119253033d27669dd8421036d27364e68e58938f187c0b7846108be24ec4e349cd90e620d416249c7923e0b124e2c1170ac9270630f89b9858a249443c832e9337188c30f8abe92df06d44e4456d88b611842b185650f32045c78789c8858b118422e81390b0d025e10083bf087e025c16282e48ad315a42da856c92d325a406980cf181d25a667180d1177507660c481d902591b4618481e10da2091a49ec467035915362a68125063a10641db948906c6000490d8093127a12d4090493d863a0edca4492ab0049248612883d906460a644b5804700491ea605392bf019e0bc423b44c7863a131a3c8c2ff073a54723a3c30903ba55c2396c41113951c9622f846111891c3640e8c288cc30114b0981288cbf0bec2af465b8e360d6232cc24b05d64e1a32ac2eb0496513c93985048ca7014c690464d87c2482a325c8191026377a31cc639022a046c5b546399676045c68e462b8682076e3d481da8b9f1a04371818a801f003c4cd456f801e15ba293c00f0e59147e007870c8047003c01144f5801e1e42274c00f0cc1133e0078658896b003c32942d5801e0b5224fc00f0c95071600781c488df003c31c4467801e18aa232c00f0b9d118e007852688ab003c28f43f3801e13d21cec00f09d10dc600784ce85f3003c25a42b9801e11ba0e6c00f08cd072e00784648393003c23141c7801e0fca0c5c00f06e100960078024817b01849bc4095a72a2022010c73f05f1005ea13812c801f02f40078021127a005a010c0bd012a0084007818b03925022010c00f0316196c32681cb004207340e3809513823d3c8ed89c723fa1efc9e08724837702aca7b8eec801f003c18180bd03760c04007c00f060e0ae405e81ba85730c24007401d883a06fa00bc9692bc5003e05e8017001e06d41868051102a206457d400f817a005c22b8455073a114432d8655001e007405c89b9093e1d1c15c92090cbe288c57d80a50e6a3a2232fc9b912dd0ae605e864d0cb626e4007801d0172195432f817712420ae44b7c96f137b205402849b9861a005a4b7c01708ae11544b7439d946e20544de8a2e857328dc51189d9140a02940678e66802f02f41738017146e288c1258a37152225a415c89b910ea227ca098ac6802f0c3c05e89692c1207240078017038e1b5c04a83c5073a090a4dec1b512df25bc04a42b9857206c457a49b9946e1e2c50249b5a21617924d3c443042925a640e8968934b0784ae0499b882a192a370c7830dc21e122b7c0db01b20094329856e92fb1b5c181886b848a010411f407980f221aa4b9c7d7064a0e824b5c2ff240d1ece21087b292cb003400481528e071fec381473b80021cea06ec5f501b90bb6176907291c71da471048dd88225692429c00d10a50ab621c82ac86eb0f8c1ba48458f3e2d52206c3df08192036387942c897712ec44347a180023c1a13dc40704f518e605886388b9f1a3c2e7438f887e0e3a1e6c3cd280d13d621f84f48baf0fe446e43c9879253ca2cac61b2a111416204927a898310d4aaa43f1886a21121d5c4391d2d0dee217859486eb0fc42eb435b864a1e5a112c251058108563fc964883770dd4112418f87560c4c03e4127883e141205ec9650ff202f420f8127241206ec183897c824f085405e841f12ca072c0e3835b0e320a7c9f789bc817b003c00e8127017225ac10a80bd031e25949dd835b86f6014210ac4511279049e10a812712ca13041ad805089830854093896506f60d6e1ad93ba876b0bac0698972842b25943d0893d08a225ac0dc41278ff2196c326818b024e085420a87a108a248242e8940d0e521de418296412939)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5bca288d8102a226241d68313070a266a4d6c9ad135126ce3c5876719bd26b60dc87cd133a06e440a830b082651440a88d85135a0ea41d684591a8a26c61f181dd23fa06241ab49ad983e104c18594511b0a04dc67880cf078e038c849499d933a06e420994f91916306c67682eb0042380a4cec99d1353206440a8e1e933b26741738305102a307c6478cf10042381a4cec1b9082626741d4923b0826514440a8151183e323c6788d85019e0bac09b80e3212126760dc8413133926865d282eb176d267640a8c1f191e51446c28151026e2674a7c8cf0933b0bac4cdc3c722211de63bc93ee92df019496082ac9277115449048f98c1a141a1c2c87110e6214445b838481ab188c06a48f38dae4f7410083bf047e25844be92af0e2207ba465c2df0b2601ca39bd61d1005035639b80d5057e3c5a424c43d1395201e186957c8fab185c26c8f1701aa1cfc8e547b3881e272a1a5c34b25611c8e00685548d9f0f0caa1463584a20bec391456b86165142230c41f11ce11f48478687100d117e3ee8064858b1b3c3c24173858a05cc2f7845f08c2185ca1f936e8ac70c94a4a44f38fb21f540c5445b84ae12d20b9c84902e615ac54282c502da116c230845f102e206c57b8aef0c6a2ad42fc88c710c623e4488856314963904aa586ed143a02ac2794563858a17e40b987b3143a15742bd86050f32158c56847b3858a17e40b9845b08be02ac81b84f315a21bb47a6463582e615ac542881b15de205c57b8849058a05b4230845f28da182438b8ad12a0220142fa8a4b0f32231c31a456b82e61ecc56882c50ad617ec03f8af68ad7117c23082c502da21244638863058a05cc029856a909305cc42447b382e60b140b6846108be17d40298a4b2c0a218c42488c68c6b24442b1456b9eb6292a2b1c2c508b6118408e856a8a4b0ec421489b2898f18a415c81ac895710842928ea30c6a13fa22ec0af01660092162c2c5102a0b1425584c70f6606bc22e856300fe27e22b1c61708b611842f48f0f0f324cd42b1445d919601fca42816f0c2e206456a953b08ba046c52748cb919605bc30b807f2a762abc521811b08b9232e0b7861708c2117c2f588c7111d1ece25584c7035e23ca263c2c513520b1440e84c68a4b013493893af0f65131e16284ab08b6118422f84c714e617ac78793ef0f321bb4a138a790ac6245c47f84ea898f0b14255815710322a2a162c4ab058a05cc56f84c70a4a24ec0b9953b14960ec41d688cb1509249618684dc8a4b05cc57b8525124924ee0b98050924b05cc57b881315dd155e104818a8a4b05cc56f8525035e27f4312855711972994392c4390deb104c4e5455782de05cc230845f256221c449d85a115a114960b98556898f05cc26389fd02e610dc4ee8ac2898f05cc4ce86f50e4a131c210860d02e6116c9f78f0f00a21c6438b852528d6287455a80a920d9131e0b984c690931884561472583121bd60b9845b0b422b440d78a851196292c08d881715ee183421084ff27de421ca3590e08c6b421c3d944c7902e2bda07ec551028a047c07e44ab82e6273c3928173139e26fc30a82c51392116c230845f102a20644ed89d500fe1054a4289c322c626ec25585630f3220242bd8807134202fc37680a927ce3a0473c85a70c6912ae0b99335139d117622d846108be17a442442c5858a12ac22e89c3098e1bd44d844c7903a12aa22ec2c509561174263881d135a509c53c44c7827225ba22ec4ab058a131c492845d12df06bc4fc807f102a281a22ec2c50956249422e84610c26161c41a8937103a29e4a138a930bda18ba492c9c30dea1c9640e89b08deb01fc40a89da898f117423086130b0e249443c944489570b140b989cf15a205cc30e84ab137227f2255c173284e1bd2162c173058a131c4e789fd0e4a12ac37acaf702e606bc2abc817150912ae2ab848502e6116c0d788cb150a292c21583b102361bd44698913095615a237ac1731d4e239c50e44858842183437a84ff009a149424286830f651c960b984c7139e155c2bf872512de266c2f885f3156a2bdc0b9815700a1266e0b9845b08c226dc48885650236266a4b7c17308b611747bb8e49097e16c2392c173058a131c4fe89cf0e4a17c44e08173035e206c54247258aae15fc0b9845b08ba1c947bb85b1096e3df2392c61d08b611844db8725122225ba4e0c081098e05cc55a8aef139e18744e0817308be014c525811b138a4fbc57b85f30f4601724e2c1730dda1c5c7c38af6938305cc55a8aef154a14d422d8f7c92df05642b244c7903a17a430e845b08c211743178933126a24744898f6d0aca158c3e8879912de046c0888a59147e26b41dc84c6935b205454949a9903a2a4a4b7c5e90c3a25bc31785e908b6118422e8933126a24744898f6d0aca158c3e8811102361e640d789ad096626a24b7c5e90c3a0b1422d846108ba18bc4998935123a244c7b685650ac61f44088811b0f3225ba4cec1af1509266e52588cb82e6014a255c7991e1d0b160b9846108be05bc501861f058a271c41a88cb0bd217c44e78a8515ee2ad420993bb00a105ce2d28173036a12ac4ce89c1139112ae25585f502da266c22d846108be231c48889c4933716944cd81730366169430e89fa92df279c25989e282e712ac2d2817314fa116c230896f136205b42fa81170aca) (q (ReplayFast.packedGroup 6 0x218c8ef8f532ab636124dbc43711ba381ca978403136d27de98393e893eb0b9c21980cf05d6323c20894511b0a04dc0cc8871109a06047ad81111a8a0f040ee835693df08c46fb85d9183e27845c980a71c0e11de068847693c306d40f449c78f1621d441b82b11c0d26fe04080f2936727d45d249a18ff64a224a1c7310b251c8e18492ac8c871c8c9d3417382e6190a001c173000513ee0b984fa906305cc418400782e6001a466c173119920b60b9894289db05cc416437b84a612d2118c81700c707a403184ed0b5e07a44d989bf13420c1429b823103660dec20585fb038627bc431886910da477c425898b138e27841de86d70e6d20a6414814e8e6f1e1437684630e6d27d63b38c7a938f070c1828bf7174a2f2404080a501e60314a7c83c707b6157c4e38bda93df17ec7ad92df188508c618284110e362374128878504620a624d0c1e90b5e07a41bd89b3137e06cc4f789a113b650ec438884d25be3b1c2d58c8293df14dc4f749a1976e302c5fb8ba51342034c04095d493e70c2c4cd49ef8616271638d95da937f07a41bd89bf0b5e06cc21d85fb138a204c7028dd9086e18943b380d10102398443882e7109a1b2c7ad8d42937f0dec4df81e89387020407b49bf8366038c072812f138a276c4df83bd216650ec438884d0d4e056c0af909b1fc200642d792b6937f054484d81371026360a4d9c1e9137e0dec2fd89b30386270c0d98d2918023d6c43191df0ece378a4e1c9bf03d20dec4d9920110c606cc8ef89c31ea62786aad87671ae5270e900886911fe270c5d2944f1815270e0e18bc9240221a447f80a7060a17ec20888dd04a215ac1d48bdb062657640e7829918161bb49f449b38bf626cc66a81b31802033ca1d8871109a3d6c76386a7138634a46f58111082226ec1e187bf24f126ce900886323be06cc4d989e08ad710442b549e1a402218c9178bb70562302a4dfc9bf06f617644f0920110c6477c4098c1d2ab63d4c6c149bf86f617644e28813137e33ba4f6d2bf256232ba4f0c8131be926fe3c5881310e227846fa4931822a045c69c437b83d224c40d98b0916fe0dec0e18b41080a1a3c58e89bf0b5e2db24e7c5f30f46257a4dfc76710ee10dc068862302de020473089d504c20f547a9831316a11a3e21d872c86f70dec5bf81b3161214dc2fe8b2f1e2e21d442588370d1e273c58e468f89ca0c2c38d89bf01021a3a1bdcb7716fe13640d98b090c4603443b3887110ea21cc47d8837116e513c158852f163a2cbc407841106161b3ca288b4106f62d424f5c0a913cf092c17582789263204c5c845d9836607a2276c06303d22d7c4e684ed1b3e16ac2d78db11b263b1c08b808110c621a4433884b10ba058c0db8131245e2d7c31385d918be029407980f9018a26e422181ac8bb314dc2fe85ab1b621c6c6d4868f197e0bfc05a87851a2604ac3f785d88d1f1884069873f01e614bc04e84d70a3513b65af920110d223fc05385fb0d1e32fc2768c5f289e36a2276c2ff1b5213649f484ed0dda24c46c98539295524c623685ab1b611416175824b0a091a3e9008863245e0ac46d441e7814e24c205ac44302ee1c6c20b825105fe1a3c0f3949f081a02d41ce91ef1289278e6c9853928b1277e08b937c93bb020407c406383d206d403149db819e034466f49d5a876099613280f288ef11dca1d49c590263072031c2b503d22fac4e68063138a36a42d7843728b621dc4cb8875106e212c43880d1044a317c20486250a6e05bc3008d930102398407982e704c20274134885100b60c4436b87270f0a1cc43a188110a5e07243e384d72c32123428b49c583d227340318537056a2fac0718da90b5e27124e7c2eb004127163118cbf0866033c6c980811fba398417389b918be1c6c4e282330f09018e4e682b517d607a46cf8063086e189431b8da901a2516c438887511f620dca27926918be1cc417f872680c7367c15a8beb197e033c6d48f170c4621d441b806324d127364098dba856b06c40f4c1e91c3a0ad440b8db888a71c6c05b847a844b0bfc11241e9902a114a08fc2ff04a2107422181770d1e527c0f4839d05c2251408f91ef063e177480d49c988ce48c24e2c0b72a6d267604e846b09d9114e15a881d1b790ade17784270496483475342b5933a01444ce89c51c3a0adc15a81af171d0ad618285fb0816014c6a08f5b10d223fc15a841104a22374a288e030752360418995d9039e0a6414b86ed0e3602749f48df2856b0c14a7c8c8b014a014c6a08453138e0ad46c049c79eb6476408a816d08620c4c1d695d92c1e0f5215ac3db07b20ad406b49c5933a387415b8ced035e10f40288b8f00a635042fd8f5b10c622644e2872d19152716175824b2826380a367c2fd0d9d270e96f920118e5267640a899c938310f439649bf96ee266c5b649b7878235124cec9b7056e26744df81af172526fe0e18d45107b17bc41e499d933a0ada157c0f9055e03ca4ddc30b0d95267621e872d035e267215bc2b7037926e61798ff2936f206470f49ad903230724cecb9319e2323c1da8e0693371c6c95642b7837226744d68e1d00a2104c185899b19da08946f9830b183610dc31280531a8223741d494511b022624aad831310ea21cc41b88b706f60e0c40781f1056e0314b08499b8616014c6a08405183610dc209878b1836) (ReplayFast.packedGroup 6 0xbdc1a680f0890f1df4181874e869b14dc2ff8627269e1c5c0ab880527760f5c2f187f90e3a51b42d787ad0fe61fbc3be839d069a45e41af93772716090c0d6838709be18ea1a6c51b0a32137c2469339056b0e1c12140f1890e08c409382f701e24d3c4a182e7056a17fc1a682f318e62c7463d95270bf221a443388ff11564f7447993e9188631443768115100a1e640c7434da69e250c17382b50bfe367c62f8b5f1b52101c2fc8eed10d2219c47f88ab27d21bb4135880524521e6420d8d13022a0d341d688f31aa503c6093823105ee4d3c24380bf01e208c49a785af09d610ac38f44eb856a4f7427595270bf221a4425842b13ba219468f44eb93ea2d045b683b10856547c4ee40f1856a367c62f8b5f01e23bb4434884b13ba364c29c830320d1126683f880f210503c64a18d9f18be2d7c65f8da90bf203c2243c4870462049c17b8f0f269e4f740e686c309320b9c4a18743040a258446587e70d691266118942703624f74787879927de1bb49a7842b093213ac29583b10a4a3a9c6f18dff11a61e6e054811b278d14ae6948d31015211da275c42b13661e6c62144999802302c5d28bc9182602a426c83b10be213c49f68ea6890f08c409382f727de1bb49a78d9f18be02a46d484d903622fac31180d10ece2754438887500f623ec41b84ef0a5611ac24384a513c50bde42a8231024e126427582f7183a38149ee88e71a86149464643c98e160be217bc85509d6126409382310856239c17b8c8d07920fec5c880a527ba350c45ec3b1022a552242ac81b09d713ac24c823111ce0bdc5af8231024e239c62f80a527ba344c200811502fe21a442589dd0b5e364a275c499024e08c46dd8f0f284e06c447387991b622fac17b8625086e36a4068953528b61ccc04e887110ea13fc4898837022214bc2db95c48933126411881270bfe4f7442a8df51c0a350c2758b91014e549c2fc886911fe4fa43769229083e0bdc215886489d737d426c942703624fbc7088c1d0dda17c4214945b10e223ec275846d0b5e376242ac81b09311e6e8ef83f907624fca3c8c41f28dd1c7e9ee8d2916ee0ff44328115076217d42268deb11a61edc426937f056a05fa24ccdbb1b3e12645f58da9057f034431187670e660afa24ccdbb1b3e049c11881b116be36a42fc80a70bfe4f7468989d710d223fc9f486ed0df248a420f8c5e879306c4093c4991b7226e411880531a821c7c7018127183610a4a2d8871109a055ca368b8f2c0a383a093ce0300a635041e48ced024e322c179842b02ae2e3ca368e0f0bea21921e4c0531a820fe4177842701a6055c5c7816d11ce322c12580a50e7e504c42a82b71136224c1e4471f893236e44dc82311be61c7c5c785f91c06029ca938869109622f467680531a8210ac3448c8b05e6219238fce0300a63504a988c8b01520bcc21583f9284e4fbc70786ed0be24fa448188db27b11a2638c857b0e3e1eb43c84499937208c424c881d27760fdc0ab88e716be317c30b85ef014a1e6a24cc9b9037e20746cf82310c1a157462f80a91e1e1e649f786ed0c2e509ca9d8d131b6217ac08d862f126a23ec48995c6824f1264093868904a205dc22182151cf61e3c1ce880d031527ee2f485eb1bd527e6058802493eb0ff41fc8b408bb307440e985d893df034c201847493c30ca491f84fe93b7046c2b349c7884254eca37812c938b046c0b249b9919a36e440d8e1a919b207440c8dba85ef233417b49439372250a4dbc8fb289d258e22a877e928730c41778c5e919b0bcc17a8dba85ef317c17b8c8c830b100c0c248478c92452a2ecc4ed1199119640c8b908893276ca4d4389ab96480215ac2b50152029c58e42b598e602945bb423183d208c415a838905ce112470f85370bb236f417984648bb3112470f85d919e206d40d98b93183e381c3b38871109a070c3478d45191e045420189aa8bb3112470f853705ce0bac232c9c5191d112617b82f505e236f464795fb19e10e260f482310bb236f42158389183e381c068846528b50e2611885d91b7a07a41c48627088606c45c985af0b56211c2248ddb1c26219c04089c3022e2174062956b02c5211e2d581b11c2656d45c945d983d208c40d98c1f1c0e03442328766871308c467881e90712307c067878b08cb21d44258464871308c4678838903d206c45c98e0701a61124232c9c313c11126423884d2b6a16ac7094389846233c415a81e91b7a176460f80cf0f1621d442583890a6e381c01089c3191e376c38d830b29550e261188dbd0bb2307c678878b10ea212c06782b503d2387c70380e301ca270c98285331bb50ad611881e91bee26dc6de82b505ee0bcc22582ef0892387c6478cf10dae119460f86251c0e03443b3887510e620dc45b92690e62203cb158d85026e0e244b181f128123512232c2ef19e20bdc70f82f3191e0b9c0bb81b108862e4c7039527014e17e4310886310d2219c91788ff10ba4fa4376877f0e621d04934846501da351408a8168856b08c44db8dbd1bee07a415a8c1f0852271c678881b1c3e381c31280d10ece11dc73088750152020441b8c8f1bb649a417f8942938f08c415a8c1f138e37da15ac231136e36f46fb81e9056a2e4ca9380a710d2212c4ee89e18b5e376a4dbc2311bee27bc2ec8c1f13c22e4c05385f913ea33c44db8c8f2856))) (q (ReplayFast.packedGroup 6 0x36da02bc4d30c1a108408e805718b232e46cd8617086a1cfc12580d305d6504ca028f0f28de540444d85b70b821e646ce8d0d1226276a02bc4d3023a17aca9d93ef0dda015c65d8c5b1a1e292c30b824b05d6100413c92250c5d015e2f5861500ae293435840578c2a17ac02b4a55880e19fa239c0ab08e5294e40c8d1694a3045c6884a4f9032368a526cc29015232e2525cd9b0152316a524c7351b59291e8d991bd094646924b8c03f12e129160f7804b008e13fa01fc03d007d290e11f935b0489007e128801e944f00ac51383ee8b9b17343fb4a4190b62174489893727b618ba51fc4c91dae0a6251ed09722260aac8874a3b9cf6094410b820311b657044d6935708a928e640c8b98946f04dc2178700946b10dc3804a33901e40ba517c61524d128b62518fda92774a7c8f4420d867a539200fc20d1276007c1fa47df841e1f7a515c251040626944d69357070d0d6617e825108220d62514c02b1c62289e37694ac92770c94107893a944b17bc23940eda15a459407690168fbf1f7c1d14a23859a0912504c6a504890d661ac8a090531287620883c7060e210a4fcc0cf13f124fe00d800d2c7e131a018c11d082224fc018862d143a210a325c62d0c9620546f04a21902a383250fc8151bf9175640c88151c31019e0388067048914762e485d50a3927fe32292dc8ec3068c0dc475ba5ea1d848dd875b23851d863ab8761237927e60688ce4925325049bb466b80ce4e0a018c5a7023a00c449f860d0a3e3c3c4ff93ef11ce54ec03f9531035e104431685430fe61fbc46e845907c619ac4fc89291bba460c4f149f981ca125404382470bbe2572018c5a7006126c63c186e10e9d0b560698c0880630474018830b05aa0f0c4d889ba85ab1684316811d00620c2c2088a1d08b20f8c160853b24761b5c50889f90f061b8416a874f25da1fda50ec3c7023927be40a8bbc8bc318642f087d292d320546674541902a33aa018c11d0b4e18b42a08030927f0c1c08e4031835e104418394f901ca038c3168031010227bc208945102fa0f1c22c83e30cd64adc043806b12d24594856893f232925a640c8969108a2e5485149efa0163f7449f902e80630394325803112d242fa49fc75d12d115a618494ae823b047449f8568901b1cfc4f745698c5a15a44069325102a207408e85690e3620346db8a1d16ca17a430b953f08e52876406811d143a15a2406c5a1103a285c40a86171b6e20345b284030cfd287638d953c901b18b40de8569023a089404dc981016e1c6c31483092bae2554406809b035915a62b488829437485c4af45698ad2134a430c313022a218250cc8151b4915a640e811d0ad2168408f8df1102a185c6d78da500ae33122b4c5a1103a285c08e8df10dae205430b8db71b4a18bc49a8937122621742b485a71b31285e40a8d1893f31c543238645061226944fc4569823611b4440856907520eb43cc94e70fed24fea9884d28cff17bc33f483b823618bc1a1883b127d047608e88e70d83207450b411d903a04743c88a16823b207450b811d0f723c3c40c91e71b6a368c6d686c116c5047640e8a191032479c6d68d1716c61854a61811c9433207450b93ef0dda3c3c3cc881923ce36d46d18dad0c2a18bc49a88fb122621042d38d96942f205440c8dc2942b35446a7846d1a99284e2e5936494230c24aed4a0f90323012506c5ed0bde2d92505cd11022e2ce24d3c251134d282602392ea823b275c8b8811d1b39281e38c8f4c830306045b84a0582f25242501c48d275e0a7a500d1c1237e43ec8d085610ce61e1c31540998dce02624ffc60d0fb2147a4fec41d02ea0fd4a8a82510e9d27e63a7877e93eb094417d82968d7b137c28e435180020d420ffd42903fe1af48ce49b9885610d49b940b1815a02c249ec44312792036275963f1371173632287c48573511c406409b829205141f3809a816302c415c409b828a107415c812d015a064c2e6809a93db094417d866a8aa318a406c855108cd00fe01f84fe892b125410586b493c704b401280ad09fd276627589b9a59a04b24d9c01b0aa315447e2466b883a19aa4d6c0ad13f1250e38c896a91e70c8c10a48eb934a0e7246dc25105fe0a5a465c5e90bd62ffa42ac81517e120b640a881918491f9e41688eb091d1e7614b829b0cf23f022f1c79d0c5a178a3cec0f104621c7e21e834c8bc7002c0dc452b9e1e07343f887430f05002e11880f129fe002a224d089212205647eb42f7889e0f0482e400b81e206d417b823100161834a06953b0bbe0c3422442f7846203c400584150dfe0bda275c015001204b217bc23101e2002c27f82f7036a3c3c3068507287a112620a945100fe0f1c36b827f047e4cb43c184d10b610bde078830d0017002c11880f1036a0bdc20a807f29f255f42248050801708c4078800b036a014417382f7060213fc04e89ad0f3a13aa005c0f1001653fc118400b81e206d417b8231001610e4028807f0893185c4d689ed23be24cc09783938bd218ba097c8191c21002e09782f7046218340ba80f1082a1fe403f953b281a003c38e88e71e1e1c2c1c9812d0016006412d83f50fd60ef417c9402825f0bdc071844901e206d429f812f01ca42fa1c9c01b020a0e4a275c81919dd0d3618381f685ef06bc0784127873a1e02078c23105ee03c44ec8231024e) (q (ReplayFast.packedGroup 6 0xee43dc81eb29b20be425a934081871db49f74057903a015c061813f073205d45278a190b423c3ca9d87f908421a248f38d9d0f321eb46868c590802046c3088d4f08620eb423b831317ca2434221824913c20fd2308c13f00ae18b401481bc8733134c09fc13f018629a401886171032205463b8dfd00fe06bc6f78a5516f504fe02b81c3060a10ec0618815146e06bc53e8a6d006207dc05f8b7d18f235c46978407014a10c41d68313073257641e3825f20c5030e3168a79018619bc34c87f9006218a402b844302ee134c78793ef0c1a10843da87b90f5a04fc30885cf140a00a4194466f80ae53fc061862d00ae29e429f81af00624964054872b088602fc83e86f90dfa0c0401483c70d96362c83783ad1a95156e181951c818719bc061855b103a185c2d086f32a764fbc78786ed0f3217ac31789db12691bce2ad84d28cdf030c2ad80570b4229e42f5862d103a06fca9d8f0f039a1e640148a408187015c18180570ab6185c53c85eb0c5e205440e8daf09b22a3c30b8031150602a4316857f126624d44c6922f11f6030ca1b866f0dda1bcc01486d71ab21dfc3c284310e6214ec4088a2f0a5212843e787cb019a1f9a541c81d102a31922adca8314f2015c182844303ee205430b855b060a06bc0548b850bd618b4317893511f64fa437685a71509156e30b85eb0ab52a1629d95da950729e402b8305035e110c30b881503ee00c459181c30dde31224e2c3ad138900a60a5802894ff2c849318a25190d276e2f588fb122602a4a1b84f10b82343c4ed8da6948300c46258c5d18760eb408d8a411102124462b4a7d877a514453dc3d925f128de51b80568783103c1e094a294f318b453481bc94ef207440c8c6294eb0c0c3a195f894d3015ca7c8413257529969458e14946f10ec37a92ba93c308744f04a0fa52651424cdc2010485250e0548b128d8b1d0c36249398002007a42ac81d10322fba3eac81d10a9190640a8b648b8f04449db44778c3218fa0c0cf5b1dda3122044c9191141015e04480570c5a060440a88190c2e336c66c841500fe1f546698c9d11d206bc5d8863f030e32aa0c0c08900ae060423b807f0bd6206430b8ce9006230d42de862f01522ccc49a93ef1e1e54ec47d89130dda1e6465184f10236571223bc1810b4e11dc787879927de1bb402b81af0112185c03f85eb0c5e24cc49a91df11f6244c4cd955b100e250c4208ca888ef190402b4473902a206467b41818112015c0c08473035e27ba239c815011211cc65a85eb146d11ce02b80890302104c40a8031186e02a40d7945113de0b9c23b8ce4830320540188c370c2e2cd423985a10a81022604485e90bd6179c02b85c7082a299c03f9501035e232c40c8def0aba061c0c045c7811216846f845bd814e045c51280dd0b7a16ec434886711fe24542e348498df244aa2e3c4f10b8e159a31ec1952471171e3768a68823b102437e8eed0156218c434900f11862254862409f8c2a1bba044c05710320224018809f18ee178450781af16f60ed46f3409f811210d402b809f00fe1f542e385e10c7a092c42481af1e1e2ffc5e28bd50f320472424c0570c82027a31ec415006221245cf45c780ae201c04fc031011210d440a805718f2092c04f8d710b8e301c21e863d0f6634ba31ec057006231e42008313073206bc5be439982da0e64a1545c7902a02240188c7905d600846f4409f849610d43ee83bd013e301c0d792f916fa0c442a1c16d2856101c1cc409f8872092c175843502de1e2c0678875013e227c20082bb1a5e12560f882ac830305bc6388d691a4e556c5388870811312542e3863d00ae10f40fb82e7078e00c40d786171032169c05f862d0a8618bc49a8939109a212c93180f9011241bc0af81808c7b015c24a85c700fe185c40c862d0b4e06e49f78f0f0c5e1bb43cc893511f6244c2f08c1710822fea2e3c0310c2e206440a8c9501520bac04485a71bc10196032812a892b015c2e380310c7a4fbc787953b039a1c4452286c3061a0f1c1d589610b4e1254996827e901b4cec2cc93b48c7b00c402b862d0dae0c3431e8a650f091f6632c8c10811302244ee45c780ae19042e347d58f7255dc72083c303961b5c3ec87f68b8f1f5402b88150c2e00c4539830d087a1b2c40687dd02960ef42e34a73970a1964591480d886a05b4406824b1dda101c32c88631af2441c69b480d9902203462447d580ae205401887d5161a30441da8baa8fab10d40b787d519022e141258eed080e218c8ef88c32ab651141888d79026210e43ee83bd074129c621a8e9e94df06540dc4a6794ce433a536c5a122c529ae0d78c0694d31e64a584a6780fe458a532d12f136112560e687d90d8609fc24a803f010d266e5d7884117691b16362878292872ed4aad8cac80c31ccc5d9400380c2000a430c30913350d76201886086a30d741a840638ffe018a0a6c43102991a6636092a48cbf107c4a145e38062178a2b1c7d70ac514b6128865e89f7100429640038d3a000a237c69909f50a4e149846e829b04ec0a64945888625123d7c4070f5d298e2f7862e94c304549be4a5f8bd617a46f74a5d902a366252dc8151ab129661d691f688e717ac239411d823610049fb4057903a015c08e8a57902a36ba08ec0571432047402b8815149b331432c8c649497205466246b1902a) (ReplayFast.packedGroup 6 0x2dd209fc115022e349a08fc465023e04fc40e8a4e827f1c7c0d78057023e11942de813f0bd601fc40c8a670c2e35bc6f7813b0fa247d441a89370c5d04fe392871f087a16f420a87f908ca047c40c945100fe06bc1738def16f6151c13c813f1a5909e603f8def082a100c9f1855910d21e6444a94b10dda53e41a68cd918ee092c0528278827f04fc3dc86e51c811c9602b8465023e17aa38fc5bd08ca047c95d871f10323c3c03f953b180a1e646f78a5f117634b238fc71f257517ae40c8df48b7b047c2328819143d11962de85eb08ca1c94a1381af103a479a392c5bd0bd617a42da8465023e015ca1389fb119604e421b8e6b0fa235a440e872523cd16f608f85eb0bda16f440e8da48b7b17ac2f6811f08ca16d46f88a6b00ae047c6fb8139086e39ac3e88d711da220742de8da48bd711942f5953b0bd61194210860d10121e6440e811f00ae223c0059427035e34343798d9c911f11942f5860d084220243cc881d023e23a4a13888f0e4a34345f28d9d117710dc4ac488f911e2f145ff8bd519e6053445d891a911f04e4197843712fa349c4478cfc92fb21cc45b8871122633cc0a68d6891d3119438fc057001517ae40a881d08ca047c02b8a191bee06bc51a8c068b7b06bc08f8d2f00ae37dc2098c07065e21cc45b814d030e35c2232c81d0bd6184c95d811f0e3e16f450c8b5b2a961f0420f8c591b3a353c74c813b0fa2119443145bd823e19bc2de843d1376070c40a8cdb18f20ed46f4471f8bd64aec31681bf023e10f43e585bd0c2620543778d2e8d1b029462745eb823e015c3168d9f102a23a46fb45bd902a2df22c8c3b107f2113208fc81d023d04be1d88590823f015c08f812f0b7a17ac30684211e1e2334a80946f0f32206468b86f31b6917ae08f812f0d8116f6269812f830206bc0974465923a47d2097c057023e25f40c0871f103201fc21e812f08ca2c840fb8301166619645c144658c2617ac317868d14fd04be2f584650b7a04ba38fc97d0e3e06024bec181035e206408f80571352184c3ec89210bd618bc49a884d1dda4962490c62d1439215608d8b4e8303015c08f81812576002c7878799084218342f5881912422154197946f12f9248602b8181001617ac40c8f0f0f3228d4a9d807f124125f6a8088711b6a345c4898cf292b3046c3a94921979a1bcc60b490d822a3822447c7d12b85060602b818113511f6640a8b9884172064510418194f220b2092c13b02722f4208fc5eb00ae047c0c0820b035e185c447953b150a18bc4998935123a23ec3ec84190bd620546ac813b0fa23e842c486b10b8215143df812513391f66a9d87d8911f015c08f8181041606bc30b888f01e224349f78f0f284e1bb407885eb0c5e24cc48e892119f234444abc13b0fa247d2490c92101e124362f58a170c5e24cc4598815029a3562447c057023e060410581af0c2e17ac005888f27de3c3ca1386ed0f3224343178921126a23ec4be49218f3217ac317893511f6244c6798920921b30ec3798c5c911f047c0c0820b035e1f6622d8815149a295a105c11f0302082c441428184962432105c0570016082c0e1953b102a29e45de87d91755082e44781cd0c8a29143618f0f078e0c344b0827f0d5a082c01f8280911f015c00584130c2e17ac40a818714da223a3a3c11b1afd060608f92bb09a60604337c43d0f95120639f92ee8303015c1188613087a12043d988150c2617ac3378181168e2d5c3178957029919be30985eb2985120649288150902116c5398b34890320542f594c30301107e3dc8e4107721c4438282f906a90dee17c87f686cb25644e2411f8bd6047c2bd95310f22552c3cc83650c2e178c31789350bd60dec59c866f1a210dee489884d27c627821b2c57b0f32552c3c89531083e17ac316830b0ad6178c42186130fe218bca218933126a1cc44c6884d12261f8c1b28b370cde34021b2d3e319e62d3a0f4c7a319e5007e17f801e823f015c0f48a7d150a185c2f5881506ca0dec68c811f0c5e24cc49a891d122612046ac87d1027647d435886d7078a1d1c3df87f68903107476889db0d610dee40a85eb0c5e24cc917848105fe0dea240c8150bd618bc49988b3029a3564917801f06f733141588a56803f110420e817704a2007a1b2c8150c821bbc68c8a63014e24d4512884d0d6250943df811109010d4620b817708820ee418e93b729b20d94a8a81eb06a20be41bd4a85902a36f253ec62d082206bc47241e983d21c649f792ba83d3015c30b85eb0c5a20540f48a7d146a1f5253ec56b0bd618b4317893322be29b253cc5eb146b04e451a4a6da3be22cc1978be1029a2f3a534c877132e1f8a520c3b71ffd28de1db93b6945f23e40dc4a0582762712498c9311682046c5c349e199e62d724cec607032626742be49db863a0edc0ee836327523d3a09fc31d088205dc10a8253082e545409f437b86f615ca372d21b07721b9492794dc92fb02a49f48d0e9243317405493e91b4d116e1df8303040225f42b7855f08b638fa3f3c9ed0ade14b2056d2fb2b5604b200fc01f13421c5422a839d2af1007e17f8251088210740ba896b05321034056801f07ea0b6c06d89208f9710544e546f382365292337c913109a17ac2a3811701ba50fc273c4e70ac9184603f8d3c87330a7414d83e904a6077c25a83a0827f)))) (q (q (ReplayFast.packedGroup 6 0x792163c32b00621a8c07ec0fd065600c418081ec81fb0cac01884430d9607b2008c11f065600c400880db01b2110c07e84190c1609f40d784e908ce1acc0d18193021e17742a9867705a60b1c0f68a6d0a1a156a07ec62d01fa06fa105c81d0c8103f626d832b0062070c07e86150415004608f8011065600c41ba81af060607b23d9c81d14ad0dd631681bf00220cac180803081fb136c17685d514aa4962008c11f078a136c1958031088618b43d980fd04fa1f0c1ba80110dae080c9ba824486eb1ef43d8839d05c229d41ba47c388861b2c36047b3865600c422186cb09a5048609084668023214c4e480108e03172c9cb46a38386134a169c44302ee036406d82d30d451b163f783688bdb12fc35a42c583c655b20f2ca750832079416d82e10e820e1c3e181c4824f14d436281c9058a049a12cc25905c107961f481e506e912560bb911881fb110c07e827d08ce48c426342ab8c9219143f0403194f200c40c080890bda1374173862d0556047c2bf81b90fb2249441684331cb2033c92c896f10ea092c3e3889f092a0aea2f6ca7901120604018862d037215fc316811f103e1c0407185ed02a204e418686d70b6214d44d887830d5a28f22f6c81f0afe18b420785ed0e0223922f6c2ab023e18b42f683c3061a1b5c53e87f70f6216c429a8a6d0e6220543d94a7da6921e0c29a85b094d720545f04a39902a362a40fc2ab0afe054440f496f827210cc73585b50bc1207e41680cf0272082c07280e30e7e426a3ecc31d078607ac21c840f02ea2604a8a82f912dd1c061e1840f0e0117b618589bb07c60b040dc445f8db6091a018c031055608c2176ca39103e1f62018ca6b14f2060417681810b4200c402b94850bc217b42f4845f0a9a3222539c2eb262d0bb60188a730b42496410582ed10df21bc2f04a7389b6015a375c6eb0315293639f8a4c8f671ecc5d54a6b830202245354a6d8f021e0c36181c894d72054018805709b62eac608854d886a1cfc2a647b398221ecc5f04a6990322ea2526c735181d288e511878294430244012486f8bda17a470c445f8bda17a4700418188be29ac0c0845f149a52145394181949a111c22f80890302327222fc81508bd15064378e4a88bf29e40448a6914fa0aac22f8cf1065e21c4439884d106a0aac1e1840f0c5a150459a884328620c2c61b4541881e29b41e1840f12ae1504380d20507c2272a22fc45f086e1684510870088bf04c409b845f196929f615589ee94f302244414a4b903a292a536c187196921be43787a4944317b42f48cea811302245368a2114e720646514a6d94420224534c11f09b611ca485c90b286128860448a691442047ca428a6b902a3292510c11f290a28840d78815166a30dc2f79431109a24d43d28ce494d30224526c81d1932047c26d8a4a876b082418d43298f2a0ca2044c089149a0ed4532892391ce047a1daca4d103a022449181af103234d45a283b5188d299e3ee940294cb206440a8d4a949b20740448923138220740448923149a297ea42811e90d708fc4358dbe949f20546924a4d903a022449181af143e29141da8a49902a2d1a522c8151891287e40a8d369247047c49188e7142d248e529811f1876343c1da8a1702ae2ce20f2c1e521d11ece216854c858b14d4162454d85d6092c30a80d3262e501445085b712321e9220dc73f149107b63608609143d02263d98089023e136c207843d102a06bc4e58a388113047c044841b0c124eec50f4089903a1ecc320811f011208c40f68a568243068c09041ed902a10d4360873f01a607b4989854d1506356412582eb149d07b630b860b0832459c6db862f124624cc49a8d59131a48bc48983b9102214c43e38d990ae61b540a38143148a11740f6408980621684541916704960bac52b941301121e92522c923283a35643cc83b90fed0b0e0f882c28f672074522811f09b61cfc40a80d3076a17bc52687b318ca178c3d28933245e14c44308d98949f1f441f84a4d8c5a1b048af9258948b207408f84db14891ebe17587ae948b082c52b87b3887a1eca512c7bf06a1288621e89ba943f54043604a1982ae047a3d7c24b0f5d27eea8a82f893c31f5cb0d49058f4a2414298438582222602155d5010c12047a153c16f026e0e140cc82ab054e4ffa45fc429117d1316189842d0989155642385548cdb0f6433649db80ee053a4d4c10325a9248e4ab89230fc50a7e847829e84df062c1378e4e92af18744ab4365829a04ec1b2497d880e502a4b9c8cb0315171642c85b50b8925869fe931692370ec48fd8590921b108430693f914890a16142905c9147186ca0c44c18562228c26048f39e4e04043d681cb0d861c1438893dd078e0c344b0838711d318dc39348cb887e08041df82f92c5d22ee0988972911f29a49d047b98d9a1c543c247259fe2513a32fc5a50fa203c22e8c241071f2614993407380e64c7a0a0c31302810d6626c80d30c36501217bc251061610443fc88f90a0e1c6432f857b247617441ac9615071e0bda38fc5f90df202ac7768ff127d108560808f270d0210542ff87f908760bf412888dd144e085404a81b314ca251a14fc397053d17ae9ab894480e701cc2f546e5a516278a315c251087e23ca2f5c6ab26760b7a2dec3ad121a3d6a232c6750c550d3609d813917a909e609f8b3d0236) (q (ReplayFast.packedGroup 6 0x824479964708ae01a4191803f256e169c0a740c184ea1054a7c83c7024e4fbc08f870b1e1e1a040be807f00ae03f43c593fd0181049e02b862d143a049c105827500fe18b450e81270336105408f860910121e6420185590b7619fa093c275082a53e4093881900ae2ccc2a68b82824f09d403f841529f2047c40586ed038a182440487990c5a0f1c42182e7014a50c43d784bd10d2049c42589dc838b07143d780fc84eb015c08f82d9035e20b430c827524b226044d3811129de250a13ac05705b20f1c0d7882d082653e4239843305d61f4c43a889f019e092c15d81f112c2100443888930c320d3c03d80810c961b6c12181cf04ea1d542d6886e85b3015c17684030c8208c42d085d50c2e19fa105c81916410306067843508020bac12580c106220c4c42282bb08720be492241c580ae20645c5419b80ae2064643412780ae206466685a719dd03f602b881919d103de1758f5880af015c50c84d314be015e02b87b30336015c0e2811b023e17a407b86150f4a1bbc49989370416477c42e822506061b5c541840101fa4ab429a81270e0e1e0c367854106260eb44d789c50d6205a43ea81310276073c03d84430462090416c95ee81fb046c07e888101020ea41d681630a8204c41008e3f013f019c5214057833603dc31694f9082606e422d80570b4e08c430b90af013e18bc49a8937109a21749f18a051195027e32085c480af03dca7c84130c5a06e422d83f70336027c02b81cf107a232c30b8313075a1ac202bc19b01ee53e420983db060a18b40dc83c708b6027c08d832b0dae16c402b84e5025610ec3a8827f047e56c4043933b004e010c41e88cb075a438c87390e10d26128c8d6409f884e027c2e2426581a20994a9545c5902a2e322dac3bd28a229ec5074427902a38020cdc453084e03dc3d985ad01fa0204309848903361f5422d8541075a04ec2da85c502cd150640e8a5a833704e42a080d1091216dc0cd4427884e1f3407b45b5927628aa213c685084e178c490870c884f109c1058a0d150650c4426893513dd109e21384538b4208c2213c6410b5a20545c280f7060a2dcc22985b70b6a109c33bc3ad029a04ec45c885f23d116d631688e5141e034489b88ca88a7184c51a862f11ca24cc459814d084f116c46543a78ece373a07bc3a70cee178c07b8a4b2a62281c2bd8799103a2c9c25e8cbc81ef19dc491845305de109c1d380f688a719dc49186770bc60e9c08f845322ce1ecc06988610e7e241407e44538cee0e9c08f871b0bc618b446c841d016e260422981bd02221ecc07e80d30102122439f89050a6216d4484890f10ba22dc41a884f02d205347b689c30752296c3e382e712aa0e6246cc6770bc60e9c386c641041519de40e83a70cee292c50c8677074e185c525870d08022c9c08f946d0cfe32f233bc3a70cee25a450c8a8281ef164446b88d91096246407b81c50bd227be3d287b281ef16b407e808101ee034c3d949698cee28641d3854d0f6519de26983a7823e521451c84130cee0e9c0c389cb035e108c4f78a3d0b4e25a40408815196a0eb4aad8137202128f64f782311cb221cc45b8815029a32d233bca3906160b042dfc3e30e590e9e51c8413290a061c0d785bf074e0eb451e82310b4e20545d5867718de04dc84a4a3d878e15fc09d815101c6424c06980cf174116fe51c8413290a061c4e58423035e100440a8a3d14d63044189873f0b7d28f612582eb0802030401083131af128e6a42883d14725214526883d0bc628f2526d4850c8228e43168a1d290a190451ec815164615345c24a3ba2f24dda51cc815166928ae309862e942f169c11849c9861a54724d9d0c1212e160c85d42d585aa2ed24b0c7d3019e10cc4b04185a3aa06124d3c3070755190630986ee858f0b1c32045bf81a6092c17585be92fb0bfc90a45cda63e471c32885cc92df11dc4224943903228e2451c8151a1226bc5e743a7902a3152161c899131a185c2008cc3086a106c125881111861f1c18883130fb20dfc0a58441018a0b0c1d34197881604e40b68547022e56cc9be886323be247445181971efd242e1ec931c91e70e841d183d90412127a472c8151619232e40a8b5690a720545e7483b8b82294240fc81d142d170608a811b16b916f609d85bc8a531704294480d903236d20f6c1ed14a51f6640c8d5680c329340308bba853f1cbc14f47c38b4e20323bdc6230ef51ef62fa95a88d9f1924465462ba69e23ca0f4c5f303d10bdea4282f682f305e431546b382ee269a194c1811941043608683288d6317a441d46a385ae28aa2a8c1770aa107660ec812a8d1b107451d446582f226ca0edc67503b502563fd8094806f00dc23246778ece3202030ca4d00c119064a18b4c8c1f20645e645dda06e53d44be43c98c121f9438e83c91009148e82583412101143622d918e89d308240e444dba1fa09ac86d437589c6183a0cbc1970a46161a169d18d0b064662163c0a70d190796a6284fe838b20743584121a8fe05a2018c4072be64c82008c011065600c431683c1037902d68e8874480230cac0188011024202d408f412180220cac018811f0d9e07b207ec81d14b9004608f80110f820cac01880fd03862a0c3d9861503ca082c13e8121060607120f2c90b14c5071607e80110f7e0cac0188443058e0f1453a81c50cae) (ReplayFast.packedGroup 6 0xc4c08a95f692c718241d685c292c3504c2f749558cfa1a0c3c2470b87b2566236dd31f12f62822367c8170c5913362668043274d0e5e36d8397179a25841f9c6db072e2f340d88b4507e634b44b48d3d03ce16bc69143f3872e2f3436d81b1168a25a469e95b510d222544aa8d4b11ce311c05285ff12c6350c43389150f7a1e6440286ed05d2328c385880907b221344698863123a1c7421589571d4e341c1d486cf07e525a62d586da92c7169436d49618366345a4aac397179a1b6c0d988171a2d0cc630f813913bd003e00783308ca7003c3294943801e26224a0c00f245924ee0078af29273003c6194937801e2ee249ac00f19e924ce0078dfa9247003c5cb4921801e3792411c00f104524660078cb0920b003c5a948e5801e341246cc00f1ad923360078d629197003c6aa48b9801e3622451c00f1ba1220e0078dec90df003c60a4853801e35ea41ec00f1b6520b60078ce6903f003c70b481d801e322a40cc00f1bad20560078b8e901b003c6dc480b801e38723fec00f17f11f9e0078b0a8fb3003c60147d5801e2f723e9c00f17951f360078bec8f67003c54047af801e37023d2c00f1b411d560078d948e5f003c622470d801e34aa37dc00f1a751bce0078d408ddf003c68a46db801e351a360c00f1a911ac60078c528d4b003c649469b801e2e9a344c00f18f91a160078c748cff003c630464b801e3242320c00f190918be0078b1e8c5b003c5b04619801e2dba30bc00f16f118560078b428c27003c5c44611801e382a307c00f170118260078d748bdf003c6d545e9801e335a2f1c00f166117860078ce08bab003c66045cd801e37e22e2c00f1819170e0078d328b53003c6114585801e377a2b7c00f1b95159e0078aa28abb003c6e34559801e34822a6c00f1995126e0078c6a872f34d40078d47086e035c5a2945b10e221341cb81170b5634f21cbc6a7284a352c69688e7188e071620389aa81af003c6a385a5086e18946a181391cb221cc41a80d71a2e205c6a5842128de34f42a38587001e351c2d78d23091234d206bc00f036a351a015c2fb005658ac04c83970a9a0f6429680d700de0efc2b781c487df206c6c84397ac5600ac17d809903be484414d4325a1da0a3e87d84a321e50716100930d087e0714946409985f600ac1f782512c5614b4100843f1cf61d04033839d08e60c944d089fd08220a3c04c8473034606fc0d5866d0c6613d2147c43f05f600ac1f782512c56019c1ce89a1082239ec239832513fa06da0c0c5a9072d019e38a9644805700ac3f383bf05f614b4972806f00ce1fa436f40479bc2205c6cb402b840200ac14782fb0a5a2bac1df823c805714b404882fb04a2126c0158299008e02ea015c6ed0e2a00ac0c0449b85f658ac296820104a202444a0961525d6529c01181df093619e4120454d84a2590c90345298c3620444c98995106a20dc29485848a8319e424d451f88fe1cbc0218fd289a72fc44098bee88ef27346de44738ff61ff40c544578bfe147a213c3d70d3509b64fb82b084d70b9c4c7826b04da416a20dc00f1bf6382c32c8cf487e3003c854413d801e04f21e6c00f0df50e4e0078af0870b1834028c00f00a10dee6e18c650df236921a7d31f0d4a1732176c5f710e221d48f2883712be3b1493440518aba0142029c00f00a50b6600780531a290b0e18489628503003c0284275879a0ce210ec7350e7e3832107c24b07e1082e10e927683db10044f541c58fba54920a7c41b029d066ea3583a28303094421f89a1073a0bfc128843f134225f4107893908aa0a620a7ccc30e6632ea08fc07f16e5022611281be80af10744d6920680232ef406980cf1821003e40e800f0022015c0f6811e8023004440e811f001e015c30b814f038a0224344818102ae51b40cd8a551a2107160e28057001e20745e041c5832a015c441418180ae003c0c0419b80ae003c40e8b388303207461d414f80ae003c008881e80af004402b814f0302066c007841529f202220cdc00f0c1d06060a7841529f2003c0c088190fa6477c499814f0c32015c00783930c21053e02b800f14c9015e52f8011001e053c02b843d03361cb4522419b801e053c02b819b035e29242f79431109a24d43d2419b801e287a0a7c00f023e065430c814f148a15ac2f189f3114604e4527887323be020442e893314c6058c1c28a48829f0654007862d029e06041828a0f114621c442694310f9a29220a7c25d05d6092c3e98433019e258443a8731113e0aec0f880fd861a0f1c36b886b1391015e0078852805315dc2d8400f801e015c0148a7712461b02014c819005103061df814b14cd00a640e800f00ae1b0407e842128de03042f480290f4a36b2014c0fd00ae003c360842128de03040a78f0f0336046c2f48799080224cc49a88a91226159c2e182c3005229643ec419b8f32003c02b86f31199053e0078882824f0efc1bd40fd8c5a003c0df40c1801e015c40e880c801f015c13a81270182047c47381af14d209d403f80c1023e239c0cd85e90656049c486841508ee53e400785e1184d030613a81271e1e1e640be807f082a015c195825d121a047c0d794f9001e030440c8401108a305c5dd8313075a10b42f4811b0501030640c8275024e0cac12e890d023e003c0be805712de0302007c00f0d920f1c0d784390fb6))) (q (ReplayFast.packedGroup 6 0x236448c88e50f1621c4426889313ae2414a9893ef0d621bb40f6485785621822413c0cf01a217823e1c3c7139a06e23b0c8b9026e014c36083ad2ab621cc42e81411016169c8f485848bb321c443988b70706400442840cb885e05bc4618249104d031e06380cb0bb10fa61f495648d330a8c027843f07761a641ec84588d331d841dd8eae8b97014c4eb86ee8b3f0bfc91b419182360c4c1d68347114e48bc4be418d837e181c41e87af00a61bbc3d1811b0bce06344658313080a0eb41a3860b0f4a0ccc37e867f083a229c91786ed0d3206444b58856831b014c37781bf0c0e20f408d87af0f461a644ef880d0fba182c2e485cb24ca06340a5859f0b4e1f0c29d87f32201277e02986ef0c0e20f430587a503d224448ef922f065e1f3422d885792fa17521c9c6210bdd0ade35289350f5e0e4c30880d30e7e0ada147c28f10ad276692d925c8c5f04e409d8bd6869b18bc1a68d6a84d709acb00464b9026192a00fc01f037d17ae221841d13da17ac22a46598b86196419449cd8826528a4e2c0a9014a185a4d7c25d0f6e02945b3483b9076170459c4417872e045420b49a98f6e412a4c9d1b72382128c8d44989964e32f40f38cb892db461c8c684a5202d0a3e424828f125f43b40ad911c851f128c147815b224124b61d783b111c922f621584350ba9140620e8500876f0edc3aa40f78f6e143437e80f680c320cc053806091031e9417785e88f97045c37d47b7814e02a4286479189360bac2a646c787e219fa1dbc8170b0907e61db81f8897f12fc93644c98aee26a20c0c181099119de2c790048c5f0d3409b8c008b9b205c61240d581aa363a198c5cd0cee4f746fe859d1b4618bc6fa86c7180a10dc0da8b7b066216ac6f746c78b9a16740d98da28cef173433b859d1b4606cc60281390b4a37d233bc3970b3a368c2e681b3036a30145bd84370c4a51142018a6110e237f442695b300fe37ba2cec62f1bea11a45bd85cd102e16746fe8c0527ba509c1cb89251bdd18be2d285cc88d317342d2842b08d237d42e693dd072e18bc63b80a505e612d2317c5cd27ba0e5c3c8937f1bde1e6425e459d8362173225ac3fd117911a640b8dfc882f0e5c08d8b8a876b33341778d9683ef12d4ad58024832f0edc18e844102ee105c1a8951503d61ec417c83b50d8d005e9ee801681af323432585af0b5631b4643859d1752065c28681f718c611a408d80d70c964f7440b8c9488d3187c09c8547032e14340fb8c6325e621cc41a858710ba21c4489864b08d2058c1d884a501ae15949ee85f3192907de0da864a832f187c325817d0bea07dc1cb93dd192a065c63f459d8c9616740d8850c8b3b192c2ce839727ba32540d994608b3b192c2d58c87022e16bc63696050366219c631885d076222020fbc50d080616942d58c8d190e04e425e85f529e21e8ca45859d076232542118c63009e07da286c7cb0f6e2bfc31781b3162a10ac1d8896d163a16bc2d58b17163619dc08d8b131102217440d88d5164214342c847cb8c5e24b458a8b1127ba1f2a496c7b715fe06cc31747b792da2c7409c8625086e24b458a87b716420674439885d125e204c591492f8c5e01fc9ee8b1b1622046c0b180810b5e2c5a496c81b16421edc0d349258762046c23447cb902e2c8a3dbc7b70b5618ba3dbc62f0f6e2c6c4b68b1d0f9624b458747cb8f1621cc41a88711226255c5898439124a2c440f487cb164524b658d896d163a24bc58c85f1086e0c140e18b1102360d94589957d125a2c8a497c43712da2c7458d9485164617cc0e1892f162125b62d2862e8f6f06cc57f45a3822a54144b4417b81f2474c0bf404f861a0a0431b804e80c3474c4ee404f82f60c0429985a30366013c0da8b01014a04049ee87b7175a2ed4095811b2095013e18085a303663c9c0808533060e0c3431b804f0a26039403085a50b5e1fbc5d78a47010249b481745a38a6626bc18081b3177914ce4d7830706020b9c29981b5086e2624a9a8ce48a670b9c180899302f614cc4b6817b06023344054843705ce06d45968eed10c621a48ef884b1cb2277466f85a3198d25b621b82bf2a6a02940da8b2a8a670c040ca80e3061a03940bd899305ce25b40da8b2d0e6603443b390bf10ea14cc42589c3165125b605284372a6a04049ee87b7193e3374b028869109627742d78cc682f726bc4c98307061a0c041738c37082a3c9c61780e50e6618840d98b9b02f6038c21b82bf217e30b4299896d185642e424f86c9218612a473049af9026264a4d3c6452ac1264e180830d060e30d4671899319ee06d40d98b331776101c052876710e2213474c817f19d204543e08396932730d40d98ce317761d9c438884d25be06d45994989966a029461b4849a24646440ad90fa816b492c05a472396321bdc5be4529964221245bd43ed827204ec5ef43638a6e1e12000c3ed00020d8a199c3ad06261e8c199447b8ad651742b580530dde239c3d7871b08f620f44c4811b0c5a10744c082250baa06f42f780d3086a1cfc4c787230a51263e220837f127e276223dc56b0e3617bc23d898f0baa034c47387af247a18b420e8981037a044421a873f0b4214a622087550102018c24485310a52242448787c710ba213c0b489c307520b9c1cc498f8ad602224c4c56b247925f615885ee92df1044185952892d3) (q (ReplayFast.packedGroup 6 0x4d3c4738d651ab608543d48ca8856f09646a681b51199099e12c8d4d119a099c0da8b4a84cf09646a688cd056e32a41338c4d25be218c8ef81b30f162f4a133c2b71952233412c8d4d04ce2f4c3c58389102621c46ad8d65109a17f429b871b061638ec3c08363013a1a84718870127660ae43a742b784b2353415b95fb18990ade15b8d650bf609646a688cd25be029437b82f510c600c48ef83cf1aba516c0d98bd2856f09646a688cd038633ecb06886323be06cc5e987671ab9099e0d988cc84b3096413388cd27ba33ec0d88b4b056e31349a7881b1ac90ade17980a5085612d2154c7b5255d0a66a978d5c84cf23341338cfb27ba0962133cbd3119a16ac2d28d5f124a358212cc8171acd08f627186e704b107ee0be86390d4e34920f6d331254506463a88280831f504c3074185830e01420a4d605241e273a0a2c5f91226045c2a384e711890366413893701a6171205dc69b05d624da02bc2b112310156069818480a3015c02a80bb01b218340288281028a0b6433f88cb075a0c4c20081cd02ae3c3ca1387a50f3220f41b2811b032252d407885d509221d520a2c28102920a04215859111a60ec40ab93ef1e1e509c3768799028a1ac446c879b10a50516787879927de1bb4a1381cd0856164446b884b11a622a444988d11166014c0c78111023613fc320809d13ba0534174814501e21244416414980a61cbc47283af0552234446b891d1096055ca13870d0df602a44ee89570ca6169c07840d980aa06fa05dc05700aa07b414081bf05ce0e1409e814902ae014c0fd80bb05e60734a1386d70e8619043c183650a76124407840bb80a6055c78793ef0f9a04f4221870502921084306817505ce1fe448681fb047a03c431480bb08ca03642a887eb09c600fc1fa878d059e55440e5423d86ca509c41e41fb8dde0bcc39741e5843e17b20a2c8a30eaa194c466842b079a0c4c0a241718bde034c2ea414991960bcc35841458236246a066c7b7138a1a12064c42128de055c27581e4817729d40e681be811308f411f803f0cb9015e02a81ed050222e449d87af0b5210941d780530d820fe418980bb1016184413382a30886022406280cd019257bc0988149028a06fc02b86a505e60aa42eb88d111a61f3c18188b3070607c40fd82db111a092412b8851098e05c401384ec80af0bfc128859f135a107402b82db13ea1dac10c895c81131ebc1d780890d4a0bcc15488d71096270c2d385848113110c314817705fe094473d808905321cc42cf80d90dae156c3c182c30e1217ac29d87fb0a9e16b41ba429985fe18a43d780530d820fe436b85a7011214ec14c87b90dc213ca14cc585088639ec36b82ff0c221884499853b24d211d450887b90f06243c491845508e627f442789ed0f1e4f844df8467127a027495b895c84cf184431087af00a61b041fc88b9075e109449a82b705de034c39f844d11a2235c917884b24d2270c13340bb86260ebc14087d1029a4bbc4f888b50e620b9c17782f3109a24d435284430ab639ec12889410bd624cca93892280ab07b402a88b9017616a2133c58510c224ca05dc28100a61b0418981af1246100c08a816d086202ec49a826707aa47640bf9425013a0294499865b0d49099e14080530d8202ec49a804f035e248c124861104ce029417b84110d49099e12486c1075a100c08a817f0b46218c43481cf116623fc0a6880b05321a9412f8267078e09fc8b490d51d26169c9d54299882225bc14c89330dda023205dc431075a0c4c0d789230806045414080950d4a0c2c20880bb04920bdc0bf85a310c6073c917896f12660ac430842f78d4a0274053829d128224ca05dc403062610c404a86a502da0f5426291d9039e05fca12809d2a6e24ca04ac16d014a092c23c405580a60a040f6809511f215ec28387990bce114402a87e709061f4a02ac8f900aa098c189860f0a9223e4131800f05ee178ca428617082a0c2c42183a90a0e17242bd87990e3202ec48482b0817710f4185885d11560d240e782990536094c05d8991035a04c40b240558a0e179c2bd879905ee1524a4284830e1a1bec19480a701ba170c02a88628907487c1ae44518502025447c948505ee236447289051232275c431922f10ad02560f68483089e02543ea81af1209113e34d81af0a1902560f6848304c60a04a42810d0129098e3e981af0c2904364e280a9035e1f6204ac3ad0626120c14081ed290a10543fc844f02ee06bc21e8617017e1144124824b07ea013c2f1810d0c1e136413185b9281a202404a87050e221fac4a3801b03563f122dcc4010bce1814278812b001e23f43a4904284c71bb41338263296241643f5800d05c511460d78401075a0c4c2dc86ed296250343cc86050256003c734834708a2229a2dcc1af080210542dc89e729f2178a2dcd485035e185c20083131122225c467860f27d216e4228c4311185113e20083ad0502521420a87f90fce05d49f78f0f0dda1c1432c923f0fd653fc49b92d104960bac4f383f51122113c2288f352c7119663f38f0f0f324fbc3768401075a0c4c20a84ff02220d1c456889513ce53e449b448382fa06e4337828083db0a042418761290a20ac02981ed032a28bca42896b0e1a1964397496b832a28bc312896b00fe18fc416496b8c4a4ac4438807f02de29c431f864083db) (ReplayFast.packedGroup 6 0x10ac4329203076a4dfc27086b28337346cb028dc482ab4f7403083971036342a064c1b50c71030e08b95932b65030623e908f055101863ff875100c2014406185ab0181030e3ff875100c216bc02840c18ffe1d44030805127ba03240aa8789033609e431c8081269e1edc05f80c10c6e3f4a060c7ff0ea2018402880c1018608d4474419b8ffe1d44030805127ba032409580c302aa4abc388878901821b5c2d787ed08fa066c31b8783046a06ee7f590ed095243ea0d4d047209a12a47e5419b8ffe1d44028934f017e0bd4828880f20a905563f980c0827f1edc5ba80a518e1004e92f8013002a274a064c0c10ffe1d440308051269e4f740ab93ef1e1e24340e681b1284e06d438287ad0fe2032453a8205027e0c0c295413f8a721de42e840c9884205d43fc80c8818303043ff875100c20bda060c0c30dae1df43ff875100c2014439383030c56066c2d580c1036e1c143ff875100c201449a793dd0ff205d42108f0f0f5a032622280c909fe1ce412d820a819348fc14240c1833604fc3ff875100c201442d585af01861b5c3be86ed0b4a18ac078872706064d3c9ee81b102560324060883f21ca055409d911482ab0d2408a8854819305540648259075a0ebc685415582aa0ec42e0415586920ebc50540c981e2020405f812b05ce0c944bd81550f321f9406481bb107e25940d441bb837608ac0e58349058e0cb482041cb82760dcc86541bb9fde3f2c7f18379058d05560aa87f6818304ac06086390102405a0cdc0c30e2e08f43be413f8ffe1d4403080510b5616bc061847d211e19ec95740898cda066a030c089051e1c4438282f90e32107c0618061121a0734361812f877e082435a82430b5e25c2030c08900c218ac0db40618dae0efc030407d859206b2030c089051e1c5c38c81b1083e16ac22081b30e221c1417c86ed0fee16bc2d287990f5a03c40e5845b0412591c1d1886b062204c417380c900c2143408f91e910b6217447d891311aa01f45ad884116b901f62158ea680c307941fe94f100c20454097860300f901860308d26819303240f283fd0762018461f813f0856025464e406187fa018464d81bb187907960f28d0d1a22079c68541e5897a100c6c880611b390326286811f019226245ad8b5d1672092c21a87b70be2100451840c98a1a0ec421583fb164a2cfc59e824b0be21edc51840c1817e41147f290e721c212a417a4089900e06f40df841f051e1c6406481cd0d86509c48687110e0a0be406183bf01820824044824303ca16c2147c0c3051e4fbc2ff89c9037d0a3e9f7940d037e030c36b86370ef908f636186cd01861e249dd87ad07b61baa061c7ff0ea2030c028823d0d861dc40e682ce847b030c11e87ff0ea2030c028876d2afa1c6420f81bf0c1a108448680c9039a51ac3568088847b4fbc174899f0f09003e00787cb0c29039e1df81508187030c3b487ef255d030e06185ab0b5e1e24957908f0eda1c1438893dd1e1e04ac08082e90b4a4d3c09380e700e608f40ff883f056a03c405f813b051e1fb44c98583058e41e211ec5af01864abc3b682e90b4a039c388839d0e861c1409385ff10120f741ed83d70b561e249ee8f0f025604049a787f90c7209641c2823d05b60e1c5758304847b0b3410190c702a23da40a98627047a13d49f040e781864abc3888705024e16ac2d78789211e1db49ee8f0f0256040417485a5269e0bfc1ba81ff0c720e140738387848236fc4b290c6870b096409d80f086eb25ec8a68241001236fa1a4cc97166e30e467e81bb19f10bfe06192af0e221c1409382fe860b03c417a883f027640fa17fc5af0cd616942ff80c310120f5c0808f0f107e49d40db42b5a24644742519120818716ac2d782e90b4a4d3c9ee85ff0f6a1eb43f287f3228e0bfc061876d025648a41ec83d7060a0ad410f92c3073e20fc14742b583fe3c3415a43058bfe1db49a783051e1a4ce415ac74d08fa012428d86e705690c162ff876d2452030c9a7830523a214641c3835f22f24ddc12143058c7204ac9a782f5017e412a17fc2e90f5a1ed43f9934f27ba1b843c2838710d50ba63ff875105d20bde31b805085d318dc17442f5935e319a174c76b27de1dcc167d57d037d0ae69f794b1255e06fa13ad3dd088e16741f98275284e374c49282b684eb4f7440d83f307f210a413a811e856f16940784275aa5e3732133c82107e506866cb8c571b1e1c7c6c6411f84ce2c1431281a116e618649ee8b3b04ea2d6408f841516d618fc12c862b28a20c1c2998b710d7e143213ad3ad04cf18640d98b5904ce206c5b842678c32099c2d28b6c84cf06845b9861927ba2cec0d98b59269e1434179842b0b22235442e88d11166226446983b10c4e053412c84410b5618e4095816502620efc22d81ad1d962ca406282748343068459d826716da205c5ac861903662c141978871122607a42d58b6a8343205c5ac82b709ba0964207826716da18644098b7103660f0c91d8b05165206845b442b7902e2d6430c82e710262dc40d9830506162c14594850d00422da214cc48d26a5099e2d2861884b309646a688cd04ce359c15b8b4b03662f4c72282b9189a101c1678d65290a0a646ad42cf856e2d2c15c8c4d014a09646a688cd036639145e982f52a6a357215cc2591a9a23341338d6703662f4c31282b71696))))) (q (q (q (ReplayFast.packedGroup 6 0xf2c74c8c6f02ae096404a955b10e620d44ab80ce82af15b466784dd05ce0c2c6f094531b9d04be04a8099008e047c0978bfd1d8e16ac5fa412f8132011c08f812f17861f045fa81171d322e74473942517e504be04c8047023e100c7ad81150bf205fc5f988e7014a2e7204cc0950132055c0d98bc3012a4f740974157812a04bc2ff9501012a026443191df065e169468f412f812a026443191df025e0cbc0ab809510c6477c097832f10ce245448e840f03662ff40c185ab17ea06645ce83c1175e06445fd818712ae09620ccc3c3060e0774a684191808e047c2058869112a1bdc05293f48307011c08f87990f7e060a0abc1b3178504be09782308133218c8ef812f02ae02641978230813302540d9815701322ff44098bfa82af04bc433891510c6477c04a8047023e04040d9807f0f32055c5fb81838f7a2fd20abc09500fe06cc20a804700425114098928301aa10e41de849f0fb623ca04cc099018f16ac04a4099825e031c3ff8231018e219c48a886323be02540f4832f013104be2d28094818f025403080c7019f16946ed40c780c2218c8ef8095065e06cc5fe409983662fd2046c0a701190256023811f05021d4402985590132218c433809511560964028835d0f46228c2ac88b304b205342d088188133011c08f80530ab2100c140960d01310256140856b10d222544318899019e011c08f80530ab2045420182810ace126c052830d030e0eec1ec92ab0dae116c521854d0f2207c421a824b012a504415e82bb04e60c5418b873d018d033e02381b8813f5854b1a409990661614a42855c808f011c04f81af019e194c209812f2776161420287fd061a1f0c04c854c825f0a04067c1b5013f00843aa81b101ea002c010875517c610dc04f87c70eea033a04fc157004203d40058be31b1e064444782590eaa04e40688047013e14dc84b86df01c5027e0ab802101ea002c5f18191111e09643aa80471b2e027c4098d9911ce4f7436486df121a03940974157804203d40058be3086e363c0c18621032221d441b80d10eaa14bc2db81571b2e204c6cc8f0f284e05543cc89591b21055e010875501ea07f46c78621030621d441b8be301a2064429784d70016223c12c88711226011c30581750a6e055c6cc85ab1b2207a468583b91d5a18c431d8354832300845f1875501ea002c09c8d8f01a2011c399880f1b2e14dc86081fd2251060e010876717c503d601085a50ea9027e023802110263664210849e808f027c02380211b1e06c45f1876710f2011c01081b117c605bc6c786210b4a0684067c5ab1b21027e0da804780421d54023854d0876104c4e58280808f00843aa8281061a00843aa8413008e0a042ae809f0936033ca288050819f19542b7409f80421d540d787fd0ca6104c47c8585080a02660678653086600843aa945104b20c4c09b83ad03320a9c43988b7070607c41e386d7013e4292023c191036a00840d88be31b1a0afc6c74021902e03d404c8bfd008e31bc1798183199e00846e74183830621dc4cb8875109603d404c8bfd0c4a206c6f086d70396011c63782f30856111c1818dcf01a250cc6e4853706c61c9c37087130e621d0c4b988110cbe09620c1c0f501320e9c5fe409981ea011c637842b03063a9c04c83af04b1026607a881b1bc2011c63781cd023e0264431889905e6116c667824b2826373a0c1c1cb01ea011c63788d3109a060c04cc1cb1d320792023c0f51036111c04c8817008e349418481dd078a1b5ca04824700d6557404340a38e360d8a04cc3f901ea10ac0f3881717fa0ec404c8ccf05de028a04cc1e701ea205c5fe8625088e206c023820b023e08946e48dcf2a46034443a883724d2203c1a5809904b1082e22388f103cf03d440d81cb088e205c02381cd023e08f4105825903ce0ada11ec1cb042b14dc38d8a10841703d42158dc9014e12d41778099199d079e1b281e58b56375207ac1cb01ea079c0f2881b0396111c0ab88e718da2fec0aa85251b99079e0e581b1039603d40f2c8e703ca16ac0e541e5823e206c21581cb03ca14dc0f341e5823e072c40d842b03ca1c5c0f3cdd3240617d49ee88651a45079608f844703ca03c4030861d02da072c2ff881b18da374c74c85f50a8e218c46384d7100a146c28a87b5243107962d281ca839b06c40e5c447076e018414041838362047a07ac061088e16ac0aa81cb103603d40c185a517f624946ec41cb8362206c030827517f506866c68d9329d2363a0c1c06107de374a06ac0f5023e4f7431c80d51b2234745fa8dc50202100c2fc87990306120c21b886304b2522c8ef957d03ca0bf40d040d5823e01840e581cd03ce365c6c68be301aa32da0f3d60510ce245443191df0bea04043cc8cf303cb07942d28bf683cb1e2c2d28cc8839b4f7403083971a362f0c64d86250f51072e9ee81cb29fe342a0e5c11f0bea5814433891503424dfc10a879919e616946c941a1823e53fc03081a081eb047c9ee81b30c7204ac0e58d0b1b2236342f889d710ce245407a8cb7039a02fc31b89a8839b06cc9ee8d0b26fe115c35987990622120c67995c904b2364c1d4814b0fbd03d603081b327ba342c4eb8867122a21a442580a70be2365c2ee80f518ae03149bf8799090633cc12c837f1b25072e030881b1ba6018408f84690be24f741f983b10366) (q (ReplayFast.packedGroup 6 0xa9c899828f226a1e8478282f509ee140c2c78159219a18dc01442f585fe44e41828ffb054e44cc34b82f4860b0c148988311044644b2188c3110afe0bfc89c8695060a44c43f687f3227a44ec3c3831505fe44e42cc913504ea125c899431185fe44e425f913504ea44cc021831105fe44e425f913504ea44cc99c913b0d2a0c148988321227e222c493935f062d0c86182913107020c5e3f6913c862b4424185c0bd07024e42182c2ff22720c148998275061644d2182c49722120ea417f830500d608fa188d2b722110c2e0368305060f142c884430582b64eac86642ff80b618dc36b828085fb062491142f780124e9a17ac15921990ba63ac91c285c7204c5f041cd88ee206c0e642d5803245e4414426381aa098a10ac32105c60d9a0e1c3c306161b2c1f081eb0386104402981b50b5e16ac31986370532085416a82e90f0606643d8852128110bc624e809485d31fbc3f486c306ce536422a82e3820e535a16ac3e1084e1e1433087ef06cd0856051871b23a21b0c4d14183842a305c1718be9078e21bc16a8c19082a3c9c0ff94f90dda2f1c5da84350e6a0bc40da8b0702da100c0c18ba3014a4fd412588912c7200c45ec85b308720b1a0c1c1ff178e21bc1718be902021e6418388e72afa2ffc0c18bd885ab08544098c16842b0b8c5f483c710de018460c81b5160e08545ff9201014e21a442588ff05d214e40408c0901e6513c16a88dd17450ba61718be900c2306443781b5160e08545ff920110d223fc18695db0dda0234604421580c2306443782e317d206d4583840b0bf60c3436b83c70a6e169410a878318262e8c39892df10c621b44c6898b0fc61cdc5ec42e39036305c030881718310abe04082ae859f102c204850c85931cfc2f742c7931a226419b88c2857f1db497f40ab81561bf427840038dba000a15ec275234d0aee25086ba856f128495e42b58942123a045c4a1011500862568020855312bc01042a789520082147c4a700410a16252802084eb128c01042738916008204cc31d013107b634a81ec84b7549c2e541f7888207da12cc4030b45095e2018968847b1da42a040678612019a000c3df0001082e33e84cc83ff4f7402941fd885a0a9a0fdc4410731079e20e86a283cb101450d411d82da04720eec47309e9073640b8e1e839703c403f8230802327e400841bb9b7e09020d4c5f30bf6184a0d3c48d012902060408020834314c4010419b8e52195c37189b4818704e4061419192da00820c2d26d0db5060e2fc848282ff00840dd897913a1055e34192c282ab12240104133887e0b7416f825709720fa2002c0d5080604540be80cd02fe218c91780050d0a06e422d893905621a22002c0d502fa03342d68004825f116c20d411f82fa0eec1858411108503e634c855e81ab014c91e80d50d82105407ac2810ea2061206ac9bd00a60354397863d0fa6270491e40d580a6035419492df05d6092c43188992826170a06ac0d5247a05f450e40d580a61cbc14092df10c624743ff863d0fa6116c06a88e50042169c2d686f312ae1bea06ac17d037205f40df843d014a014c36092df10d2212c433885d010205f406a8231137e0314af781310b42003c0b140d5814a4b7c434884b0502218c48e808100a60354472805308b60ca417580f881ab014c09d87d1008e12242e140cf85d6575203cc25d000b05f40298115037e0c343a881b9087a100c0bf886d131601841e386d7139600141ec8a3b0096014422d92ab126a4eac2cd404b82fa17ec06a40058dae05f40298115004202040df83c7061a091c1228f0d0096272403c8005017e033a025cf0d0bbe36fc02581a881ab28ec06a886b00d608649d584fa81ab28ec06a84fb209e200402082e320a503569aa93aa800b04540298081000a06fc07a9465026652140dc88e10256033c07580a501aa1a2435281ab2c1a15c443184d7245e165422940f59fd23f9c2518fec81ab3f7c5168fd8819f3f3c7e884a31fa90326221925b13b201cc1b6959e818f045408b8c4081330ee49a9409589aa07fc010409388da0082023c58d0b76162a010c047004202542d58754808f025401080c71b2602645f18047023e36442fa87550c66024c06a815511ce100c2de84bd2c0a315c12c879910d2029422083c9100a4d9c44a86ed07b2279ca3d8cb68127011c08f8095004236443aa809917c6045c06386330c6e364c2a3861d0bea05b46cc840b1d8e218c4348867123a231c44a891512ae135c3de81e90aca09643cc8d0b08d6204c1a883b91b2e315c05280c91b1a145c28a95130dda118c05c89e70fee006c0498cb70eee238c4a240c9812a008404c8be3018e364c6c88047023e3b1c431891d12ae096443389150f7a1e640f48d0b06a2315c4098d9710d22254282845b196d031e04a80f48133025402381a6812b02540d980cf00fe025406780c70132011c08f80c9284a07140cd88e718d2581461e40cf818e026404a8047023e033c2d581fa819f0264023811f0806583408a817f019e029463740cf8132011c08f960d1eb6373c2db812f0822033c12c856b28a2378417e87330ef6333a067c047023e026408a8f5b0b6653bc09740c7818e4f7404a40c7818e04bc04c8047023e033c71d809d1d8e480496f8dc518d2204c6e989bb06161c6c21340cf9baa0264023811f2b66) (ReplayFast.packedGroup 6 0x1fdc2d687c4815711041848535144e1b643bf87090e2a1c641df812709a216b422f83530e75008e184962b04a200ac296876b02f2036c011408d8a7206f202bc5390a6a0b9c514805701561b643bf808d0e121c542b583bf09a2117c1378283052256bc4d0408d85ce015c36c877f0dda02ac29c853501ee1a24342808d032a04341d580ef089e033449c85f904d90236173877f011a04f4029843f0402508c8f18985037503de36c80ab00ae14d429c80f7011a06f207bc2e70efe1bb407b810d88b604f207bc2eb05ce13740778311030e17842f48115060a0712077c3bb040204ca065c29d04aa0efc17c81fa815714e43a88051102e14e407b875100a2015c29a811d01de02ac30488d909b2043448c80cb24a21ac2086c5390156182407b811d035e1f5431180d100a6239429a88d901de1d4402882e7257e1b6417640ab81ee04740d7853900a61d4402880570a6a02ac2e1870d0fa60344311952b10e221d447d8837289e49a439780cb0e7e0ca2055c0ef01ee04740d7817d0a721d4402880570a6a0b9c2028313075a02ac0f081e5087604dc3ec844f09b204347b0413782de04dca95842f0bb1079605d952b03fa21c42f489b71271078608e83ad0a7203dc0d780570196036407183c70b4e250c0a890928197104c21d82a10d1a528a055c5350a720eb4189875100a2101407780f7023a06bc029805705ce24842e280ab0bc217dc21d80cb12fe257c79b86ed0ad21a22077c0f7023a104c0d7853900a61d4402881e101de171405586ff0bc1078629c875100a223943d181418b5a214a077c799023a050429c80530a6a1c343a8805101ee06bc3e98623256221c447d944f0e5e21cc42e816f09b217dc462813708261ffc50b85450a6a14e4029870d00ae151c37d899d022215a40b186ed01de13c20a0c0f7023a06bc29c875100a21ffc3d185a7046205042d6818282830eb40a0411d8a72014c3a880510dde04740cfc7a30b5a20f208ec53900a614e446586ef06261d4402884050a6a0eb43d285ef09b217dc36c80f700ae0b9c3bf86ed03ca200c0e7897f130e48bc47f82b1289e13c42ea867f013a107446d40f78a7206fc07b843d023a0b9cacb411d8a6a14e407b819500a6098c3a8805127e203340cf811d03c2240c4368e3b089e1bf407c41e189b2015c17384f10dda52ba08ec6090d12183c218825904be04720cfc0cd11b21a1430b83130862096412f854281f3240c47f886d130e38ec4e785ad0c2503de29c81b8815718242e18963062610140fe408d85ce283a02bc5390a6a1cc402b80ab01b2038c12d876f0ed60b9c3a88061141e01441e381b900a6104c22c808d0fa617143ec87d5017610143109269075a3c5448390b1039e22a4400962c811b108c3988625033e21d441b80f7011a0bac2f492690bc103de02983c706fa0b9c78a81e10b4e16b49a496268157015c12d85390f850236344868509b20cb202bc25b0e6214d429c80f900ae02ac030808d08361a92055c2e72ba102360ca82e709ba098c20281af27e21ffc2da856b01ee023411884d90c36061c08a86a708ea21a406988ff015624e20c3c1af032a178c175844e80af06bc21e819505ce1d4402893f10d96098c07b8057011b17a41758a1d0d09015e02b808c81ef17841758a1d0d11023620289050bc610c41898a1d01ed015e08a86a710c621a491788ff011a2004241805681f314e43a880f900a21d043a1825b035e10f40ca876b0a6a0b9c3658263080a28741e380bf019a061c4b183ad11b2241435887251065061e21e86cb035e41c44009075099e0c1c007904481f3096c0d7853905ce061c1ed80f884b71dac39885350a720c9412d82f30f4a17bc26c845b0f9a0cb631080d123961d9a179c2f32b7600ac1f8425b8a72096c177881700c224d212dc5390a6a0c9409e88810a7217542f780530ede1dac398837d117a0ac43108907106e21344ca825b102218b43e393ef077e1fdc26885ad0da21f12192c5390ea20144192881711950c9629c875100a20c841928313075a1ffc39892ef142d0c963a8831700a10c8629c8052862f205c3774315830e0eac20884150c1e185c491944f0a190c4606a83ab0c290c1e0d7805302550c167f8808c85ff0cec88042f5812a16ac9d342bb8f2e062a15ad1a9236e0a1481941a7848e25ec0d340a38f061e140519147211e025207dc03d00821c2a02cc51105e900be38d886b040a0722014c02900b612dc89a84c322660bfc89c8305005e0c1c188402f860a00a402d84d11ff60bfc89c84c3226612dc89a802f0cd21a4c15b84e500b223b415d40598052016c261913309a23fec17f9139011e19a401782b70be203ec89e84b7226a01643498f031f220ad426c861b0a8e231448f87ed0b12057489842bb92a20aea07dc3050052016c07d83078a6a0a0207dc3050052016c2688ffb00a6130c89984b7226a0bfc89c8307213e03a482c809f219a057c898831101f61fcc89d43118cd21a4c913894b057711c415d409f8312027a183c02900b613447fd82ff2272130c89984b7226a016434983072212160c46f82b4860f00a402d84d105fe091c014805b098644cc25b913505fe44e4a81888512920dbc1c8874b227e44b2182c63700b50bd64bd83a280530bfc89c83051ff60a3c89a8307060a0bfc89c8ffb00b6))) (q (ReplayFast.packedGroup 6 0xefc0b888bd05de113446a885d04a60fc420e830921aa062403380cb0e12049c0b288bb0f89094e17783b107f211344688899049f092ca09861082e3018422d89348243205c030881e81371d4402888170ea20144202805301ee06f441e88cb0f4610c41b28313023603c41a388a70bde226491781210baa05c439f82b114e61e9433f940f01361b3a090c75100a21e8c07b84050236232c1898347115e217c453898d0be60ccc376839308621b5c181855b0f0a1cc400e88110102048207cc97b01f1004e0098651263d093640b86c081db03b401742498bfa4da2120d1a3237609d48d8421d8eae07c20efc1df205d07f68b29187231a08e40fe41f383e6400a0f8c1f122e5085e8169031205e200410e420f80b600b40cb93df032107f6142901683f7006495b41f58d3a0c2a0f3c1e7234507ce8ab828522b1077e0ef91a483e3402c142917683cf46c4142902c809f04ec02741e5a1e60d048da41e1a30e405c153919083bf0a148d9408d8b5e146445889a7108e137c98f808d031507763fa86c4839f0ffc45f83b104cd06ee40983968357206c2e6419f850a44820cbd1b520620a148d3418f854e40c20bdc2a7205905ce4bd8242805b016c016803b203d059e294850d0df21c8a09bcb8d022a04ce69f8117168d04be83e91a301260a1a063c0c70a19048e091847d0d0e0a24847868b04f20204818902d0a3e016c40080a70f6e0d042308b46824718dc007411d87ae4a1a07fc3b9063a08b411092552c8d03f6119836881f312c445282ac81db045406a404782aa011a017c02f037d013e0408166805f06e407c82a3009e10ec029861501de241414083ad0d1e0f1c22c83db0dae00bc07e80ff01da0074040402f8dae0a8c027850d01de241430a83ad062600bc00e87830e624bbc2d38814805f0a8c02786d7047e081421d845907b609fcad880c9011e4ddc135802f023346448c38275231900be36b817700aa1dac28484f9005e1c4c38382e1035604360ee878d0fed03fe78680fd20264064076801d019209d480a40ed944603b207ed5b1008208645218dbf003a1e1207cc28101f229bc4e087e681f30c3453787e70bc6014c28681870496063c07789050c2a0eb40c3850d0bc610b4189889b06720f1c79a40ef85020c34a2883d9087215ac28683bd0c1e06e42da8815013e1b5c2f181870496034c107873f28261f1c450839f120208240d0801d1361036e18689c5017e008a058c0d50c2902ae1868280813f116c507408d8cf2025202bc643288d008e011843d0d96015c04686d70e5a41ac834808f20ca0a9c13a8fcd20ce12ec2d0897b01f9023e1e386d71e1a09fc11f804326d90236011843d0d9616b402bc1af060e003c82140238f86008a02ac01d0a75008e06c8824803b14e402980610a7214d400e802300aa19fc3d285ef0dde1ebc05484d9033e3d8202ac5350a720074978881700c21d4402886a5025e16a2012c60911b2513c3584023861a008c1d58057061a007429a80bf0a72033436c906b00460eec831836f088e1d44045894d129e266493f882307664fc40dc845b004a248430b80550bd1009629c8057003a14d4066830d00460eec36c80bf20d6418c223836f0ea2022c4a7927f076625344cc882327e206e40ca845b011a1bf4012408d8d12113c02a8938804b008c1869451082a14e41b786d900ae007429a80bf019a41ac1dd9063088e1d44045894f24fe25344cc8823076616d4118894b244e0fdc7c380f909de0c54047811502f5008e18686d900ae14e4012808d035e038c06c83c7004613447eb408d804a14e400e853500ae06e40ca80bf061a03343a8805127e2014c13183c720c6258c1d688d912321ac437e826c804b14e40128a6f0a720c3402985350ea2014402b801d004a033405f8263078e418c4b183ad11b21ac437e80f9289d009621d86f4803b0074347801d1382007429c81b906120eac00e853900ae0c8418480d90db2038c20889cb078e108c85289630c42008c7308263075a1f52011d0a500f605740af824521224774844401d8db214e400e809f0046023401289ed037d0096128844308ce39ec9ab82c308aa23aa011c4d1013e2644b1f853900ae0c2400e8751004601443ff86d90a6a02ac01288cb0f4a17bc3d985d5072602c4a54824101ee17dc26c82b1270e07cc0fa86ef039e241c41b83cb07a20f4c126824f115223241a2834301fe05cc08c8830815714e43a880230123205c028402586121b64166807111de1dfc923802507ce1c54328809123fa0a5c10b80da813f14e43a8802300a20c2436c80570a6a02ac26880ef021a027c12081f1102e02c63d285ef0982175204fc023003a02ac268853900ae1b6429a80ef0ea20144029810d061206f44dc81df013e02c43b588170bde05c42ea873f215502c63bf8731084e0a741248253098e03c440b87a50bde0d642ea409f81ee1ffc04f8817119617bc0b885d50dde0c4c2248481016208c2086c53906120944086939905b5043629c93990d1903be3a8805100a603dc1848245048e03bc09185df0efe1d040f340f7925a232c1d686ee81df205c46581710dde0eb485240ab8a7206fa00ec5390039008e29c801d00c202340558535004622741df808d01561dac29a802306121b642068a2706fa065c06d82f90dd20e54268824481b7) (q (ReplayFast.packedGroup 6 0x7404081af000a003c140802f01aa065401885fb1eb621a442580a510da262c433885d11fe045421d800b00a60c3401286d7078e272c04780f300960f6c06282470192443404a876b02c604c40d695ef0ba6172428e85b111c20d7c2be401d812206bc0028281005e03540ca80310bf63d6c011886711560c3400e86ed029200a412b8140805303542fd8f5b10da262c1408091061a0074376895f0292097c19a854b08620502011c02f014a0a0404880d5022a002c029830d0ea201e406d8023255a1b5427285df11c2144c01490d721ba07440e982b7243a022a018c2810ea201441b780050136032a007c00f00a60a040308031126a24dc033804f065100c61408091061a015401882810ea20144048800f0016014c13180ad009e1a6a056c03100a6003c0488263075a0c4c21682810ea20144056830d0496152c01781af01c603641e390a480630a043a88051012202b4007800b061a1ac43ea8609049606bc069802f01b617ec05280cf0062585c04040ad801e002c029809105021d4405d8005035e061c05880ed00a217ec1e3804f0d6202cc033400f80160a04048800f00a60c3436b83c713621e143c186ad10d5026e04880ad0371002e005828101220c3402ac005141d007e3c185270129007600e94aa80170a040488a1d061a10444e583e3058210f4a7c86d7078e1d4402887ff00a6038c06c80550f721b844d887830ca21aa4355801f001605444d9409185021d440de800500a2014c04888cb009e1bba048c1bd05021d440028090809f033442c80bf005e0a040d7809b06de03dc03085ad009e114a066c8b3017e00bc14081af013601840a68452817f0354b06886310ce217414088b301aa0eb408a8061029a02fc11840cb8b52001445c40bf8b4e0372057c13b05c60fb202ac0550a7d02b620987ff036a03d2055c2fb2bf1027e2a389e8813b488c36b830d2756290c13f9247287a0b4203fd2232755003e0ca830d141e0154312830d0ea2014421b809f10e2213400785bf00fd003e3128437013e21c4426801d01021d44028805300aa003c344872f0d62583413283ad02c200bc04e8111082652f204fd45b25621822007c75100a2102400e8081086e014c312816f109a003c209809f10a202ac73080d10c120c4c2e140ab85d61bfc48c83130651027e3a88051081221340078413003a02040ca809f04c253e406c89d4813f007404084370c4a0c340ca8e6101b210ec495407f8e361044160829d29c600ba033c937000a246200fc4f30de1003e01780ed1355001600785a1003e01fc002880b0c3a06bc077816d077a278422080530d82100c03380ed050215ac36b81710d4a10d412581c505d6036c43180af058e1cc44e440678156007a002c01f000a15ac140400580ce007c04f8281001e06bc07785fb077a27842d08195061a014c0e592df04c603b4436898b0166001436b80ed014a02b400e8081030a012c2f081551fa223047f440b3814a0c3421a824b05d609ec01188c121a9027e007801f035e03bc1de89e11272027c325830d00a61cbcb068869109602cc05f80cd004502ce056801d0102555c344409f813e0a041738939001e168440e83bd035e03bc4f080530e5e583443186d7015a48bc057801d13921a2439880d30341027e00781af01de0014140406788b60a0200fc28108b60a04030801f0d8e22f40338053013e3a9c4688899027a018440b824f126902be0e4820910d502b636b8a6d0f0a1c4c290886a80cf019c05682d880cf003c2d0880d0c3a007c33f828100c21ebc1df86d708b604f445e85d500ce1e9405483190a0a1e6444888970fee263441c87c70b5a0abc40840678502116c45e845b0baa003c2d0880d0c3a019c3e38127113e2654164881080cf1b5c1df860713c21fdc3dd85750af2032c1ec8323032602cc22e80af028e019a065c44125560e7c1d082090286062c0e4845d0d7902b600f8281001e00bc33f80a50b5a01e2033d42103ed007e140801f037e1c6c20e80b70612019c065401f803e003c512828100c201541df8309015a027c8b240ad85020bbc40b8170813f0ec4126401f8502007c2ea88bd00c21ebc23d87a50bee003c51286ef0b42072c30e85ef00aa0ac439f8907106e47944ca88110f8e0efc36b8a110fee1bb43cc895e80c704b4056832313f5003e14081950242051401781a900a6003c095809b0d4e21a4433886d112a24544c5830d088e102c1de856b0b6a018c13181e90c82027c4018f370dda220c95685b0813f0294131830d1002027c13b833d21a9027e1868263023e1e8c32082eb013e20b20a2c1af0135048604d81af01de0484030811f0d49048604d8807013606bc077881f0bea029418680530d82003c09583bd02e210d412582eb04f6435206ec08102d100d62fa81170a8e18740b68139086e0cbca4587750ea621c443987c9109a244c42e883501ba15940b18587028a19cc01a8285056e20bc3d3409b80a6026c09080610d81048602983170137014c0de809b08820484030818d037e0efc22d816501e2052c1bf87dd276a24fc4c789911216081c510819282cb048404d81bd00c21ebc22d85d5107a1e8c2f9811b283a244444c922f024e25f43d2412788b6175423d867f027a092c4b04121837e048408d83b1102e0fe40de809b0882014c030845b0dae) (ReplayFast.packedGroup 6 0x30c09084dd02a2049c42480af0eca444a090c39702660482061c32b025604dc5cc8e19184a020420180c2826f032c090d0fb0eca436a01ac02b00aa01cc11880790fde049c01a832b0256032c87281452201032e195811b026d00d636486d308e61fa43f78053005200ac02a8073046201bc03c8147006a103ca6886cb03c608cc1f083e502420d9c0c59223020e12742f294470dc6032a01acd3f168e00d45e7414780560154961916b26d600644ad414580f200ac037832b067a0cfc0958145091a016a0a2c02b028608cc02d4143805601cc0378185028301bc09ed0ed1fd60a1487941279732386401a8c248243536410a411f82aa02040159024822b118c1d140af827202ba05ac04f0d5602d2087c079091a090c00c815107361d343fb4101a02e4634147919081b3036487d40df8fee1c0c31d4005800a261423f4005930a4b9406f93af000903de24684c90566106404c40d981b243ca07ac7d11aa2205c6bf40f389fa423a077c9db02a20c8c9bd40ed9ff2448c153911c81d70a3c89140e98b064092071d14d0f05021607180850056079c03c916b00920134075907d21fa03a485e89850346056489240eb805640b2071c02b010a40b48dd828f2361036e909910a810b00ac06d808502f646ea06dc07328ed0216042902100e601e406e408581b6021401580dd0aee43f40ac850b224902162bf85970b320214015912502b24cec87e915b24e207d43c391c481bb497c98f864505ed036e01591a28077089c119823b21e6422c86990db00b6439434f8f3f111221f4075904b01b643b401d93df0fde440206dc23b21ca08cc02d821321fa136c33881d7267202c2019d0f30d2609d487690c721a6436c99c823504564404872805b0cce4e3c0f6888910fa4f7c019904b04261d7c87e4013802600ac0604013805646dc009804301ba4ebc961802b01b61a4c042866300864c9c86092b7010e1d7c071912900d646640f6915c81bb00ac009804301b615dc881932701ba1a4c86080e32332056c95b912881c74ce48e48667046a088c8c0915d0eca542a06ec02b236d004e06d802b002646da06dc02b238103661478fea8177202405d40d7877e259206ac3e507d605dc03987e92c8e0542069c7ef0d9a0aea068c09317a9033e039806f0fe61fbc9d581730129033603980d68197077c10e81e6805b1e1c04a82e7045a08dc0fe805b005a0cf433a828a816702cc87d40c9a06a063c81140c5a2ee09d48b94083a37e0af48da402d805a020c02d40c1a36e470413a91a8817f456413a915681771cac11982390f3902ce879827521d902c610682fe815b19a40f640ab8ce607b2002c249000902360468004814b0bd400240a39162001204dd367000902460608004811f0404002408ba92e0012044d37f000901e62d5800480e71694002406f8b5e0012033c6270009018e0d8800480ab06cc00240538c660012028c5ff0009013e2fe800480630ddc50a40298c620012011c0050bfa1a8405a4017a35240cc15391c080270a3c819400f800a16940028017044a004c20e802311b6086c10c86370302003a011c0050026005c01181b104020544101841d135a080c17d82510062154c19393570052043c16b8227071a1e0a018c20508aa570410d89a506e100a62a983270f2e4d5c16b855b0dae1fcc1c54023800a0894102820305f608044f6841d04a205d43f087fb0f260fd416b8593010e28fc0124017800a16940028013040a115c101820113da00740d880f102a216bc043802b007d004e002863705f6008c0188013000a094401485af0b4a16ac20e8601016e507c28b81d90e1e176c0398105038e0252009c00504a200c401485ab09d606c400b85a502a2007407885af05f6008c009841d009e025436b803e809f00144bc849d014627fc9d89206806300140d880170b4a054400e80f10b5e16ac17d8023002600c43fa80a3007f00bc04081391ff100c600285a502a2256a014c0050b5e16ac20e8029009a02dc5014023800a16bc00282fb13da004c00b801d083a09440d89327010e4adc16f801500da00c44c08a3f004618dc01f87ed0fe608bc2d2805b01e2013c028803b1401014688f91ab0b06467a027c04f223a46740aa862e809f09d48db912103ca45641c08139177d012e88e912104ea448a01fc005083a18dca4b82930f0a1694078803f005e04e4424892f04ea448201fc02f02724452018c005002a27b42d5812c804708cc11e95c08027008c009800508ae1aaca1381b1092627b437280aa8027001401184570c9e18d4a1387f90c0205d42d28631002500ae31b80048047001431a9427090a4fbc9bf934f083a1804a3585af0fde14f404a803f010e00542758293292d005e0028251036210fc0118635284e115c2428017007e261417286a10d5618dc04a4017800a008c22b87db284e4fbc0bc843f083a0944300801713c6525c14682db00de0222011c023130200aa017c1ab09a500a600285ab0b5e0a7a011c9ed0045009600286370fd216bc1784023877e00140ba843f083a00ac39085ab00c500760da8004801f48cc04a400b8fae58ba002c091000a1f0c0074005801602440ca8005035e00c4017801d017e1ac200ec091035e00bc06a8195006217ec7ad88671156218c0b6800b059e008c00e831304ae10c443f401d8122)))) (q (q (ReplayFast.packedGroup 6 0x1e404a87ef0fd200cc95986610256259401ac0ff12b900ce037800f012a1fa415a87ef032e1e1c0c8800500e603c4019832b03ba00d40af9025203e09cc9eb89670e96086c97081f2806b003c0a0403380de003c04a87e9056a1fbc0cb87870322001403c813d012a057c19f883b089607c480f822d007215840ed805a801f01bc03c80110056003c144895323123c4c06c895b0246018c061400f801e0124015807900664b0c32286470d06121c4aa4033801e0124015806f00f21234019877d008e090a019c00f00c201240378079091a00cc38d82bf048d00ce037804900f21234121800f005601243c2807300a600a401a806f00f200ca02bc0eb2241011e007804900a600a401a806f00e601e49d780f30d060134023865105a2190c381850e808f1c1c08681c880670b2c356874f06fa191c02b400f809201bc03c848d000a003c96193390e3a1fdc3e3803306d24954088807925861a0c0378043264e01ec014802b00e603c404392b700fe01ac0d6817d148202341f6884502c621648ef891d2742011c607408d811a049409c813b012f20845f0408da2461d7c8924033809201e400792c30d0600440378043091a023495b8032811b01e4037800f00fa1234015805b267200fc1cb407d89d64eaa01fc0b1232d00ce015808709d6023411f82e710921d7c01987ab2249003e03e800f005601bc002807300f2256c0958063095600fc078400f80fa003c008802b009201bc0808079091a001403982b3018603641238063107603c418783b1023e239c40b8d3680fb00ac024806f00a600a401a8079091a01cc03e897506d2256ca6480df0e9a1ec400c81a512ca137c2ab928680fb025c007802b00de00a401a8079000a013491192d5020e4e9c00d831f053207ac1ef93a5061e03844ae400f80560124037802900f212340028073001e025c04c874d06d24954264807c813301344ad899b12c901f6121824700fa06da04bc04900de01cc03c848d04fa10649d3809905565322007c01100560124037810100f200140398097009a04ac9d784ab001e021407880d307620e5c410811f1a6d034e08f8dad1b5e1bdc62d40978056025c061895a812f00ac0378011009203640808079091a00140398063107603c41d783b1023e266c67f4049805601e4105936b12b61b5c06981a300e601bc03c916b12ca0014024936b091a077433e820b0fd2014c014802b006a1b2404b80e501b6053c1b583b101df206c1cb40dba32a43fc0af902e812f01e404b897301b6511a069c0790416030c9b5802b12b5032e09c802e811b01ac03a895a806b0014a46401180e601e403780dc800b01bc0398079002203740658035011a00ac037800501d9032e008806580e601bca3b4005806a02340158079000a07fc4ad801d02550016002830d00aa01cc11880af00de01cc008807901f20d3a008c005061a00d40468055005601cc0378079002202543f787e9011e08c44ad80a5015e007403240a5a23a067c7fc401180de01e42468035011a00ac4ad9271003a04ac96a840f2aa5001601a808d005601bc03c801d000a00444ad8095025649c424694d0802300d4002806f00e625ec122400580e601bca3b80730fde023c118801d006a023402a802b00de01e436b8011000a065c4008085014a023c395895b033204aa052c1f100460164040811f1ff204e460740598eba077a002c05522d601244ae8009000900d6037807300f200d400e807f01a601641ab823301950166039806f00f2007403f8059011a015401580a50fde1fa410582330dae023c11880af018f449c863911d00b644a43c38561006d0296039806f006a034c03c801d00fe023401580a500d608fc24680c6814b021c02180a481a701b409a897b148500d602c806f011a00ac03980790472034c00e8035097e031a069c01d00e601bc11c807900fe12fc065c08d005601bc03c8aed2586029202cc08d087201647ff821f09b90166037801d087202340398059005601e40659291044e01ac0438043018d032e00e80790256023403795d300e6016401582e7061a087c11c830107461f9404780c72586010c9d79309109200cc20b809d05d1031e09580a5816604640ad804a811b01cc037808d00aa07ea046c01d005601bc039807900aa00640a892b30872030c07780950fde12cc0398055018601bc0a8843901de007403c80192566023405295d3005601bc04a81910fde5054047805b0e5602c41388084814b0154061807302a210e4015806f061a51441ec937b0dae0252046c055018601cc0a88439003a00ac037808d061a51442b583d905aa4dec0518519012a176c26f84630d86034a046c055018601cc0a8802b2ba601cc00c801d00de0b54046808f0f6a142c3f780a4818701cc00c806f00f245ac087409d882e007c37b80c6806b01cc03c92c32672192432287e10fed0046039806f00f200ac01a86d7013a004400f80c3048e08fc4bd80b312aa4b0a061c079006a0274008801f00561c9c36b806f091a050c44380b2803f032c099401180561c9c36b95db00aa01cc118806f00f2103c26e83570d960f045768151091a0f841b387b10fca007c293838f002226ca04ec06f00f204ac26e83c10386027201ac02b00de01cc03c80350186488c9d581a71485030e03c806f00e608c402a802b006a) (q (ReplayFast.packedGroup 6 0x1fa400280f100360b4c88a401b801e008400d806f0fd201e4012807d0466001403980f128ee1fbc063815b21e6160c88140258042006c03786c90da608cc3f78001009e003c03c81dd29ba495403f81750832527c0c584df0312145a00dc0210fde01e44ad8025008a06249508129003604147a780b8804b01bc039802128ee003c05287e9000a03c40c8815d056a160c00085191306203c81440218002003c002806f00e601e4010809503c225ec078850b01da056c0ae81390276256c92f91c7002a002491182fd00c6005c1d187f7138e028c0c1858117c21e6426b85f31ca60172010c06f001e01cc00084bf023200941d88021009601a403c939326ee021c41f80b30a32010400c8063005e1fdc1b4846307920e5c410801e805f0094037800f00e6000425f81190042012c9c98069010e006403193770146137c41f84410a320ec403c87e50d0200bc018800b0f8a018407740318bb601e410f82090402173c4d88563072e2084090402f83fe07e43d8831b09d20842012c021001e01bc0398001097e012c034800500f24e4c9bb8087107e02cc051851900820064220806310760b1418e89750f6254642e7402180e612fc039806f001e000400280790232056c059807d03fe0084035922305fa018c07880a30a3204e426b8183007604ec09c811902b604c43a881150c5e2f840aa861b0be646748d78f8f22b202ac02e402180de003c08c815b275602ca000c02b00720084000800f000a01bc0398079006200bc3f283a503c200940ae80631e1e03c409c8183203e024c019402f806200bc0378001007201e40398005001e25ec010803f12b6018c3fb922302560d84067403f83c205741d1834d01e2407c09c80930305009601c8001001e01bc0398079074a1abc012922312b500ce0198be4806301bc03980308077032c0e64039800200d6037850a806351dc000402f800201cc25f402180de01cc000800f00ca12fc01580ec8003003c000802b00424474037800f000200ac0178021222a00d405287e9000a01e411383a3225200c48874035814a112c11c9112804300bc0028073006a0084023803901e21fa43f7800f00f204e401d8183004e027c40b8b0c8073011c010802f0fd200040078079007200ec01f85730255011e002807301e201bc03c81390276011c01f80d1030500fe017806f001e00ac3f48049044e1fbc0008067007e08e4028808910120ae41eb83db277e06b416e866a8093064415a815d01d100fe017813b00421fbc015806f00f208cc36b807f01fa016c01f81bb1a11011e09c8021006a00bc3f487ef0056000403c83a31216026c02385730256089c4ad404780de01e40238182804300d401787ef000a01bc039807900c63c3c078813903060084023c09300650086017802b00c601e4039800501e204e40c187ef1e1e00d43f48001001e01bc023834d180e17cc0104047801e1fa4039800501e2018c03c8139030604ec3f78f0f00de17c40108be110421b5c3cf403b8076160c8c2815b21d500ee8c5815b21e100862a386b70746242c01d8565122e23dc1138191056a05742c18020807704440ad808b2492064201ac02f0fd21fbc35b8001000a01bc0398079006a018c78780f1027204940c18be517e2242c2a380930be200ec48b81e90aca171c5e0403b91ee02041544035800a01cc078806f001e0004015802f0fde00d402487e9000a01cc03c813b008e00ec0288809004e242c50a892e8093003c002806f00f204440ad883b03ba08cc0c840478276019c023857308820e8c09581ad00e2089c0bf4047942a35446a78d591692151c2f889e48077064403f90e4806b00bc3f487ef000200140378079007204e409281831606242c08b809b006a2fc201cc00500e603c201ac13903062c0c5f285470be63b1c049816a8067205c603402f801e00ac0378119012a0004002807300f203c4025815b016601f49d5807f00d6018c01781ff000a032a017c75100c200bc0aa919d235e02b48ac402f8272304440b8be6805b1e7c04b8124804f01e40ff8f0f0255001e4b2815100c64aca000c00f0056001c04a87e90fde01cc0008151003201e4013810326c24bec7a38034804f003c0158007012a1b2436984730dae01bc3f78197032201cc000801902a2014c0148131000a01e40138033005a00bca47819b057100be395808504e220041d8837a805b003c04a80270dae01bc3f482b50fde065c0c8836f000a01cc12e8089005e073401c844b03e2073c0164039832204f4107805b06760a92019c00f012a1b5c36987ef00de0644002807300f207bc116808903e200bc0e6844b0c3e10dc0ce8871122600cc3b18059047a0212019c3971b8607a46da40278fd21fbc0ee8a3704360472003c0730002006403792b68003014c015800f00de01cc03c80630346069401992b7125220fc03f80270082016c00080070fde1fa411382390dae0e7c1ec80fb007600fc04d80bb013a04bc13c4007823202cc13c833b000e41ec83b8fab20f1001e0e080a1014e02a459f81d50226024c43d90b7233a017c003400180de01cc019883f256e010403c806300fe24a40d2817700a600a4015800f03fe0774162897500022bb418d81f9016612543d8821f0412176c2e7818b0482576ca2381670932045c09f403380e6068c031802b001e) (ReplayFast.packedGroup 5 0x6c1cb8417019a148c13490da80371d943ac80c5110e45fa008cfeb000b20ec40d8416800700ac00087ed0fea01bc03980790006001400893af097e005c04084cb14650066000807301cd004603780730012497a002c003000a00ac03780010fea025403c93af009a03644bb80f3210e01cc014801b003201541e28010803300ac03780010fea025402680d900f201cc00c801f00760f0c1de80af1261007e02b8ff880370034280855524c10016001802b00021fd4037807300f2055c118800500160f141df83c7009602cc09c813b0022018c0164011882e007c410883a8007000c0088021000201bc11a802b0fe61fd403980790462001400583c5077e08bc14d801b0086020c120804b01661464400827102761d1a00dc00100de08d41e383bf000a00ac3fa8087002a008c00d875a804701cc01140218022000c0398021004708c4000806f044608d43f687f5002600ac3f98079000a002c1e283bf078e08bc1cb805b00464b0c33186450c8e1d140129101023603d2012c7870682431c2c1813b21a243dc86c846f21e9008e04183410165008601e800100de08d401587f50eb6001404383bf078e005400dc07300021fd4118802b011a019c49e80e4802300043fa806f00560214008875f010240aa008c073000600ac000823100de02143f98081023e38344009030800701cc25f806f010a00ac00087f30fea01e40088003010240ac064901f0ebe200419880931c31000e03780010fda00ac3fa8017010a01cc4bd87f300f2146405a850b24be03b417e800f205603248018217205e1994001400f82b243ec15390ec801700040378079078a01f2002c00100de01cc1df883e800300ac00d807300de0084a3b87ef001e01e401281910016001c00083b1089607c436b822d06d203ba000c01b00e6002c0a88001009e00840d2806302ee003c03c86d30d9211cc0188153000a176c509910b0f2a145c14a9178800b008436486d308e6003c039801b0016054400086d7004601e403780050fde0094003817700c600bc0278067110a179426f81c70c9a053c06d40318d921b4c239806702ee013c08581092c7a071a017c075043605fc1b4883a801701bc0078073004251dc00d802503220004002800b0dae0804110802303e2112c0a781de8017003c010801b0fd21fbc000804f000a1b5c36986c901aa002c017835b2c5e176c50983d70a2e08a40db80b7108d00be2398001009e01e4885818b09be00a42f2400b88e60004027807900ce1104005910b2c7a062a012c0210002003c037807300d24adc41f93770032110411386d30d92028c00588f4803701cc037802128ee))) (q (q (ReplayFast.packedGroup 4 0xc3a886b912921d2c0038223017d001e03780010fea00ac3f680c100e602f479f804b000e42da006c0010fea1fcc002802b00de020c3338095046a000c3a887ed00e603048bb86910d7225243a5822322b202f479f804b2176001e0d180e6800b01e403780010fea00ac001800d00c201cc002804d275e1df40039147005600043fa806f0022007a003c0f7000d004601580010fea01bc3f6801300e608c42c180812049003611a81570f09001601580010fea01bc0398079000a037406c40058006018401580010fda1fd4037807300f200143c2877d0462003400c8303113a4e9a006c0dd00210016015806f00f24ebc00c800d000a526472a400d9cae056477a400580f201bc9d78019001200ac00087ed0fea01cc002800d1262497c0084019800201cc06b400d80f201bc9d78009001a423c4bb80f3005600043f687f500e6018c00e8019005203c428786770023004c00f815901d100161e28000800700ac00087f30fea01bc03c80030ff20144a35808f03fe0ae40138f0f07ba00440488005275e00240068683258603cc06c80290cee143a008c00100061fcc013802b0fea01bc008807b001e025428580ec8023000c00087f31e1e009c04481ff011e00ac03c8011000201bc11a802b0fe61fb43fa8079147608bc02d90a11402) (ReplayFast.packedGroup 2 0x1cc003925f000a00043fa802b00e601bc0018007001601dc0768009002a40ac01580010fea01bc03c800f078a04b2005c23500da038a003c0010fea0014037802b012a002c05980070fe6020c3f691a101821e1c2b08037045e016a003c06f0056000400287f5012a08d400680c504ea1a4c3f980830cce)) (q (ReplayFast.packedGroup 1 0x1c4bd800b002e00240078011002603b451982a7001a455a009c035000d00460378073228e001a007c6690cce469a006c6910d724b2c05e400980de) (ReplayFast.packedGroup 0 0x2b00021fcc3f687f500de01cc0018751000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42520 : (runProg 6 (evenMask 217) (s42520,get4 s42520 0) p42520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [12] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 33] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h40 h63 h64 h72 h76 h80 h84 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s42520 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3169 64),Z6809,(R u1 Z3 1)⟩,⟨(R u84 Z967 84),Z4239,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1505 29),Z5279,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),(R Z5821 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3493,(R Z7013 u40 40),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1125,Z4533,Z1125,Z1125⟩,⟨Z1761,(R Z5486 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2553 113),(R Z6069 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z429,Z3677,(R Z7269 u40 40),Z429⟩,⟨(R u84 Z1232 84),Z5059,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1960,Z5591,Z1960,Z1960⟩,⟨Z2756,Z6350,Z2756,Z2756⟩⟩,⟨⟨(R Z693 u16 16),Z3874,(R Z7665 u40 40),(R Z693 u16 16)⟩,⟨Z1380,(R Z5167 u103 103),Z1380,Z1380⟩,⟨Z2208,Z5693,Z2208,Z2208⟩,⟨(R Z2890 u128 128),(R Z6540 u40 40),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3279 64),Z6843,(R u65 Z31 65)⟩,⟨(R u84 Z1022 84),Z4356,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u93 Z1536 93),Z5303,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z5864,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩⟩,⟨⟨(R u8 Z251 8),Z3542,(R Z7087 u40 40),(R u8 Z251 8)⟩,⟨Z1147,Z4568,Z1147,Z1147⟩,⟨Z1818,Z5516,Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z6128,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z495,Z3719,(R Z7362 u40 40),Z495⟩,⟨(R u93 Z1287 93),Z5098,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1989,Z5612,Z1989,Z1989⟩,⟨Z2779,Z6412,Z2779,Z2779⟩⟩,⟨⟨Z750,Z4131,(R Z7742 u40 40),Z750⟩,⟨Z1409,(R Z5214 u103 103),Z1409,Z1409⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5720,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z2964,(R Z6606 u40 40),Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3368,Z6903,(R u65 Z64 65)⟩,⟨(R u84 Z1038 84),Z4430,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u93 Z1591 93),Z5436,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2499 49),Z5982,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z298,Z3585,(R Z7150 u40 40),Z298⟩,⟨Z1173,(R Z4628 u103 103),Z1173,Z1173⟩,⟨Z1854,Z5537,Z1854,Z1854⟩,⟨(R (R Z2654 u20 20) u60 60),Z6182,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z531,Z3765,Z7516,Z531⟩,⟨Z1327,Z5121,Z1327,Z1327⟩,⟨(R (R Z2081 u72 72) u103 103),Z5638,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2817,Z6460,Z2817,Z2817⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4162,(R Z7806 u40 40),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u84 Z1450 84),Z5236,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2306 45),Z5745,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2991,Z6681,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3439,(R Z6963 u40 40),(R u1 Z102 1)⟩,⟨Z1098,Z4492,Z1098,Z1098⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5459,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),Z6018,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3633,Z7238,(R (R Z349 u72 72) u103 103)⟩,⟨Z1198,Z4676,Z1198,Z1198⟩,⟨(R u109 Z1906 109),(R Z5561 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),Z6228,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3829,Z7633,(R (R u12 Z586 12) u16 16)⟩,⟨Z1353,Z5143,Z1353,Z1353⟩,⟨Z2156,Z5666,Z2156,Z2156⟩,⟨Z2853,(R Z6501 u40 40),Z2853,Z2853⟩⟩,⟨⟨(R u84 Z922 84),Z4202,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1489 93),Z5256,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z5784,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3051 u127 127),Z6744,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3207 u128 128),Z6820,(R u65 Z19 65)⟩,⟨(R u84 Z971 84),Z4248,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u29 Z1509 29),(R Z5285 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),(R Z5828 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z194,Z3500,Z7041,Z194⟩,⟨Z1134,Z4538,Z1134,Z1134⟩,⟨Z1770,Z5492,Z1770,Z1770⟩,⟨(R u113 Z2557 113),Z6088,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3683,Z7308,(R u65 Z446 65)⟩,⟨(R u84 Z1240 84),Z5067,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1964,Z5596,Z1964,Z1964⟩,⟨Z2764,Z6358,Z2764,Z2764⟩⟩,⟨⟨(R u80 Z708 80),Z3878,Z7693,(R u80 Z708 80)⟩,⟨Z1384,Z5173,Z1384,Z1384⟩,⟨(R Z2212 u44 44),Z5700,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2916 u61 61),Z6556,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3319,Z6852,(R u1 Z36 1)⟩,⟨(R u84 Z1026 84),Z4384,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u29 Z1556 29),Z5420,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),Z5890,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3564,Z7113,(R u8 Z263 8)⟩,⟨Z1152,Z4576,Z1152,Z1152⟩,⟨Z1834,Z5522,Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z6136,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3735,(R Z7375 u40 40),(R Z507 u76 76)⟩,⟨Z1304,Z5105,Z1304,Z1304⟩,⟨(R Z1998 u40 40),Z5619,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2783,(R Z6420 u40 40),Z2783,Z2783⟩⟩,⟨⟨(R u80 Z758 80),Z4139,(R Z7746 u40 40),(R u80 Z758 80)⟩,⟨Z1413,Z5218,Z1413,Z1413⟩,⟨(R u108 Z2279 108),(R Z5726 u103 103),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R Z2970 u60 60),(R Z6612 u40 40),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3394,Z6908,(R u65 Z68 65)⟩,⟨Z1042,Z4450,Z1042,Z1042⟩,⟨(R u64 Z1615 64),Z5441,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u113 Z2508 113),Z5989,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z304 8),Z3594,Z7185,(R u8 Z304 8)⟩,⟨Z1180,(R Z4643 u103 103),Z1180,Z1180⟩,⟨(R u108 Z1858 108),Z5545,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6188,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z556,Z3793,(R Z7540 u40 40),Z556⟩,⟨Z1331,Z5127,Z1331,Z1331⟩,⟨(R u45 Z2095 45),Z5645,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2836 u103 103),Z6472,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4167,(R Z7815 u40 40),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1469 29),Z5241,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),Z5759,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u63 Z3011 63),Z6704,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3455,(R Z6974 u40 40),(R u65 Z116 65)⟩,⟨Z1107,Z4500,Z1107,Z1107⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5466,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z6033,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3642,Z7243,(R u8 Z354 8)⟩,⟨Z1203,Z4688,Z1203,Z1203⟩,⟨Z1943,Z5568,Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z6250,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z3843,Z7638,(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1357,(R Z5149 u103 103),Z1357,Z1357⟩,⟨(R Z2160 u44 44),Z5673,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2867,Z6517,Z2867,Z2867⟩⟩,⟨⟨Z926,Z4210,Z926,Z926⟩,⟨(R u93 Z1493 93),Z5261,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),(R Z5794 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6755,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 (R Z3237 u61 61) 63),Z6826,(R u65 Z23 65)⟩,⟨Z981,Z4330,Z981,Z981⟩,⟨(R u93 Z1528 93),(R Z5290 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2382,Z5839,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z221 65),Z3527,Z7056,(R u65 Z221 65)⟩,⟨Z1139,Z4546,Z1139,Z1139⟩,⟨Z1799,Z5499,Z1799,Z1799⟩,⟨(R u49 Z2577 49),Z6104,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z459,Z3707,Z7332,Z459⟩,⟨Z1254,Z5089,Z1254,Z1254⟩,⟨Z1968,Z5601,Z1968,Z1968⟩,⟨Z2771,Z6368,Z2771,Z2771⟩⟩,⟨⟨(R u80 Z712 80),Z3882,(R Z7706 u40 40),(R u80 Z712 80)⟩,⟨Z1394,Z5179,Z1394,Z1394⟩,⟨(R u108 Z2219 108),Z5710,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u113 Z2933 113),(R Z6570 u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3327,(R Z6860 u40 40),(R u1 Z40 1)⟩,⟨(R u84 Z1030 84),Z4403,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5425,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5954,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩⟩,⟨⟨Z290,Z3570,Z7123,Z290⟩,⟨Z1160,Z4599,Z1160,Z1160⟩,⟨Z1845,Z5527,Z1845,Z1845⟩,⟨(R u113 Z2616 113),Z6148,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z512,Z3756,Z7501,Z512⟩,⟨Z1311,Z5110,Z1311,Z1311⟩,⟨(R Z2002 u40 40),(R Z5626 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2787,Z6440,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z807 80),Z4147,(R Z7771 u40 40),(R u80 Z807 80)⟩,⟨(R u12 Z1425 12),Z5226,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5732,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R u124 Z2976 124),(R Z6622 u40 40),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨Z88,Z3401,Z6913,Z88⟩,⟨(R u93 Z1070 93),Z4456,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u80 Z1640 80),Z5448,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2512 113),Z5996,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3614,Z7218,(R u8 Z309 8)⟩,⟨Z1187,Z4655,Z1187,Z1187⟩,⟨(R u108 Z1862 108),(R Z5551 u103 103),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u84 Z2667 84),Z6194,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z561 u76 76),Z3799,(R Z7544 u40 40),(R Z561 u76 76)⟩,⟨Z1341,Z5132,Z1341,Z1341⟩,⟨(R u109 Z2122 109),Z5656,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2840,Z6480,Z2840,Z2840⟩⟩,⟨⟨Z900,Z4172,Z900,Z900⟩,⟨(R u29 Z1477 29),Z5247,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z5769,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u63 Z3018 63),Z6722,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3462,Z6987,(R u65 Z126 65)⟩,⟨Z1114,Z4518,Z1114,Z1114⟩,⟨Z1733,Z5474,Z1733,Z1733⟩,⟨(R u49 Z2529 49),Z6052,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3652,Z7255,(R (R u8 Z374 8) u16 16)⟩,⟨(R u8 Z1211 8),Z4696,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z1948 u40 40),Z5575,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2743,Z6260,Z2743,Z2743⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3854,Z7643,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1362,Z5153,Z1362,Z1362⟩,⟨(R u108 Z2166 108),Z5678,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2873,Z6524,Z2873,Z2873⟩⟩,⟨⟨Z936,Z4216,Z936,Z936⟩,⟨(R u93 Z1497 93),Z5266,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),Z5800,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3093 124),Z6766,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 (R u63 Z3272 63) 64),Z6833,(R u65 Z27 65)⟩,⟨(R u84 Z1018 84),Z4342,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1532 93),Z5296,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2386 45),Z5848,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3536,Z7062,(R u65 Z233 65)⟩,⟨Z1143,(R Z4560 u103 103),Z1143,Z1143⟩,⟨(R Z1813 u103 103),Z5510,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2588 49),Z6118,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u12 Z473 12),Z3713,Z7348,(R u12 Z473 12)⟩,⟨(R u29 Z1266 29),Z5093,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1973,Z5606,Z1973,Z1973⟩,⟨Z2775,Z6392,Z2775,Z2775⟩⟩,⟨⟨(R Z745 u16 16),Z3889,(R Z7710 u40 40),(R Z745 u16 16)⟩,⟨Z1404,Z5188,Z1404,Z1404⟩,⟨(R u108 Z2224 108),Z5715,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2946,Z6586,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3337,Z6889,(R u1 Z44 1)⟩,⟨(R u84 Z1034 84),Z4416,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u93 Z1580 93),Z5431,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),Z5968,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3578,Z7133,(R Z294 u72 72)⟩,⟨Z1167,Z4608,Z1167,Z1167⟩,⟨Z1850,Z5533,Z1850,Z1850⟩,⟨(R (R Z2650 u20 20) u60 60),Z6164,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u12 Z519 12),Z3761,Z7506,(R u12 Z519 12)⟩,⟨Z1320,Z5116,Z1320,Z1320⟩,⟨Z2073,Z5632,Z2073,Z2073⟩,⟨(R u63 Z2802 63),Z6452,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4154,Z7789,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u124 Z1443 124),Z5230,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2301 45),Z5738,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z2985 124),Z6664,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3432,Z6947,(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),Z4471,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1654 u128 128),Z5455,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2516 113),Z6006,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z340,Z3618,Z7229,Z340⟩,⟨Z1193,Z4666,Z1193,Z1193⟩,⟨(R u45 Z1873 45),Z5555,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u84 Z2673 84),Z6212,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u12 Z567 12),Z3813,(R Z7597 u40 40),(R u12 Z567 12)⟩,⟨Z1348,Z5138,Z1348,Z1348⟩,⟨Z2144,Z5661,Z2144,Z2144⟩,⟨(R u64 Z2845 64),Z6493,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z906 u20 20),Z4182,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1485 93),Z5251,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z5775,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3033 124),Z6738,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3467,(R Z7001 u40 40),(R u65 Z130 65)⟩,⟨Z1119,Z4527,Z1119,Z1119⟩,⟨Z1737,Z5479,Z1737,Z1737⟩,⟨(R u113 Z2549 113),Z6061,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3671,Z7262,(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R Z1223 u20 20),Z4704,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1953,Z5587,Z1953,Z1953⟩,⟨Z2750,Z6276,Z2750,Z2750⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3861,Z7654,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1370,Z5160,Z1370,Z1370⟩,⟨(R u108 Z2178 108),(R Z5685 u103 103),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2882,Z6534,Z2882,Z2882⟩⟩,⟨⟨(R Z958 u20 20),Z4227,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1501 29),Z5272,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),Z5807,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6771 u40 40),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3183 u61 61),(R Z6810 u40 40),(R u1 Z6 1)⟩,⟨(R u84 Z968 84),Z4240,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1506 29),Z5280,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),(R Z5823 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3495,(R Z7014 u40 40),(R u84 Z177 84)⟩,⟨Z1128,Z4534,Z1128,Z1128⟩,⟨Z1762,Z5488,Z1762,Z1762⟩,⟨(R u113 Z2554 113),(R Z6070 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3679,(R Z7270 u40 40),(R u65 Z434 65)⟩,⟨(R u84 Z1234 84),Z5062,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1961,Z5592,Z1961,Z1961⟩,⟨Z2757,Z6353,Z2757,Z2757⟩⟩,⟨⟨(R Z694 u16 16),Z3875,Z7680,(R Z694 u16 16)⟩,⟨Z1381,(R Z5168 u103 103),Z1381,Z1381⟩,⟨Z2209,Z5694,Z2209,Z2209⟩,⟨(R Z2891 u128 128),Z6548,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 (R Z3290 u60 60) 64),Z6845,(R u65 Z32 65)⟩,⟨(R u84 Z1023 84),Z4362,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1553,Z5305,Z1553,Z1553⟩,⟨(R u45 Z2397 45),Z5874,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u8 Z259 8),Z3543,(R Z7099 u40 40),(R u8 Z259 8)⟩,⟨Z1148,Z4569,Z1148,Z1148⟩,⟨Z1821,Z5517,Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z6130,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z502,Z3722,(R Z7371 u40 40),Z502⟩,⟨(R u93 Z1292 93),Z5100,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1990,Z5613,Z1990,Z1990⟩,⟨Z2780,Z6414,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z755 80),Z4132,(R Z7743 u40 40),(R u80 Z755 80)⟩,⟨Z1410,Z5215,Z1410,Z1410⟩,⟨(R u108 Z2273 108),Z5721,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2965,(R Z6608 u40 40),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3382,Z6905,(R u65 Z65 65)⟩,⟨(R u84 Z1039 84),Z4435,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u93 Z1593 93),Z5437,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),Z5984,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3589,Z7159,(R Z299 u72 72)⟩,⟨Z1174,(R Z4631 u103 103),Z1174,Z1174⟩,⟨(R u108 Z1855 108),Z5538,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u124 Z2659 124),Z6184,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z550,Z3767,Z7517,Z550⟩,⟨Z1328,Z5122,Z1328,Z1328⟩,⟨(R Z2082 u72 72),Z5639,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2820,(R Z6462 u40 40),Z2820,Z2820⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4163,(R Z7808 u40 40),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u124 Z1452 124),Z5237,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2308 45),Z5748,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2992,Z6682,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3451,Z6971,(R u1 Z103 1)⟩,⟨Z1099,Z4494,Z1099,Z1099⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5460,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,Z6020,Z2522,Z2522⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3637,Z7239,(R (R Z350 u72 72) u103 103)⟩,⟨Z1199,Z4679,Z1199,Z1199⟩,⟨(R Z1920 u103 103),(R Z5562 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2713 113),Z6238,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3830,Z7634,(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1354,Z5144,Z1354,Z1354⟩,⟨(R Z2157 u44 44),Z5667,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u64 Z2855 64),(R Z6504 u40 40),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u84 Z923 84),Z4203,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1490 93),Z5258,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),(R Z5790 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3080 124),Z6748,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3208 u128 128),(R Z6821 u40 40),(R u65 Z20 65)⟩,⟨(R u84 Z972 84),Z4316,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u29 Z1510 29),(R Z5286 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2364 109),(R Z5830 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3503,(R Z7045 u40 40),(R u1 Z195 1)⟩,⟨Z1135,Z4539,Z1135,Z1135⟩,⟨Z1774,Z5494,Z1774,Z1774⟩,⟨(R u113 Z2558 113),Z6092,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3684,(R Z7312 u40 40),(R u65 Z447 65)⟩,⟨Z1242,Z5068,Z1242,Z1242⟩,⟨Z1965,Z5598,Z1965,Z1965⟩,⟨Z2768,Z6360,Z2768,Z2768⟩⟩,⟨⟨(R u80 Z709 80),Z3879,Z7695,(R u80 Z709 80)⟩,⟨Z1385,Z5174,Z1385,Z1385⟩,⟨(R Z2213 u44 44),Z5703,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u113 Z2921 113),Z6560,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,(R Z6857 u40 40),(R u1 Z37 1)⟩,⟨(R u84 Z1027 84),(R Z4392 u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5421,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2433 u103 103) u127 127),Z5902,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z267,Z3566,Z7114,Z267⟩,⟨Z1154,Z4584,Z1154,Z1154⟩,⟨(R (R Z1840 u40 40) u44 44),Z5523,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2613 113),(R Z6138 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3737,Z7390,(R Z508 u76 76)⟩,⟨Z1307,Z5106,Z1307,Z1307⟩,⟨(R Z1999 u40 40),Z5620,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2784,Z6428,Z2784,Z2784⟩⟩,⟨⟨(R u80 Z759 80),Z4142,Z7757,(R u80 Z759 80)⟩,⟨Z1414,Z5220,Z1414,Z1414⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z5727 u103 103),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R Z2972 u60 60),(R Z6614 u40 40),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3395,(R Z6909 u40 40),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),Z4451,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u64 Z1624 64),Z5443,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2509 113),Z5990,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3595,Z7186,(R u8 Z306 8)⟩,⟨Z1181,(R Z4644 u103 103),Z1181,Z1181⟩,⟨(R u108 Z1859 108),Z5546,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u84 Z2664 84),Z6189,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z557,Z3794,(R Z7541 u40 40),Z557⟩,⟨Z1332,Z5128,Z1332,Z1332⟩,⟨(R u109 Z2115 109),Z5648,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6476,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4169,Z7835,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1470 29),Z5242,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),(R Z5763 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u63 Z3012 63),Z6714,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3456,Z6976,(R u65 Z117 65)⟩,⟨Z1108,Z4506,Z1108,Z1108⟩,⟨Z1712,Z5468,Z1712,Z1712⟩,⟨(R u49 Z2526 49),Z6034,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3644,Z7248,(R u8 Z356 8)⟩,⟨(R u8 Z1204 8),Z4693,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z1945 u40 40),Z5570,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2731,Z6252,Z2731,Z2731⟩⟩,⟨⟨Z618,Z3847,Z7639,Z618⟩,⟨Z1358,Z5150,Z1358,Z1358⟩,⟨Z2161,Z5674,Z2161,Z2161⟩,⟨Z2869,Z6520,Z2869,Z2869⟩⟩,⟨⟨Z927,Z4211,Z927,Z927⟩,⟨(R u93 Z1494 93),Z5262,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),Z5796,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3087 124),(R Z6756 u40 40),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 (R u63 Z3266 63) 64),Z6829,(R u65 Z24 65)⟩,⟨Z988,Z4332,Z988,Z988⟩,⟨(R u93 Z1529 93),Z5292,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2383 45),Z5841,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3528,Z7057,(R u65 Z226 65)⟩,⟨Z1140,Z4547,Z1140,Z1140⟩,⟨Z1801,Z5501,Z1801,Z1801⟩,⟨(R u49 Z2578 49),Z6106,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u12 Z463 12),Z3708,(R Z7335 u40 40),(R u12 Z463 12)⟩,⟨(R u29 Z1255 29),Z5090,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1969,Z5602,Z1969,Z1969⟩,⟨Z2772,(R Z6369 u40 40),Z2772,Z2772⟩⟩,⟨⟨Z722,Z3883,(R Z7707 u40 40),Z722⟩,⟨Z1400,Z5181,Z1400,Z1400⟩,⟨(R u108 Z2220 108),Z5711,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u113 Z2934 113),(R Z6572 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3328,(R Z6861 u40 40),(R u1 Z41 1)⟩,⟨(R u84 Z1031 84),Z4404,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u29 Z1567 29),Z5426,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5956,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩⟩,⟨⟨Z291,Z3572,Z7124,Z291⟩,⟨Z1161,Z4602,Z1161,Z1161⟩,⟨(R u108 Z1846 108),Z5528,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2617 113),Z6154,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u12 Z515 12),Z3758,Z7502,(R u12 Z515 12)⟩,⟨Z1315,Z5111,Z1315,Z1315⟩,⟨Z2067,(R Z5627 u103 103),Z2067,Z2067⟩,⟨(R u63 Z2795 63),Z6444,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u80 Z813 80),Z4148,(R Z7772 u40 40),(R u80 Z813 80)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5227 u103 103),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2297 45),Z5733,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2982,(R Z6624 u40 40),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3403,Z6914,(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),Z4462,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u80 Z1644 80),Z5449,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2513 113),(R Z5997 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3615,(R Z7219 u40 40),(R u8 Z310 8)⟩,⟨Z1190,Z4656,Z1190,Z1190⟩,⟨(R u108 Z1864 108),Z5552,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6196,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R Z562 u76 76),Z3800,Z7559,(R Z562 u76 76)⟩,⟨Z1342,Z5133,Z1342,Z1342⟩,⟨(R u109 Z2128 109),Z5657,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2841,Z6481,Z2841,Z2841⟩⟩,⟨⟨Z901,Z4174,Z901,Z901⟩,⟨(R u29 Z1480 29),Z5248,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2318 109),Z5770,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3023 u60 60),(R Z6723 u40 40),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3463,Z6988,(R u65 Z127 65)⟩,⟨Z1116,Z4519,Z1116,Z1116⟩,⟨Z1734,Z5475,Z1734,Z1734⟩,⟨(R u49 Z2530 49),Z6056,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3653,(R Z7257 u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u8 Z1215 8),Z4701,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1949,Z5577,Z1949,Z1949⟩,⟨Z2744,(R Z6262 u40 40),Z2744,Z2744⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3855,(R Z7644 u40 40),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1364,Z5155,Z1364,Z1364⟩,⟨(R u108 Z2175 108),(R Z5681 u103 103),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2876,Z6526,Z2876,Z2876⟩⟩,⟨⟨Z953,Z4219,Z953,Z953⟩,⟨(R u93 Z1498 93),Z5268,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),Z5802,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6768,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 (R u63 Z3273 63) 64),Z6835,(R u65 Z28 65)⟩,⟨(R u84 Z1019 84),Z4350,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u93 Z1533 93),Z5298,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2393 45),Z5853,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z244,Z3538,Z7064,Z244⟩,⟨Z1144,Z4562,Z1144,Z1144⟩,⟨(R Z1814 u103 103),Z5511,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2589 49),Z6120,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u12 Z475 12),Z3715,Z7351,(R u12 Z475 12)⟩,⟨(R u29 Z1267 29),Z5095,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1974,Z5608,Z1974,Z1974⟩,⟨Z2776,Z6404,Z2776,Z2776⟩⟩,⟨⟨(R Z746 u16 16),Z4122,Z7725,(R Z746 u16 16)⟩,⟨Z1406,Z5208,Z1406,Z1406⟩,⟨(R u108 Z2225 108),(R Z5717 u103 103),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2952,Z6588,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3339,Z6890,(R u1 Z45 1)⟩,⟨(R u84 Z1035 84),Z4422,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u93 Z1581 93),Z5432,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2492 49),Z5974,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3579,(R Z7137 u40 40),(R Z295 u72 72)⟩,⟨Z1169,Z4616,Z1169,Z1169⟩,⟨Z1851,(R Z5534 u103 103),Z1851,Z1851⟩,⟨(R Z2651 u20 20),Z6170,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u12 Z522 12),Z3762,Z7509,(R u12 Z522 12)⟩,⟨Z1321,Z5117,Z1321,Z1321⟩,⟨(R (R Z2078 u72 72) u103 103),Z5633,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2803,Z6454,Z2803,Z2803⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4155,(R Z7803 u40 40),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u84 Z1444 84),Z5231,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2302 45),Z5739,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z2986 124),Z6668,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3433,Z6948,(R u1 Z99 1)⟩,⟨Z1091,Z4472,Z1091,Z1091⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5456 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),Z6008,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z343,Z3619,(R Z7230 u40 40),Z343⟩,⟨Z1195,Z4667,Z1195,Z1195⟩,⟨(R u45 Z1879 45),Z5557,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6216,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u12 Z568 12),Z3816,(R Z7607 u40 40),(R u12 Z568 12)⟩,⟨Z1349,Z5139,Z1349,Z1349⟩,⟨Z2145,Z5663,Z2145,Z2145⟩,⟨Z2847,Z6494,Z2847,Z2847⟩⟩,⟨⟨(R Z907 u20 20),Z4183,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1486 93),Z5252,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z5777,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3034 124),Z6739,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨Z141,Z3488,(R Z7010 u40 40),Z141⟩,⟨Z1120,Z4530,Z1120,Z1120⟩,⟨Z1749,(R Z5482 u103 103),Z1749,Z1749⟩,⟨(R u113 Z2550 113),Z6062,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z406,Z3672,(R Z7266 u40 40),Z406⟩,⟨(R u84 Z1228 84),Z4714,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1954,Z5588,Z1954,Z1954⟩,⟨Z2752,Z6280,Z2752,Z2752⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3866,(R Z7661 u40 40),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1374,Z5161,Z1374,Z1374⟩,⟨Z2182,Z5688,Z2182,Z2182⟩,⟨Z2885,Z6536,Z2885,Z2885⟩⟩,⟨⟨(R Z959 u20 20),Z4231,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1502 29),Z5273,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2339 45),Z5809,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6794,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3205 u128 128),Z6818,(R u1 Z11 1)⟩,⟨(R u84 Z969 84),Z4246,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 Z1507 29),Z5281,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),(R Z5824 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3496,Z7029,(R u84 Z183 84)⟩,⟨Z1131,Z4535,Z1131,Z1131⟩,⟨Z1763,Z5489,Z1763,Z1763⟩,⟨(R u113 Z2555 113),(R Z6072 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3680,Z7280,(R u65 Z440 65)⟩,⟨Z1236,Z5063,Z1236,Z1236⟩,⟨Z1962,Z5593,Z1962,Z1962⟩,⟨Z2762,Z6354,Z2762,Z2762⟩⟩,⟨⟨(R Z695 u16 16),Z3876,Z7688,(R Z695 u16 16)⟩,⟨Z1382,(R Z5170 u103 103),Z1382,Z1382⟩,⟨(R Z2210 u44 44),Z5696,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2892 u128 128),Z6552,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,(R Z6848 u40 40),(R u65 Z34 65)⟩,⟨(R u84 Z1024 84),Z4364,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u29 Z1554 29),Z5308,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5878,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R u8 Z261 8),Z3547,Z7107,(R u8 Z261 8)⟩,⟨Z1149,Z4571,Z1149,Z1149⟩,⟨Z1822,Z5519,Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z6132,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z504,Z3724,(R Z7372 u40 40),Z504⟩,⟨(R u93 Z1293 93),Z5102,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1994,Z5615,Z1994,Z1994⟩,⟨Z2781,Z6416,Z2781,Z2781⟩⟩,⟨⟨(R u80 Z756 80),Z4134,(R Z7744 u40 40),(R u80 Z756 80)⟩,⟨Z1411,Z5216,Z1411,Z1411⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5723,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R Z2967 u60 60),(R Z6609 u40 40),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3392,Z6906,(R u65 Z66 65)⟩,⟨(R u84 Z1040 84),Z4442,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1604 u127 127),Z5438,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2506 113),Z5986,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z300,Z3591,Z7165,Z300⟩,⟨Z1175,(R Z4632 u103 103),Z1175,Z1175⟩,⟨Z1856,Z5540,Z1856,Z1856⟩,⟨Z2660,Z6185,Z2660,Z2660⟩⟩,⟨⟨Z551,Z3773,(R Z7523 u40 40),Z551⟩,⟨Z1329,Z5123,Z1329,Z1329⟩,⟨Z2083,Z5641,Z2083,Z2083⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6464 u40 40),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4164,(R Z7809 u40 40),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5238,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2310 45),Z5754,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2997,Z6684,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3452,Z6972,(R u1 Z104 1)⟩,⟨Z1101,Z4495,Z1101,Z1101⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5462,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),Z6024,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3639,(R Z7240 u40 40),(R (R Z351 u72 72) u103 103)⟩,⟨Z1200,Z4686,Z1200,Z1200⟩,⟨Z1924,(R Z5564 u103 103),Z1924,Z1924⟩,⟨(R u113 Z2714 113),Z6244,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z3837,(R Z7635 u40 40),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1355,Z5146,Z1355,Z1355⟩,⟨(R Z2158 u44 44),Z5668,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u64 Z2858 64),Z6512,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u84 Z924 84),Z4206,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1491 93),Z5259,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),(R Z5791 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6753,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3209,Z6823,(R u65 Z21 65)⟩,⟨Z979,Z4318,Z979,Z979⟩,⟨Z1526,(R Z5287 u103 103),Z1526,Z1526⟩,⟨(R u109 Z2365 109),(R Z5833 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3505,Z7050,(R u1 Z207 1)⟩,⟨Z1137,Z4540,Z1137,Z1137⟩,⟨Z1788,Z5495,Z1788,Z1788⟩,⟨Z2575,Z6096,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z452 65),Z3686,Z7323,(R u65 Z452 65)⟩,⟨(R u84 Z1245 84),Z5071,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1966,Z5599,Z1966,Z1966⟩,⟨Z2769,Z6362,Z2769,Z2769⟩⟩,⟨⟨(R u80 Z710 80),Z3880,(R Z7697 u40 40),(R u80 Z710 80)⟩,⟨Z1386,Z5176,Z1386,Z1386⟩,⟨(R Z2214 u44 44),Z5708,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u113 Z2927 113),Z6564,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3325,(R Z6858 u40 40),(R u1 Z38 1)⟩,⟨(R u84 Z1028 84),Z4401,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u29 Z1564 29),Z5422,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z5906,Z2435,Z2435⟩⟩,⟨⟨Z281,Z3568,(R Z7120 u40 40),Z281⟩,⟨Z1155,Z4594,Z1155,Z1155⟩,⟨(R Z1842 u44 44),Z5525,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2614 113),(R Z6140 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3738,Z7489,(R Z509 u76 76)⟩,⟨Z1309,(R Z5107 u103 103),Z1309,Z1309⟩,⟨(R Z2000 u40 40),Z5621,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2785,Z6432,Z2785,Z2785⟩⟩,⟨⟨Z776,Z4143,Z7761,Z776⟩,⟨(R u12 Z1416 12),Z5222,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z5728 u103 103),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 Z2973 124),(R Z6616 u40 40),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3397,Z6911,(R u65 Z70 65)⟩,⟨(R u29 Z1056 29),Z4452,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1627 u16 16),Z5444,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2510 113),Z5992,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3602,Z7203,(R u8 Z307 8)⟩,⟨Z1184,Z4650,Z1184,Z1184⟩,⟨Z1860,Z5547,Z1860,Z1860⟩,⟨(R u124 Z2665 124),Z6190,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z559 u76 76),Z3795,(R Z7542 u40 40),(R Z559 u76 76)⟩,⟨Z1333,Z5129,Z1333,Z1333⟩,⟨(R u109 Z2116 109),Z5653,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6477,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4170,Z7844,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1473 29),Z5243,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R Z5764 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u63 Z3016 63),Z6719,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3458,Z6982,(R u65 Z118 65)⟩,⟨Z1111,Z4508,Z1111,Z1111⟩,⟨Z1723,Z5469,Z1723,Z1723⟩,⟨(R u49 Z2527 49),Z6036,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3649,(R Z7249 u40 40),(R u8 Z359 8)⟩,⟨Z1205,Z4694,Z1205,Z1205⟩,⟨(R Z1946 u40 40),Z5572,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2734,Z6254,Z2734,Z2734⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3848,Z7640,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1359,Z5151,Z1359,Z1359⟩,⟨(R Z2162 u44 44),Z5675,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2870,Z6521,Z2870,Z2870⟩⟩,⟨⟨Z929,Z4212,Z929,Z929⟩,⟨(R u93 Z1495 93),Z5263,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),Z5797,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6758,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R u63 Z3267 63) 64),Z6830,(R u65 Z25 65)⟩,⟨(R u84 Z1016 84),Z4334,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1530 93),Z5293,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2384 45),Z5843,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3531,Z7059,(R u65 Z227 65)⟩,⟨Z1141,Z4548,Z1141,Z1141⟩,⟨Z1811,Z5504,Z1811,Z1811⟩,⟨(R u49 Z2579 49),Z6108,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u12 Z471 12),Z3710,(R Z7345 u40 40),(R u12 Z471 12)⟩,⟨(R u29 Z1260 29),Z5091,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1971,Z5603,Z1971,Z1971⟩,⟨Z2773,(R Z6370 u40 40),Z2773,Z2773⟩⟩,⟨⟨Z724,Z3884,(R Z7708 u40 40),Z724⟩,⟨Z1401,Z5183,Z1401,Z1401⟩,⟨(R u108 Z2222 108),Z5712,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u113 Z2939 113),Z6580,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3333,Z6871,(R u1 Z42 1)⟩,⟨(R u84 Z1032 84),Z4408,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5427,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u80 Z2476 80),Z5960,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z292,Z3574,Z7125,Z292⟩,⟨Z1164,Z4603,Z1164,Z1164⟩,⟨Z1848,Z5530,Z1848,Z1848⟩,⟨Z2626,Z6156,Z2626,Z2626⟩⟩,⟨⟨(R u12 Z516 12),Z3759,Z7503,(R u12 Z516 12)⟩,⟨Z1316,Z5113,Z1316,Z1316⟩,⟨Z2068,(R Z5628 u103 103),Z2068,Z2068⟩,⟨(R u63 Z2796 63),Z6449,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u80 Z819 80),Z4150,(R Z7773 u40 40),(R u80 Z819 80)⟩,⟨Z1440,Z5228,Z1440,Z1440⟩,⟨(R u45 Z2298 45),Z5734,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z2983 124),Z6656,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3405,Z6915,(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),Z4464,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u80 Z1646 80),Z5452,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2514 113),(R Z5998 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z320,Z3616,Z7227,Z320⟩,⟨Z1191,Z4659,Z1191,Z1191⟩,⟨Z1867,Z5553,Z1867,Z1867⟩,⟨(R u124 Z2671 124),Z6200,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z563 u76 76),Z3808,(R Z7580 u40 40),(R Z563 u76 76)⟩,⟨Z1343,Z5134,Z1343,Z1343⟩,⟨Z2133,Z5658,Z2133,Z2133⟩,⟨(R u64 Z2842 64),Z6484,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z904 u20 20),Z4175,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5249,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2319 109),Z5772,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3028 124),Z6725,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3464,Z6989,(R u65 Z128 65)⟩,⟨Z1117,Z4520,Z1117,Z1117⟩,⟨Z1735,Z5476,Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z6057,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3654,Z7260,(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u8 Z1217 8),Z4702,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z1950 u40 40),Z5579,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2748,(R Z6264 u40 40),Z2748,Z2748⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3856,Z7646,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1368,Z5158,Z1368,Z1368⟩,⟨(R u108 Z2176 108),(R Z5682 u103 103),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2878,Z6528,Z2878,Z2878⟩⟩,⟨⟨Z954,(R Z4224 u103 103),Z954,Z954⟩,⟨(R u93 Z1499 93),Z5270,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2336 45),Z5803,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6769,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u64 (R u63 Z3274 63) 64),Z6837,(R u65 Z29 65)⟩,⟨(R u84 Z1020 84),Z4351,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u93 Z1534 93),Z5299,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5855,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z247,Z3539,Z7066,Z247⟩,⟨Z1145,Z4563,Z1145,Z1145⟩,⟨Z1815,Z5512,Z1815,Z1815⟩,⟨(R u49 Z2590 49),Z6124,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z478,Z3716,(R Z7354 u40 40),Z478⟩,⟨(R u93 Z1281 93),Z5096,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,Z5610,Z1975,Z1975⟩,⟨Z2777,Z6406,Z2777,Z2777⟩⟩,⟨⟨(R Z747 u16 16),Z4123,(R Z7733 u40 40),(R Z747 u16 16)⟩,⟨Z1407,Z5212,Z1407,Z1407⟩,⟨Z2235,Z5718,Z2235,Z2235⟩,⟨Z2953,Z6592,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3361,(R Z6893 u40 40),(R u65 Z62 65)⟩,⟨(R u84 Z1036 84),Z4426,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u93 Z1582 93),Z5433,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2495 49),Z5980,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3581,(R Z7147 u40 40),(R Z296 u72 72)⟩,⟨Z1170,(R Z4623 u103 103),Z1170,Z1170⟩,⟨(R u108 Z1852 108),Z5535,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6172,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z524,Z3763,Z7510,Z524⟩,⟨Z1322,Z5118,Z1322,Z1322⟩,⟨(R (R Z2079 u72 72) u103 103),Z5634,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u63 Z2805 63),Z6456,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4156,(R Z7804 u40 40),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u124 Z1446 124),Z5233,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2303 45),Z5741,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z2987 124),Z6676,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3434,(R Z6951 u40 40),(R u1 Z100 1)⟩,⟨Z1095,Z4476,Z1095,Z1095⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5457,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),Z6012,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3620,Z7232,(R Z347 u72 72)⟩,⟨Z1196,Z4668,Z1196,Z1196⟩,⟨(R u45 Z1880 45),(R Z5559 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2682 49),Z6220,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z573 12),Z3823,(R Z7610 u40 40),(R u12 Z573 12)⟩,⟨Z1350,Z5141,Z1350,Z1350⟩,⟨Z2153,(R Z5664 u103 103),Z2153,Z2153⟩,⟨(R u64 Z2849 64),Z6496,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u84 Z920 84),Z4184,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1487 93),Z5253,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),Z5779,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3035 124),(R Z6740 u40 40),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3489,(R Z7011 u40 40),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1121,Z4531,Z1121,Z1121⟩,⟨Z1759,(R Z5483 u103 103),Z1759,Z1759⟩,⟨(R u113 Z2551 113),Z6064,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3674,(R Z7267 u40 40),(R u1 Z408 1)⟩,⟨Z1229,Z4716,Z1229,Z1229⟩,⟨Z1956,Z5589,Z1956,Z1956⟩,⟨Z2754,Z6284,Z2754,Z2754⟩⟩,⟨⟨Z671,Z3868,(R Z7662 u40 40),Z671⟩,⟨Z1375,Z5163,Z1375,Z1375⟩,⟨Z2187,Z5689,Z2187,Z2187⟩,⟨(R Z2887 u128 128),(R Z6537 u40 40),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z960 u20 20),Z4235,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1503 29),Z5275,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),Z5812,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6798 u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3206 u128 128),Z6819,(R u1 Z18 1)⟩,⟨(R u84 Z970 84),Z4247,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u29 Z1508 29),Z5283,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),(R Z5826 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3498,Z7039,(R (R Z189 u72 72) u76 76)⟩,⟨Z1133,Z4536,Z1133,Z1133⟩,⟨Z1765,Z5490,Z1765,Z1765⟩,⟨(R u113 Z2556 113),Z6080,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3682,Z7285,(R u65 Z441 65)⟩,⟨(R u84 Z1238 84),Z5066,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1963,Z5594,Z1963,Z1963⟩,⟨Z2763,Z6356,Z2763,Z2763⟩⟩,⟨⟨Z696,Z3877,(R Z7689 u40 40),Z696⟩,⟨Z1383,Z5172,Z1383,Z1383⟩,⟨(R Z2211 u44 44),Z5698,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u49 Z2895 49),Z6554,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨Z35,Z3318,Z6850,Z35⟩,⟨(R u84 Z1025 84),Z4380,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u29 Z1555 29),Z5419,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2412 109),Z5886,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3563,(R Z7110 u40 40),(R u8 Z262 8)⟩,⟨Z1151,Z4572,Z1151,Z1151⟩,⟨Z1828,Z5521,Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z6134,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3733,(R Z7374 u40 40),(R Z506 u76 76)⟩,⟨(R u93 Z1299 93),Z5104,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1996,Z5618,Z1996,Z1996⟩,⟨Z2782,(R Z6418 u40 40),Z2782,Z2782⟩⟩,⟨⟨(R u80 Z757 80),Z4138,(R Z7745 u40 40),(R u80 Z757 80)⟩,⟨Z1412,Z5217,Z1412,Z1412⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z5725 u103 103),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R Z2968 u60 60),(R Z6610 u40 40),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3393,Z6907,(R u65 Z67 65)⟩,⟨(R u84 Z1041 84),Z4446,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1606,Z5439,Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z5988,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3593,(R Z7180 u40 40),(R u8 Z303 8)⟩,⟨Z1177,(R Z4642 u103 103),Z1177,Z1177⟩,⟨Z1857,(R Z5543 u103 103),Z1857,Z1857⟩,⟨(R u84 Z2661 84),Z6186,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z555,Z3774,(R Z7531 u40 40),Z555⟩,⟨Z1330,Z5125,Z1330,Z1330⟩,⟨(R u45 Z2084 45),Z5643,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2835 u127 127),Z6470,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4166,(R Z7810 u40 40),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5240,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5756,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z2999,Z6692,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3454,Z6973,(R u65 Z115 65)⟩,⟨Z1102,Z4496,Z1102,Z1102⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5464,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z6030,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3641,Z7242,(R Z352 u103 103)⟩,⟨Z1201,Z4687,Z1201,Z1201⟩,⟨Z1931,Z5567,Z1931,Z1931⟩,⟨(R u113 Z2719 113),Z6248,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z3842,Z7637,(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1356,Z5148,Z1356,Z1356⟩,⟨(R Z2159 u44 44),Z5670,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2863 u40 40),Z6516,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u84 Z925 84),Z4207,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1492 93),(R Z5260 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,(R Z5792 u103 103),Z2329,Z2329⟩,⟨(R u124 Z3082 124),Z6754,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R u63 Z3216 63) 64),Z6824,(R u65 Z22 65)⟩,⟨Z980,Z4326,Z980,Z980⟩,⟨(R u93 Z1527 93),(R Z5288 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2381,Z5838,Z2381,Z2381⟩⟩,⟨⟨Z218,Z3506,Z7055,Z218⟩,⟨Z1138,Z4545,Z1138,Z1138⟩,⟨Z1789,Z5497,Z1789,Z1789⟩,⟨(R u49 Z2576 49),Z6102,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z455,Z3688,(R Z7324 u40 40),Z455⟩,⟨(R Z1251 u72 72),Z5088,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1967,(R Z5600 u103 103),Z1967,Z1967⟩,⟨Z2770,Z6366,Z2770,Z2770⟩⟩,⟨⟨(R u80 Z711 80),Z3881,Z7701,(R u80 Z711 80)⟩,⟨Z1388,Z5178,Z1388,Z1388⟩,⟨(R u108 Z2217 108),(R Z5709 u103 103),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u113 Z2928 113),(R Z6569 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3326,(R Z6859 u40 40),(R u1 Z39 1)⟩,⟨(R u84 Z1029 84),Z4402,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u29 Z1565 29),(R Z5423 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z5942,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩⟩,⟨⟨Z282,Z3569,Z7122,Z282⟩,⟨Z1158,Z4595,Z1158,Z1158⟩,⟨(R (R Z1844 u40 40) u44 44),Z5526,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2615 113),Z6146,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3741,(R Z7493 u40 40),(R Z511 u76 76)⟩,⟨Z1310,Z5109,Z1310,Z1310⟩,⟨(R Z2001 u40 40),Z5623,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2786,Z6436,Z2786,Z2786⟩⟩,⟨⟨(R u80 Z806 80),Z4146,(R Z7770 u40 40),(R u80 Z806 80)⟩,⟨(R u12 Z1419 12),Z5225,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z5730 u103 103),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 Z2975 124),(R Z6620 u40 40),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3399,Z6912,(R u65 Z71 65)⟩,⟨(R u29 Z1057 29),Z4455,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u80 Z1638 80),Z5445,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2511 113),Z5994,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3613,(R Z7207 u40 40),(R u8 Z308 8)⟩,⟨Z1186,Z4651,Z1186,Z1186⟩,⟨(R u108 Z1861 108),Z5549,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2666,Z6192,Z2666,Z2666⟩⟩,⟨⟨(R Z560 u76 76),Z3797,(R Z7543 u40 40),(R Z560 u76 76)⟩,⟨Z1337,Z5131,Z1337,Z1337⟩,⟨(R u109 Z2121 109),Z5654,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6478,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z883,Z4171,Z7846,Z883⟩,⟨(R u29 Z1474 29),Z5245,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),(R Z5766 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u63 Z3017 63),Z6721,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3460,(R Z6984 u40 40),(R u65 Z125 65)⟩,⟨Z1112,Z4516,Z1112,Z1112⟩,⟨Z1729,Z5471,Z1729,Z1729⟩,⟨(R u49 Z2528 49),Z6040,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3651,Z7254,(R u8 Z365 8)⟩,⟨(R u8 Z1209 8),Z4695,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z1947 u40 40),Z5573,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2742,Z6256,Z2742,Z2742⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3849,Z7641,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1360,Z5152,Z1360,Z1360⟩,⟨(R u108 Z2165 108),Z5676,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2872,Z6522,Z2872,Z2872⟩⟩,⟨⟨Z934,Z4215,Z934,Z934⟩,⟨(R u93 Z1496 93),Z5264,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),Z5798,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6762,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 (R u63 Z3268 63) 64),(R Z6831 u40 40),(R u65 Z26 65)⟩,⟨(R u84 Z1017 84),Z4336,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1531 93),Z5294,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5845,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3533,(R Z7060 u40 40),(R u65 Z232 65)⟩,⟨Z1142,Z4556,Z1142,Z1142⟩,⟨(R Z1812 u103 103),Z5509,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2587 49),Z6114,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u12 Z472 12),Z3712,Z7347,(R u12 Z472 12)⟩,⟨(R u29 Z1261 29),Z5092,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1972,Z5604,Z1972,Z1972⟩,⟨Z2774,(R Z6372 u40 40),Z2774,Z2774⟩⟩,⟨⟨Z741,Z3885,(R Z7709 u40 40),Z741⟩,⟨Z1403,Z5185,Z1403,Z1403⟩,⟨(R u108 Z2223 108),Z5713,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2942,Z6584,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3335,Z6876,(R u1 Z43 1)⟩,⟨(R u84 Z1033 84),Z4414,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5429,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5964,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩⟩,⟨⟨Z293,Z3575,(R Z7129 u40 40),Z293⟩,⟨Z1166,Z4604,Z1166,Z1166⟩,⟨(R u108 Z1849 108),Z5532,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2628,Z6160,Z2628,Z2628⟩⟩,⟨⟨(R u12 Z518 12),Z3760,(R Z7504 u40 40),(R u12 Z518 12)⟩,⟨Z1317,Z5115,Z1317,Z1317⟩,⟨Z2070,(R Z5630 u103 103),Z2070,Z2070⟩,⟨Z2797,Z6450,Z2797,Z2797⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4151,(R Z7774 u40 40),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u84 Z1441 84),Z5229,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2299 45),Z5736,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2984 124),Z6660,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3410,Z6921,(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),Z4470,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u80 Z1649 80),Z5454,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2515 113),(R Z6000 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z326,Z3617,Z7228,Z326⟩,⟨Z1192,Z4660,Z1192,Z1192⟩,⟨Z1871,Z5554,Z1871,Z1871⟩,⟨(R u124 (R u84 Z2672 84) 124),(R Z6202 u40 40),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z564,Z3811,(R Z7589 u40 40),Z564⟩,⟨Z1347,Z5136,Z1347,Z1347⟩,⟨Z2136,Z5659,Z2136,Z2136⟩,⟨Z2844,Z6488,Z2844,Z2844⟩⟩,⟨⟨(R Z905 u20 20),Z4176,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1484 93),(R Z5250 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z5774,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3029 124),Z6736,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3465,(R Z6993 u40 40),(R u65 Z129 65)⟩,⟨Z1118,Z4526,Z1118,Z1118⟩,⟨Z1736,Z5477,Z1736,Z1736⟩,⟨(R u49 Z2532 49),Z6060,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3656,Z7261,(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u8 Z1221 8),Z4703,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1951,Z5582,Z1951,Z1951⟩,⟨Z2749,Z6272,Z2749,Z2749⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3857,(R Z7652 u40 40),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1369,Z5159,Z1369,Z1369⟩,⟨(R u108 Z2177 108),(R Z5683 u103 103),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2879,Z6533,Z2879,Z2879⟩⟩,⟨⟨(R Z957 u20 20),Z4226,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1500,Z5271,Z1500,Z1500⟩,⟨(R u45 Z2337 45),Z5805,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6770,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u64 Z3278 64),(R Z6840 u40 40),(R u65 Z30 65)⟩,⟨(R u84 Z1021 84),Z4352,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u93 Z1535 93),Z5301,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),Z5858,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z250 8),Z3540,Z7083,(R u8 Z250 8)⟩,⟨Z1146,Z4566,Z1146,Z1146⟩,⟨(R Z1817 u103 103),(R Z5513 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2591 49),Z6126,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z491,Z3718,Z7356,Z491⟩,⟨(R u93 Z1286 93),Z5097,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,Z5611,Z1976,Z1976⟩,⟨Z2778,Z6408,Z2778,Z2778⟩⟩,⟨⟨(R Z748 u16 16),Z4130,Z7735,(R Z748 u16 16)⟩,⟨Z1408,Z5213,Z1408,Z1408⟩,⟨Z2241,Z5719,Z2241,Z2241⟩,⟨Z2956,Z6596,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3363,Z6901,(R u65 Z63 65)⟩,⟨(R u84 Z1037 84),Z4427,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u93 Z1590 93),Z5434,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),Z5981,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3582,(R Z7148 u40 40),(R Z297 u72 72)⟩,⟨Z1172,(R Z4627 u103 103),Z1172,Z1172⟩,⟨(R u108 Z1853 108),Z5536,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6180,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z528,Z3764,(R Z7514 u40 40),Z528⟩,⟨Z1323,Z5120,Z1323,Z1323⟩,⟨(R (R Z2080 u72 72) u103 103),Z5636,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u63 Z2807 63),Z6458,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4159 u103 103),(R Z7805 u40 40),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5235,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2305 45),Z5743,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z2988 124),Z6680,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3437,Z6960,(R u1 Z101 1)⟩,⟨Z1096,Z4490,Z1096,Z1096⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5458,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),Z6016,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3632,Z7235,(R (R Z348 u72 72) u103 103)⟩,⟨Z1197,Z4675,Z1197,Z1197⟩,⟨(R u109 Z1905 109),(R Z5560 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2705 u61 61),Z6224,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u12 Z579 12),Z3826,Z7625,(R u12 Z579 12)⟩,⟨Z1351,Z5142,Z1351,Z1351⟩,⟨Z2154,Z5665,Z2154,Z2154⟩,⟨(R u64 Z2851 64),Z6500,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u84 Z921 84),Z4195,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1488 93),Z5254,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),Z5781,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3045,Z6742,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3491,(R Z7012 u40 40),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1124,Z4532,Z1124,Z1124⟩,⟨Z1760,(R Z5484 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2552 113),Z6068,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3675,(R Z7268 u40 40),(R u1 Z415 1)⟩,⟨Z1231,Z5058,Z1231,Z1231⟩,⟨Z1957,(R Z5590 u103 103),Z1957,Z1957⟩,⟨Z2755,Z6288,Z2755,Z2755⟩⟩,⟨⟨(R Z692 u16 16),Z3873,(R Z7663 u40 40),(R Z692 u16 16)⟩,⟨Z1376,(R Z5166 u103 103),Z1376,Z1376⟩,⟨Z2189,Z5691,Z2189,Z2189⟩,⟨(R Z2888 u128 128),(R Z6538 u40 40),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z962,Z4236,Z962,Z962⟩,⟨(R u29 Z1504 29),Z5278,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),(R Z5817 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,Z6807,Z3158,Z3158⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42520 ok42520)
