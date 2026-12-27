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
private def s31738 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473717) (lf 8560118002699601379364) (lf 57349)) (node (lf 12416589989) (lf 1008923977362178134) (lf 12416589989) (lf 12416589989)) (node (lf 12953575609) (lf 9298167918430513791028) (lf 12953575609) (lf 12953575609)) (node (lf 15638241445) (lf 1130531061630828592) (lf 15638241445) (lf 15638241445))) (node (node (lf 598025) (lf 3277173) (lf 598025) (lf 598025)) (node (lf 61026049810471) (lf 1008892084881047580) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302231115) (lf 8855392028460266979400) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873101) (lf 8559919828922833928200) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14161436819) (lf 963857187447791646) (lf 14161436819) (lf 14161436819)) (node (lf 64325255864341) (lf 8855446048566051340318) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443416773) (lf 1044920334828765192) (lf 16443416773) (lf 16443416773)) (node (lf 16577896691) (lf 8781316788803793485836) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671546511) (lf 918839888039215168) (lf 10671546511) (lf 10671546511)) (node (lf 1581241) (lf 7896071250339426730030) (lf 1581241) (lf 1581241)) (node (lf 6241755165) (lf 828747553519894548) (lf 6241755165) (lf 6241755165)) (node (lf 1024097) (lf 8560027921910960783380) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1335443) (lf 3440961) (lf 8560118009296671146032) (lf 1335443)) (node (lf 1400875) (lf 8264852999531353325596) (lf 1400875) (lf 1400875)) (node (lf 55531042086981) (lf 9298077847537477845046) (lf 55531042086981) (lf 55531042086981)) (node (lf 6912794663) (lf 1062950677531951160) (lf 6912794663) (lf 6912794663))) (node (node (lf 5167620109) (lf 3359103) (lf 5167620109) (lf 5167620109)) (node (lf 8781505959783715651750) (lf 8855211861385427648542) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886822541) (lf 8265105227498765598796) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 7231799291609604079624) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3691241495) (lf 954857689941966892) (lf 3691241495) (lf 3691241495)) (node (lf 6936804533563976614036) (lf 7527091331768779194412) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967038103) (lf 1130500272888872972) (lf 14967038103) (lf 14967038103)) (node (lf 16443662549) (lf 8560081960708442816524) (lf 16443662549) (lf 16443662549))) (node (node (lf 319523) (lf 1080971125838446656) (lf 319523) (lf 319523)) (node (lf 1466539) (lf 1080959575597367342) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 1130500273559961622) (lf 6376054815) (lf 6376054815)) (node (lf 3482023) (lf 9076680871163843870740) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 8707908139066776682552) (lf 13221568645)) (node (lf 59926672416781) (lf 6715425576528734748700) (lf 59926672416781) (lf 59926672416781)) (node (lf 98531217821735768159698950) (lf 7822320312737077985344) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621353597059760200) (lf 1071964473856475204) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3154239499) (lf 918820090991370268) (lf 3154239499) (lf 3154239499)) (node (lf 106114751783085) (lf 7527091324072197799966) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510207053) (lf 8855446078252865290324) (lf 6510207053) (lf 6510207053)) (node (lf 1080995317913796782) (lf 8560117987306438590472) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3825393685) (lf 1008913530592428078) (lf 3825393685) (lf 3825393685)) (node (lf 93694038668630720082395158) (lf 7822338316140471222316) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123159665344712) (lf 1130484879860072462) (lf 123159665344712) (lf 123159665344712)) (node (lf 16577880279) (lf 7305586271203111387150) (lf 16577880279) (lf 16577880279))) (node (node (lf 12148056197) (lf 1080973874818842696) (lf 12148056197) (lf 12148056197)) (node (lf 8389107741) (lf 8855256909476329340980) (lf 8389107741) (lf 8389107741)) (node (lf 876611) (lf 792723704772952100) (lf 876611) (lf 876611)) (node (lf 3490077) (lf 9076536757075279380502) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617434119) (lf 3162467) (lf 8781713156148537688168) (lf 2617434119)) (node (lf 130303739076749) (lf 7822284264148849655836) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047028805) (lf 8265105220901695832128) (lf 7047028805) (lf 7047028805)) (node (lf 15906726091) (lf 1062977065811017832) (lf 15906726091) (lf 15906726091))) (node (node (lf 122893) (lf 1135014318951071772) (lf 122893) (lf 122893)) (node (lf 12282405043) (lf 9298059819944828796958) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 698140414741495816) (lf 5839167571) (lf 5839167571)) (node (lf 925801) (lf 9003056017858387312648) (lf 925801) (lf 925801))) (node (node (lf 10478020865789331144716) (lf 1080962874132160564) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9076653868811560468630) (lf 9298239971626505338924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 1044920335231418382) (lf 1826971) (lf 1826971)) (node (lf 2072827) (lf 9002839848374808018958) (lf 2072827) (lf 2072827))) (node (node (lf 12282290311) (lf 117653516173379) (lf 12282290311) (lf 12282290311)) (node (lf 4228309039) (lf 7896125296833490157620) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 1130531060959739942) (lf 1990819) (lf 1990819)) (node (lf 3260711) (lf 9076861016248450646038) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 8707755005684329529380) (lf 1106053)) (node (lf 15637880997) (lf 1135024766928781398) (lf 15637880997) (lf 15637880997)) (node (lf 12953526449) (lf 7822284278442500816950) (lf 12953526449) (lf 12953526449)) (node (lf 16443547845) (lf 1130534360165761072) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3277175) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169894) (lf 8265096193911231774748) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679437) (lf 9298122893429356281928) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 7305550239107557474312) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3556941829) (lf 1134996726899245086) (lf 3556941829) (lf 3556941829)) (node (lf 93091568025198314593337364) (lf 7895990184446622285868) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 1071941932593037320) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880243) (lf 7231799293808627335180) (lf 16577880243) (lf 16577880243))) (node (node (lf 14966579343) (lf 107215269249088) (lf 14966579343) (lf 14966579343)) (node (lf 516139) (lf 900815588220796974) (lf 516139) (lf 516139)) (node (lf 15101304989) (lf 1130511268542185492) (lf 15101304989) (lf 15101304989)) (node (lf 794689) (lf 6789194534027151147028) (lf 794689) (lf 794689)))) (node (node (node (lf 872488965) (lf 3260741) (lf 9076626843361478115376) (lf 872488965)) (node (lf 11611234443) (lf 7084324429206577840156) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115941660810297348) (lf 1135007169977630774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 1098979474550980664) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093899) (lf 3473791) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959233624260750) (lf 783713201815928862) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062970472097464460) (lf 9298167931624653324364) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 9076473698983914684424) (lf 1957999) (lf 1957999))) (node (node (lf 100615985488019) (lf 1008913530458210348) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857884217955877012) (lf 9297978762848117375020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 882782497342185484) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549813) (lf 8707754992490189996044) (lf 16980549813) (lf 16980549813))) (node (node (lf 1400995) (lf 918844288233209928) (lf 1400995) (lf 1400995)) (node (lf 2056363) (lf 8265105211006091182126) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 891797948437413910) (lf 15101321431) (lf 15101321431)) (node (lf 3408145) (lf 9002902902068126203924) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 9002902928456405270596) (lf 11074183301)) (node (lf 90673421238059478307651620) (lf 7896017197248293535772) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035945575462789314) (lf 9298059838636526469184) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16175145191) (lf 1130538759554515012) (lf 16175145191) (lf 16175145191))) (node (node (lf 5301985295) (lf 954852741669879836) (lf 5301985295) (lf 5301985295)) (node (lf 132504104607919) (lf 9297978755151535980574) (lf 132504104607919) (lf 132504104607919)) (node (lf 7583948873) (lf 9298167937122211463254) (lf 7583948873) (lf 7583948873)) (node (lf 1974385) (lf 8560172030501967134728) (lf 1974385) (lf 1974385))) (node (node (lf 153935386165268) (lf 1135014320159031342) (lf 153935386165268) (lf 153935386165268)) (node (lf 93696104730989123407757334) (lf 9298077842039919706156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761883) (lf 738675560569667598) (lf 761883) (lf 761883)) (node (lf 16577650871) (lf 6125057700878335901710) (lf 16577650871) (lf 16577650871))) (node (node (lf 125906229502117) (lf 112163272900684) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980123837) (lf 7822284277342989189172) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 882795697320525860) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 7305703369191469744150) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3178857) (lf 10134560903) (lf 10134560903)) (node (lf 8707655931444491223180) (lf 7822320292945868685340) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490512069) (lf 9298167925027583557696) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023324234301610) (lf 1130538761970434152) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3288440841) (lf 819744752982736926) (lf 3288440841) (lf 3288440841)) (node (lf 16308953267) (lf 8265060166213724373022) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 1130494775062216712) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107241) (lf 6051171644292049518604) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85837127663780156267462668) (lf 878307492667850806) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362543159) (lf 7527082325669036064814) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 1130534357884059662) (lf 2056395) (lf 2056395)) (node (lf 8389566573) (lf 9076842997451894620174) (lf 8389566573) (lf 8389566573))) (node (node (lf 127005875364007) (lf 131954482479182) (lf 127005875364007) (lf 127005875364007)) (node (lf 516143) (lf 963869282075787316) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 1130534359494672422) (lf 7852597349) (lf 7852597349)) (node (lf 3391789) (lf 7305658340891777351716) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 9076843009546522525732) (lf 1597573)) (node (lf 15637815433) (lf 1080987068958376032) (lf 15637815433) (lf 15637815433)) (node (lf 614467) (lf 900819986267308086) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 1107982275759226928) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510375) (lf 8855401011470265925660) (lf 97318524510375) (lf 97318524510375)) (node (lf 7315496973) (lf 963882476215320652) (lf 7315496973) (lf 7315496973)) (node (lf 139104396091597) (lf 6789068426640514777096) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 99516339626117) (lf 878297596391964716) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 7379508371979579588652) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104422856248672326) (lf 1107970729612066824) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727329415221) (lf 6789140486433576091660) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15101075615) (lf 963875879145463872) (lf 15101075615) (lf 15101075615)) (node (lf 1548467) (lf 9298059828740921819182) (lf 1548467) (lf 1548467)) (node (lf 14832738461) (lf 1130533258775068692) (lf 14832738461) (lf 14832738461)) (node (lf 3187075) (lf 9002803822876323872788) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 8707908134668730171440) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 7895981168451274506268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412634141899923931268) (lf 8265105215404137693238) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 891820483057057819) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552966797) (lf 774708756574732316) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695688749) (lf 9297942726354516951070) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449731147) (lf 1135023662652096590) (lf 7449731147) (lf 7449731147)) (node (lf 7449960495) (lf 7305658325498614562824) (lf 7449960495) (lf 7449960495))) (node (node (lf 118209782210711) (lf 900815593925050414) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424767508531) (lf 7896071249239915102252) (lf 65424767508531) (lf 65424767508531)) (node (lf 1761493) (lf 1130512367516958732) (lf 1761493) (lf 1761493)) (node (lf 139104664330421) (lf 6051198666989325418510) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 55528894341157) (lf 954873077803057219) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575925) (lf 9298167915131978907694) (lf 4362575925) (lf 4362575925)) (node (lf 1843423) (lf 1062934734277804054) (lf 1843423) (lf 1843423)) (node (lf 3375385) (lf 9076861015148939018260) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3359067) (lf 9003056050843736145988) (lf 1105927)) (node (lf 90673421238059478307602444) (lf 7379517370382741323804) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1035945575395639430) (lf 8265060184905422045248) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175145189) (lf 1062958370958917659) (lf 16175145189) (lf 16175145189))) (node (node (lf 783713206178758790) (lf 1008892084880695324) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16174817457) (lf 8855301933377975222302) (lf 16174817457) (lf 16174817457)) (node (lf 630857) (lf 137998641618964) (lf 630857) (lf 630857)) (node (lf 62129856913457) (lf 9076680864566774104072) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 253979) (lf 918833285130903604) (lf 253979) (lf 253979)) (node (lf 100617327796375) (lf 7896161321232462676012) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287955020955674) (lf 1130500273023090702) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 16577896633) (lf 7305649321597894688782) (lf 16577896633) (lf 16577896633))) (node (node (lf 30239724199943) (lf 963882476215304259) (lf 30239724199943) (lf 30239724199943)) (node (lf 12684992669) (lf 7527172400960118521908) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 792724804284579878) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 8560117995003019984918) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 9298059818845317169180) (lf 1433647) (lf 1433647)) (node (lf 13490512009) (lf 8265060189303468556360) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930637) (lf 1130537662861443182) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1225005487863463944) (lf 900806791725080606) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 31339638579237) (lf 1008893184392675358) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995510293) (lf 828747552714588168) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507124990184) (lf 6051198665889813790732) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12684861581) (lf 963877534855512118) (lf 12684861581) (lf 12684861581)) (node (lf 12416639157) (lf 7084369475098456277038) (lf 12416639157) (lf 12416639157)) (node (lf 6510321749) (lf 1130485979774369812) (lf 6510321749) (lf 6510321749)) (node (lf 1139548161054703804) (lf 7231799298206673846292) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11208532105) (lf 963886879429279828) (lf 11208532105) (lf 11208532105)) (node (lf 12953575583) (lf 7896161325630509187124) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 828759098861748272) (lf 7315693637) (lf 7315693637)) (node (lf 3408175) (lf 7305703376888051138596) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 9076689888258703278118) (lf 1597575)) (node (lf 1044931881714614408) (lf 1135039058432458864) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1663171) (lf 8855337975369133785142) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 1130512370469748792) (lf 7449927751) (lf 7449927751))) (node (node (lf 3020005387) (lf 3441021) (lf 3020005387) (lf 3020005387)) (node (lf 131403384971431) (lf 7527046288075924013086) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713566560397) (lf 7896161338824648720460) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 8781316786604770230280) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954862087519248530) (lf 918828887084392492) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 134702591025301) (lf 8264952087519248678956) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104422856248573974) (lf 738675560435449868) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13724936101522781798452) (lf 6789149493632830849036) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 123158188507292) (lf 1008911876090257472) (lf 123158188507292) (lf 123158188507292)) (node (lf 1564851) (lf 8855355985369596788782) (lf 1564851) (lf 1564851)) (node (lf 794719) (lf 738675561106538518) (lf 794719) (lf 794719)) (node (lf 3318163) (lf 8707691946493453205524) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3375437) (lf 8560172056890246201400) (lf 4630814725)) (node (lf 24741897609229) (lf 7084333436405832597532) (lf 24741897609229) (lf 24741897609229)) (node (lf 47834058006599) (lf 9298167919530025418806) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 1130531062973005892) (lf 1908841) (lf 1908841))) (node (node (lf 918828892453707914) (lf 864780749122306076) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7583703085) (lf 8264952079822667284510) (lf 7583703085) (lf 7583703085)) (node (lf 7449731087) (lf 1080987063388209230) (lf 7449731087) (lf 7449731087)) (node (lf 132507192090799) (lf 8707655911099364409352) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963870385950048390) (lf 95668451000366) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 30239992635415) (lf 7822320301741961707564) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101239497) (lf 1130534357749841932) (lf 15101239497) (lf 15101239497)) (node (lf 7986798679) (lf 6051207674188580175886) (lf 7986798679) (lf 7986798679))) (node (node (lf 88255274414894044026257412) (lf 1008916274136809507) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094074909) (lf 7527091336166825705524) (lf 4094074909) (lf 4094074909)) (node (lf 876647) (lf 1107970730551590934) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 6789140491931134230550) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 9003056051943247773766) (lf 4764803079)) (node (lf 130304007577765) (lf 8264961085922410414108) (lf 130304007577765) (lf 130304007577765)) (node (lf 40136939708425) (lf 1008911876090347584) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145161) (lf 1130534361642156102) (lf 16175145161) (lf 16175145161))) (node (node (lf 95668115988614) (lf 1080953531236483100) (lf 95668115988614) (lf 95668115988614)) (node (lf 3557187603) (lf 7822320294045380313118) (lf 3557187603) (lf 3557187603)) (node (lf 794697) (lf 698136016694919176) (lf 794697) (lf 794697)) (node (lf 7584194665) (lf 9002902895471056437256) (lf 7584194665) (lf 7584194665))) (node (node (lf 1302683) (lf 1008905279020367907) (lf 1302683) (lf 1302683)) (node (lf 9076653869361651925158) (lf 8855401020266358947884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 882790748645785614) (lf 2056413) (lf 2056413)) (node (lf 16443580601) (lf 9076536752677232869390) (lf 16443580601) (lf 16443580601))) (node (node (lf 10847144912192639614982) (lf 1080976071694614604) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362592311) (lf 8265042163909842763828) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 882796796832153638) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 8560172038198548529174) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 26941189316623) (lf 8265060165114212745244) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595131529) (lf 1008916274136858696) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 6493884492663606050824) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013707411) (lf 86866653634590) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 8855392005370522796062) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262509879316) (lf 1130511267736879112) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507124957360) (lf 7231790286609372577804) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10551816850382935736334) (lf 1080971125167358006) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1515703) (lf 8855256906177794457646) (lf 1515703) (lf 1515703)) (node (lf 6241820749) (lf 792714901499109396) (lf 6241820749) (lf 6241820749)) (node (lf 974959) (lf 9076473705580984451092) (lf 974959) (lf 974959))) (node (node (lf 15637815463) (lf 1080980466318344259) (lf 15637815463) (lf 15637815463)) (node (lf 864796144030826654) (lf 8265105214304626065460) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778560549) (lf 1130511270421233712) (lf 6778560549) (lf 6778560549)) (node (lf 3244337) (lf 9002803831672416895012) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286725) (lf 3506485) (lf 7305793448880598712356) (lf 286725)) (node (lf 11879620745) (lf 1080981565829988419) (lf 11879620745) (lf 11879620745)) (node (lf 12953575601) (lf 9298239976024551850036) (lf 12953575601) (lf 12953575601)) (node (lf 16443613413) (lf 1062946279485440048) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490004103) (lf 3309941) (lf 13490004103) (lf 13490004103)) (node (lf 61027123585063) (lf 1080949679992717340) (lf 61027123585063) (lf 61027123585063)) (node (lf 15772262603) (lf 9298113886230101524552) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 5534662808028219293704) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1220629) (lf 1008893184392585246) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 9298167906335885885470) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295802005) (lf 1130531058946473992) (lf 14295802005) (lf 14295802005)) (node (lf 16443662547) (lf 9002677717688710758412) (lf 16443662547) (lf 16443662547))) (node (node (lf 12819095703) (lf 918839882200670272) (lf 12819095703) (lf 12819095703)) (node (lf 499763) (lf 8265006131814288850990) (lf 499763) (lf 499763)) (node (lf 8389369885) (lf 1130504671472320532) (lf 8389369885) (lf 8389369885)) (node (lf 1024065) (lf 7305658332095684329492) (lf 1024065) (lf 1024065)))) (node (node (node (lf 1597587) (lf 3547567) (lf 8707691961886615994416) (lf 1597587)) (node (lf 3154485291) (lf 6420241642551826022428) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115943860034904130) (lf 963870381587415094) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040927463) (lf 1130533261190987832) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167751181) (lf 3383707) (lf 5167751181) (lf 5167751181)) (node (lf 8781442908838841073806) (lf 9297933719155262193694) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062970472097464516) (lf 8855401037858544992332) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007368015970476) (lf 7305586267904576503816) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5838725143) (lf 954857684640227372) (lf 5838725143) (lf 5838725143)) (node (lf 9002857885867424759972) (lf 819749695416352812) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577650887) (lf 828739301008433164) (lf 16577650887) (lf 16577650887)) (node (lf 16443662517) (lf 7231952416195958210572) (lf 16443662517) (lf 16443662517))) (node (node (lf 417827) (lf 1135012670153392192) (lf 417827) (lf 417827)) (node (lf 1466523) (lf 1135002771931119662) (lf 1466523) (lf 1466523)) (node (lf 778319) (lf 828747553654112278) (lf 778319) (lf 778319)) (node (lf 3514795) (lf 8560181044298291658772) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 9076861034940148318264) (lf 10000375941)) (node (lf 33538124849165) (lf 7084360458003596869660) (lf 33538124849165) (lf 33538124849165)) (node (lf 127008023060679) (lf 7896107289032050409536) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621357445551800392) (lf 1130534361507938372) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 3154239495) (lf 918841536836894748) (lf 3154239495) (lf 3154239495)) (node (lf 132503030849709) (lf 819741998834958366) (lf 132503030849709) (lf 132503030849709)) (node (lf 7583948877) (lf 9298167936022699835476) (lf 7583948877) (lf 7583948877)) (node (lf 131957436268718) (lf 8707691939896383438856) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 3825393673) (lf 1080971124630487086) (lf 3825393673) (lf 3825393673)) (node (lf 93696104730989123407855654) (lf 7896125292435443646508) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778333) (lf 698140415144149006) (lf 778333) (lf 778333)) (node (lf 16577880247) (lf 8559964868217642598414) (lf 16577880247) (lf 16577880247))) (node (node (lf 15369412773) (lf 1135017065582231619) (lf 15369412773) (lf 15369412773)) (node (lf 12953559221) (lf 7379562419573154644020) (lf 12953559221) (lf 12953559221)) (node (lf 942147) (lf 1130500274499485732) (lf 942147) (lf 942147)) (node (lf 3522845) (lf 7305658333195195957270) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764917767) (lf 3195235) (lf 9076861061328427384936) (lf 4764917767)) (node (lf 130304812884109) (lf 8265006121918684200988) (lf 130304812884109) (lf 130304812884109)) (node (lf 4899512329) (lf 8855401031261475225664) (lf 4899512329) (lf 4899512329)) (node (lf 15906726059) (lf 1130533264412213352) (lf 15906726059) (lf 15906726059))) (node (node (lf 3288457225) (lf 774708756708950046) (lf 3288457225) (lf 3288457225)) (node (lf 12148170899) (lf 918821190637289502) (lf 12148170899) (lf 12148170899)) (node (lf 7718232147) (lf 1130485978969063432) (lf 7718232147) (lf 7718232147)) (node (lf 7584161841) (lf 9076842994153359736840) (lf 7584161841) (lf 7584161841))) (node (node (lf 10478164980977407000588) (lf 1135006073083625524) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1515577) (lf 6715425586424339398702) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 1130531059349127182) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 7305793436785970806798) (lf 2056435) (lf 2056435))) (node (node (lf 15503646887) (lf 117660831105102) (lf 15503646887) (lf 15503646887)) (node (lf 4228309023) (lf 8265060178308352278580) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 1062940781927301158) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 6494001601647080685604) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 8707908128071660404772) (lf 1138821)) (node (lf 15637717129) (lf 1080987063388209187) (lf 15637717129) (lf 15637717129)) (node (lf 869299194305118384) (lf 8265006136212335362102) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547813) (lf 1098975073886666779) (lf 16443547813) (lf 16443547813))) (node (node (lf 80396297311661228071944203) (lf 3342711) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 91277957943850287122169870) (lf 8855392004271011168284) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5167996997) (lf 8855446071655795523656) (lf 5167996997) (lf 5167996997)) (node (lf 139104396091621) (lf 5534689829625983565832) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5704687637) (lf 1134993975838007326) (lf 5704687637) (lf 5704687637)) (node (lf 93091568007182266614972436) (lf 8264925065921484406828) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1761367) (lf 1130534357481406472) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 7305586270103599759372) (lf 16309182643) (lf 16309182643))) (node (node (lf 8191210140077751713934) (lf 954868685058244672) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 417835) (lf 7896107279136445759534) (lf 417835) (lf 417835)) (node (lf 16980353237) (lf 891797948303196180) (lf 16980353237) (lf 16980353237)) (node (lf 8389533761) (lf 7231916391796985692180) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 7305793455477668479024) (lf 1409359877)) (node (lf 15772000427) (lf 7379472334386467536924) (lf 15772000427) (lf 15772000427)) (node (lf 97926681115943859833552900) (lf 8265096208204882935862) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 1130537659237564472) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049477) (lf 3506559) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 7895990176750040891422) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 9298239989218691383372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 6493992579054663139336) (lf 7584211023) (lf 7584211023))) (node (node (lf 118208171532435) (lf 1135001675037114412) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424645268) (lf 7379562415175108132908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 882790748511567884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547861) (lf 8707908114877520871436) (lf 16443547861) (lf 16443547861))) (node (node (lf 1466531) (lf 109962102161480) (lf 1466531) (lf 1466531)) (node (lf 2056347) (lf 8855401021365870575662) (lf 2056347) (lf 2056347)) (node (lf 15101321375) (lf 1130512368188047382) (lf 15101321375) (lf 15101321375)) (node (lf 3457297) (lf 9076689878363098628116) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 9076689904751377694788) (lf 13221666949)) (node (lf 90673421184014633310388236) (lf 8264952078723155656732) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 963880284776317062) (lf 918839882334961728) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257865) (lf 1044943972181000219) (lf 15638257865) (lf 15638257865))) (node (node (lf 43433863667727) (lf 954848888547205148) (lf 43433863667727) (lf 43433863667727)) (node (lf 12953460909) (lf 7379562407478526738462) (lf 12953460909) (lf 12953460909)) (node (lf 647241) (lf 9298239994716249522262) (lf 647241) (lf 647241)) (node (lf 62129856946281) (lf 8707745983091911983112) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 153935386165256) (lf 819754099167117364) (lf 153935386165256) (lf 153935386165256)) (node (lf 93696104730988573316399126) (lf 963864884029276204) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778323) (lf 747682759824424974) (lf 778323) (lf 778323)) (node (lf 1112522164304265398) (lf 6493992582353198022670) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 125906229436549) (lf 954875282128011340) (lf 125906229436549) (lf 125906229436549)) (node (lf 12685058221) (lf 8265006135112823734324) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 1130512369127571492) (lf 1990885) (lf 1990885)) (node (lf 3473695) (lf 8560081966206000955414) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 11208302727) (lf 11208302727)) (node (lf 8707709976289488486540) (lf 7896107269240841109532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147973) (lf 9298239982621621616704) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 1071986464089030764) (lf 1941613) (lf 1941613))) (node (node (lf 106505) (lf 864780749256523806) (lf 106505) (lf 106505)) (node (lf 16308920467) (lf 8855355976573503766558) (lf 16308920467) (lf 16308920467)) (node (lf 8929188018558074372242) (lf 792708304429342728) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107185) (lf 6493893502061884063756) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10537312397) (lf 900819991971561526) (lf 10537312397) (lf 10537312397)) (node (lf 4362543157) (lf 8264952088618760306734) (lf 4362543157) (lf 4362543157)) (node (lf 1663131) (lf 1107970730014720014) (lf 1663131) (lf 1663131)) (node (lf 8389501021) (lf 9076861011850404134926) (lf 8389501021) (lf 8389501021))) (node (node (lf 8486322024707295297670) (lf 138549404860494) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 516127) (lf 1008905279020580916) (lf 516127) (lf 516127)) (node (lf 7047258181) (lf 1130537658029604902) (lf 7047258181) (lf 7047258181)) (node (lf 3457325) (lf 8560036937906308562980) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 9076861023945032040484) (lf 1138823)) (node (lf 15637880969) (lf 1135030262339436640) (lf 15637880969) (lf 15637880969)) (node (lf 680003) (lf 7822320307239519846454) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 1130538758212337712) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624500363) (lf 3375485) (lf 13624500363) (lf 13624500363)) (node (lf 97318524477583) (lf 8855446047466539712540) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551661581) (lf 1008918473160114252) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091565) (lf 7231790284410349322248) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117110136348821) (lf 810742501865848876) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322573461) (lf 7527082324569524437036) (lf 134702322573461) (lf 134702322573461)) (node (lf 12617996332616565440534) (lf 1130538755527983112) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727329169461) (lf 7231862344203410636812) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15101075613) (lf 963877535526600768) (lf 15101075613) (lf 15101075613)) (node (lf 1548459) (lf 7822338317239982850094) (lf 1548459) (lf 1548459)) (node (lf 16980353181) (lf 1130534358286712852) (lf 16980353181) (lf 16980353181)) (node (lf 3195139) (lf 7231952420594004721684) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 9076843016143592292400) (lf 4630618117)) (node (lf 1417261) (lf 8264916049926136627228) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 8855401025763917086774) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 891820488761327684) (lf 16577781927) (lf 16577781927))) (node (node (lf 774704907278172292) (lf 878296495806578716) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362477615) (lf 7379508364282998194206) (lf 4362477615) (lf 4362477615)) (node (lf 6375989319) (lf 1008923970718318670) (lf 6375989319) (lf 6375989319)) (node (lf 61030076637231) (lf 6789194527430081380360) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 819742003734659206) (lf 900827139535339566) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 31339772698647) (lf 8265006130714777223212) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101255881) (lf 1044920335097200652) (lf 15101255881) (lf 15101255881)) (node (lf 9298262528114529304756) (lf 7305577264003856629774) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10773348927599370608674) (lf 954873085252239432) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362575917) (lf 9298239972726016966702) (lf 4362575917) (lf 4362575917)) (node (lf 1843421) (lf 1130533258909286422) (lf 1843421) (lf 1843421)) (node (lf 3408153) (lf 9003083046053221351444) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 9076843027138708570180) (lf 1006706695)) (node (lf 97318390292621) (lf 7527091322972686172188) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 8855355995265201438784) (lf 1646665) (lf 1646665)) (node (lf 1908965) (lf 1062958374113345606) (lf 1908965) (lf 1908965))) (node (node (lf 86871016292486) (lf 1008895937198424092) (lf 86871016292486) (lf 86871016292486)) (node (lf 1080969475564880044) (lf 9298023791147809767454) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 794701) (lf 138005084799003) (lf 794701) (lf 794701)) (node (lf 925807) (lf 8560181037701221892104) (lf 925807) (lf 925807))) (node (node (lf 221203) (lf 954862087988478004) (lf 221203) (lf 221203)) (node (lf 105015642742935) (lf 8265096202707324796972) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827037) (lf 828747553117241358) (lf 1827037) (lf 1827037)) (node (lf 2023657) (lf 8560027918612425900046) (lf 2023657) (lf 2023657))) (node (node (lf 10846928735012479320070) (lf 1008918477656555596) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16980091053) (lf 900818886755680308) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 1130500274633703462) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 8707691947592964833302) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 13355835527) (lf 13355835527)) (node (lf 26941189349415) (lf 918820091125661724) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595147913) (lf 8855355999663247949896) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930605) (lf 1130538762775740532) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1204243) (lf 900827138461597726) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 1080950779504345118) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 1130504670667014152) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587504) (lf 6124985642184786214924) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14832345229) (lf 1008906383028650038) (lf 14832345229) (lf 14832345229)) (node (lf 12416639157) (lf 7379517380278345973806) (lf 12416639157) (lf 12416639157)) (node (lf 6510321741) (lf 1130493676355878932) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054572732) (lf 7305586274501646270484) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15637733541) (lf 963886874261880899) (lf 15637733541) (lf 15637733541)) (node (lf 12819292335) (lf 8265096207105371308084) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 1130504673351368752) (lf 7315693605) (lf 7315693605)) (node (lf 3440943) (lf 8560081973902582349860) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 8707908129171172032550) (lf 1204363)) (node (lf 1044936279761125512) (lf 1135039055815114819) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1728707) (lf 9298059833138968330294) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 1044936275599491099) (lf 7449927719) (lf 7449927719))) (node (node (lf 5167489035) (lf 3473789) (lf 5167489035) (lf 5167489035)) (node (lf 131404458746023) (lf 774706002561171486) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871693) (lf 8265096220299510841420) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 9076464691784659927048) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 954862087049461892) (lf 918841537910636588) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103915996881045) (lf 8855247897879028072492) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134471) (lf 747682759690207244) (lf 14430134471) (lf 14430134471)) (node (lf 13724904574675183108148) (lf 6789194529629104635916) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 15033958558) (lf 1008913531800387648) (lf 15033958558) (lf 15033958558)) (node (lf 1564843) (lf 9298077843139431333934) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 747682760361295894) (lf 6510338079) (lf 6510338079)) (node (lf 3326211) (lf 7305793440084505690132) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3457359) (lf 9076680890955053170744) (lf 9463472261)) (node (lf 59926403964965) (lf 7379481341585722294300) (lf 59926403964965) (lf 59926403964965)) (node (lf 98531217821735768226848834) (lf 9298239977124063477814) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282160193960349040712) (lf 1062957271447273499) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7527046286980775231620) (lf 864776894858919964) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7583834161) (lf 8855247890182446678046) (lf 7583834161) (lf 7583834161)) (node (lf 61028197556295) (lf 1135030259721961550) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192058031) (lf 9002803816279254106120) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 963870386419851398) (lf 107214061289518) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 65424633258023) (lf 8265042159511796252716) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843413) (lf 1098963530625744908) (lf 1843413) (lf 1843413)) (node (lf 7986798647) (lf 6124994650483552600078) (lf 7986798647) (lf 7986798647))) (node (node (lf 12148121765) (lf 1008916274136809539) (lf 12148121765) (lf 12148121765)) (node (lf 8389107765) (lf 819754093462863924) (lf 8389107765) (lf 8389107765)) (node (lf 942183) (lf 1130538756467507222) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 7231862349700968775702) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543626759) (lf 3539291) (lf 9076843028238220197958) (lf 1543626759)) (node (lf 103915728511117) (lf 8855256896282189807644) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047028807) (lf 1080969471202017344) (lf 7047028807) (lf 7047028807)) (node (lf 1908937) (lf 1130537660177088582) (lf 1908937) (lf 1908937))) (node (node (lf 783713206178758790) (lf 1080949679992627228) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7717953587) (lf 7896107270340352737310) (lf 7717953587) (lf 7717953587)) (node (lf 925769) (lf 1130481580922486792) (lf 925769) (lf 925769)) (node (lf 62129722695729) (lf 9076689871766028861448) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269907) (lf 1008905283517022260) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651925142) (lf 9298122878036193493036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 1130511268139532302) (lf 1810587) (lf 1810587)) (node (lf 2007225) (lf 6789194530728616263694) (lf 2007225) (lf 2007225))) (node (node (lf 12282355879) (lf 1080976068271767619) (lf 12282355879) (lf 12282355879)) (node (lf 4362592303) (lf 8855337974269622157364) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 1130511269750145062) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 8560181045397803286550) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 61026184060967) (lf 8855355975473992138780) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638012041) (lf 1080973869248528456) (lf 15638012041) (lf 15638012041)) (node (lf 110016824881924623630630988) (lf 6789032397843495747592) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14161191059) (lf 107212987547678) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412501) (lf 8265105202209998159902) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544308434414017740820) (lf 891787497707888648) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132506990739632) (lf 7305577262904345001996) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 10551960982613777399830) (lf 1135007172595253302) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953526453) (lf 9297978763947629002798) (lf 12953526453) (lf 12953526453)) (node (lf 8389369941) (lf 792718756500865044) (lf 8389369941) (lf 8389369941)) (node (lf 974911) (lf 6125057704176870785044) (lf 974911) (lf 974911))) (node (node (lf 12416508041) (lf 1135023665269669972) (lf 12416508041) (lf 12416508041)) (node (lf 1581121) (lf 8855401024664405458996) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 891809493645049904) (lf 15906709733) (lf 15906709733)) (node (lf 3375413) (lf 9076590807967389319204) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 548871) (lf 3359031) (lf 8560172045895129923620) (lf 548871)) (node (lf 15637815461) (lf 1135024764781297750) (lf 15637815461) (lf 15637815461)) (node (lf 12953559225) (lf 7379562420672666271798) (lf 12953559225) (lf 12953559225)) (node (lf 15906676933) (lf 1130533260654116912) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490004101) (lf 3342709) (lf 13490004101) (lf 13490004101)) (node (lf 61026049777679) (lf 1134992876326469660) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 8265105225299742343240) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 6493893499862860808200) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3557007381) (lf 1008913529518686238) (lf 3557007381) (lf 3557007381)) (node (lf 93089501971846011145191444) (lf 9298239963929923944478) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443416725) (lf 1062934733338279944) (lf 16443416725) (lf 16443416725)) (node (lf 16443662515) (lf 9076464693983683182604) (lf 16443662515) (lf 16443662515))) (node (node (lf 14966579351) (lf 918841539252813888) (lf 14966579351) (lf 14966579351)) (node (lf 499755) (lf 8855301942174068244526) (lf 499755) (lf 499755)) (node (lf 15101305037) (lf 882786895388696596) (lf 15101305037) (lf 15101305037)) (node (lf 925793) (lf 8560036929110215540756) (lf 925793) (lf 925793)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 8781478938181588418608) (lf 7158066364012550996100)) (node (lf 7181033515) (lf 6641602571436743295004) (lf 7181033515) (lf 7181033515)) (node (lf 97926090784102505085681668) (lf 1008906378532208694) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577798375) (lf 1071957873766367259) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217805837) (lf 3408255) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651726) (lf 7379481342685233922078) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 990904631520952460) (lf 9298122895628379537484) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298226494919463764140) (lf 8559964864919107715080) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5838921751) (lf 1008900885470511148) (lf 5838921751) (lf 5838921751)) (node (lf 9002857885867424759956) (lf 8264961094718503436332) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430036119) (lf 828747552983023628) (lf 14430036119) (lf 14430036119)) (node (lf 16980549861) (lf 8707691942095406694412) (lf 16980549861) (lf 16980549861))) (node (node (lf 1351843) (lf 1135012667535679552) (lf 1351843) (lf 1351843)) (node (lf 2056371) (lf 8265096203806836424750) (lf 2056371) (lf 2056371)) (node (lf 6375989279) (lf 1130504671606538262) (lf 6375989279) (lf 6375989279)) (node (lf 3358987) (lf 8707754996888236507156) (lf 3358987) (lf 3358987)))) (node (node (node (lf 11074117765) (lf 3490133) (lf 8560181070686570725444) (lf 11074117765)) (node (lf 59926403915789) (lf 7379508363183486566428) (lf 59926403915789) (lf 59926403915789)) (node (lf 127007083520135) (lf 8265042170506912530496) (lf 127007083520135) (lf 127007083520135)) (node (lf 1621357445551784008) (lf 1098986069003108379) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 3154370575) (lf 85767142006812) (lf 3154370575) (lf 3154370575)) (node (lf 12953460911) (lf 8264961087021922041886) (lf 12953460911) (lf 12953460911)) (node (lf 647245) (lf 9298239993616737894484) (lf 647245) (lf 647245)) (node (lf 131957436235950) (lf 9076626821371245559816) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3825377289) (lf 1135002774548742190) (lf 3825377289) (lf 3825377289)) (node (lf 93696104730989123407855638) (lf 8265060173910305767468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761939) (lf 1130485979371716622) (lf 761939) (lf 761939)) (node (lf 16577781975) (lf 8781325797102559870990) (lf 16577781975) (lf 16577781975))) (node (node (lf 15369281669) (lf 1135017070347386952) (lf 15369281669) (lf 15369281669)) (node (lf 12953559213) (lf 7527136372163099492404) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 828752501791981604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 6789194535126662774806) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 9076870070726705397868) (lf 4765048839)) (node (lf 6936768500368374268044) (lf 7527172387765978988572) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259970569) (lf 9298122889031309770816) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 1130534363923857512) (lf 16040943819) (lf 16040943819))) (node (node (lf 122889) (lf 878296495940796446) (lf 122889) (lf 122889)) (node (lf 16308936883) (lf 7822338308443889827870) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 738675560167014408) (lf 16309199059) (lf 16309199059)) (node (lf 7584161841) (lf 9003074032256896827400) (lf 7584161841) (lf 7584161841))) (node (node (lf 10478164998020038606868) (lf 1135006070465912884) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35737953558581) (lf 7084360467899201519662) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 1062934733740933134) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 8707745986390446866446) (lf 2056427) (lf 2056427))) (node (node (lf 15503515783) (lf 123151745400899) (lf 15503515783) (lf 15503515783)) (node (lf 516151) (lf 8855355988668131672116) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 1130533259983028262) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 6789149506826970382372) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 8781695104366632828964) (lf 1204357)) (node (lf 12416589961) (lf 1080987066810892384) (lf 12416589961) (lf 12416589961)) (node (lf 565315) (lf 8855301946572114755638) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 1098975076504469552) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 9298113862040845713436) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7315497029) (lf 9298167929425630068808) (lf 7315497029) (lf 7315497029)) (node (lf 132507057823949) (lf 6051198663690790535176) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46732801187861) (lf 1135014319085289502) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025196665124454420) (lf 8855220876281263800364) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426781003847) (lf 1098963530357309448) (lf 65426781003847) (lf 65426781003847)) (node (lf 9224480056519836713138) (lf 6125057699778824273932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12953313437) (lf 954868679756505152) (lf 12953313437) (lf 12953313437)) (node (lf 11584834534455200006170) (lf 8265042160611307880494) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14832803997) (lf 1130512368053829652) (lf 14832803997) (lf 14832803997)) (node (lf 1729450434148171840) (lf 7305703368091958116372) (lf 1729450434148171840) (lf 1729450434148171840)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 8560172052492199690288) (lf 2483101701)) (node (lf 11745452171) (lf 7527046286976412385308) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172896167502018) (lf 8855392018564662329398) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911047) (lf 1107986673805738040) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093893) (lf 3244417) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416622125) (lf 8264925058224903012382) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062970472097415308) (lf 963886874261880910) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584210991) (lf 7305649318299359805448) (lf 7584210991) (lf 7584210991))) (node (node (lf 100615985488007) (lf 1135001672419401772) (lf 100615985488007) (lf 100615985488007)) (node (lf 1499191) (lf 7527136367765052981292) (lf 1499191) (lf 1499191)) (node (lf 15101255893) (lf 891789696731144204) (lf 15101255893) (lf 15101255893)) (node (lf 16443547829) (lf 9076861010750892507148) (lf 16443547829) (lf 16443547829))) (node (node (lf 1351717) (lf 109964249645128) (lf 1351717) (lf 1351717)) (node (lf 9224227824150015983770) (lf 9298122879135705120814) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 1044920335768289302) (lf 14967038111) (lf 14967038111)) (node (lf 3490065) (lf 8707908119275567382548) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 8707908145663846449220) (lf 13221798021)) (node (lf 90673421238059478307651596) (lf 8855247889082935050268) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1035937878814244998) (lf 7822338327135587500096) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908967) (lf 1044943975603830854) (lf 1908967) (lf 1908967))) (node (node (lf 96217938911371) (lf 963859940924637212) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174686381) (lf 7527136360068471586846) (lf 16174686381) (lf 16174686381)) (node (lf 794703) (lf 9298240000213807661152) (lf 794703) (lf 794703)) (node (lf 7584211049) (lf 8781532959386884407304) (lf 7584211049) (lf 7584211049))) (node (node (lf 153935386148872) (lf 864790095440904244) (lf 153935386148872) (lf 153935386148872)) (node (lf 101717107859607) (lf 1008900880974069804) (lf 101717107859607) (lf 101717107859607)) (node (lf 680011) (lf 1130494775464869902) (lf 680011) (lf 680011)) (node (lf 16577896681) (lf 6789140487533087719438) (lf 16577896681) (lf 16577896681))) (node (node (lf 8412526040113556504708) (lf 954875276826345539) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685058205) (lf 8855301945472603127860) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 1062939682415673380) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 7231952421693516349462) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3228009) (lf 13355786375) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 8265042150715703230492) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514274869385) (lf 918844280381472840) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792478797) (lf 1130537662727225452) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 401421) (lf 864777994370547742) (lf 401421) (lf 401421)) (node (lf 8929043885775664726162) (lf 9298077834343338311710) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 792718755695558664) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 6789041407241773760524) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12684861589) (lf 900827140072210486) (lf 12684861589) (lf 12684861589)) (node (lf 1405158271937331252) (lf 8855247898978539700270) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 9224371956932425629850) (lf 1130538755930636302) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088509751603462204) (lf 6493929535256949604372) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 11879637157) (lf 138546787237955) (lf 11879637157) (lf 11879637157)) (node (lf 12953575607) (lf 1080962874132250676) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 1130538757541249062) (lf 7047258149) (lf 7047258149)) (node (lf 3506477) (lf 6789194542823244169252) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 7305793449980110340134) (lf 1204359)) (node (lf 828759099600830600) (lf 1135030259721961539) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1614019) (lf 7896107283534492270646) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 882806686598234139) (lf 7047274567) (lf 7047274567))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403519221927) (lf 9298167905236374257692) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939107644646129676) (lf 1080976068271784012) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057627309) (lf 7305577260705321746440) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 810733704834072708) (lf 864785690951942188) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973625493) (lf 7822230229749414133804) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 698136016963354636) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 64328208916533) (lf 7305649320498383061004) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 12886196380) (lf 1008911876090232867) (lf 12886196380) (lf 12886196380)) (node (lf 1548443) (lf 7896125293534955274286) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 1130537656821645332) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 7305739396888977145876) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 9076861030542101807152) (lf 2483200005)) (node (lf 26941055131685) (lf 8855211860285916020764) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670172895966150788) (lf 9298122883533751631926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 1130512371275055172) (lf 15503777959) (lf 15503777959))) (node (node (lf 918820095354028164) (lf 810737553593761820) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7583703087) (lf 7527082316872943042590) (lf 7583703087) (lf 7583703087)) (node (lf 7449731143) (lf 1080981565829988430) (lf 7449731143) (lf 7449731143)) (node (lf 7449927727) (lf 7231916385199915925512) (lf 7449927727) (lf 7449927727))) (node (node (lf 963857191810515078) (lf 918829992434565166) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 65424767508519) (lf 8855301941074556616748) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843415) (lf 1130531059214909452) (lf 1843415) (lf 1843415)) (node (lf 2023543) (lf 8559955861018387841038) (lf 2023543) (lf 2023543))) (node (node (lf 10773348923200854310916) (lf 963880282359513160) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362575901) (lf 7084369478396991160372) (lf 4362575901) (lf 4362575901)) (node (lf 843877) (lf 1130534358420930582) (lf 843877) (lf 843877)) (node (lf 3424537) (lf 6125057705276382412822) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543577607) (lf 3440987) (lf 9076861041537218084932) (lf 1543577607)) (node (lf 130303739125901) (lf 7822239228152575868956) (lf 130303739125901) (lf 130303739125901)) (node (lf 4899528773) (lf 9298077853035035983936) (lf 4899528773) (lf 4899528773)) (node (lf 16175145161) (lf 1130533262130511942) (lf 16175145161) (lf 16175145161))) (node (node (lf 95667109314694) (lf 1008892084880957468) (lf 95667109314694) (lf 95667109314694)) (node (lf 1466419) (lf 7527172388865490616350) (lf 1466419) (lf 1466419)) (node (lf 925773) (lf 698134917183275016) (lf 925773) (lf 925773)) (node (lf 7584210993) (lf 8707754990291166740488) (lf 7584210993) (lf 7584210993))) (node (node (lf 221195) (lf 954862082686738484) (lf 221195) (lf 221195)) (node (lf 135801968320663) (lf 8855392013067104190508) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 1130504671069667342) (lf 1810643) (lf 1810643)) (node (lf 2023609) (lf 8781388847497343172622) (lf 2023609) (lf 2023609))) (node (node (lf 10847144912193109418018) (lf 1008918473160097859) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16980091037) (lf 7822320306140008218676) (lf 16980091037) (lf 16980091037)) (node (lf 1892547) (lf 828753601303609382) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 9076626829067826954262) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3195245) (lf 11208417415) (lf 11208417415)) (node (lf 26941189349391) (lf 7822338307344378200092) (lf 26941189349391) (lf 26941189349391)) (node (lf 15638012101) (lf 9298077857433082495048) (lf 15638012101) (lf 15638012101)) (node (lf 62129722466349) (lf 5239505895649074839560) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82814444134824463330082835) (lf 918821190502998046) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64325255864371) (lf 1134993975838097438) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544308438262509879364) (lf 882780298318929928) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1085498367919587504) (lf 6493920523659648335884) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 8117414155484147122316) (lf 1008906378532118582) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953526455) (lf 7527091332868290822190) (lf 12953526455) (lf 12953526455)) (node (lf 8389402717) (lf 747682760227078164) (lf 8389402717) (lf 8389402717)) (node (lf 1139548160517701820) (lf 8559964871516177481748) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12416589991) (lf 1008922871206674499) (lf 12416589991) (lf 12416589991)) (node (lf 12819292319) (lf 8855392017465150701620) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 882802288551657499) (lf 7852564549) (lf 7852564549)) (node (lf 3457327) (lf 8707655926492527198244) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335435) (lf 3375425) (lf 9076861025044543668262) (lf 1335435)) (node (lf 1044936280432230536) (lf 6346391615862070296604) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1613893) (lf 7822338321638029361206) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 1130531062167699512) (lf 7986798663) (lf 7986798663))) (node (node (lf 3020005381) (lf 3506557) (lf 3020005381) (lf 3020005381)) (node (lf 131403384938639) (lf 7895981169550786134046) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 8855392030659290234956) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167116) (lf 6124994647185017716744) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 954862087519248516) (lf 94568939372588) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 134702859460773) (lf 9297969755648862617644) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134423) (lf 1130494775330652172) (lf 14430134423) (lf 14430134423)) (node (lf 13724936101521842143284) (lf 7231916387398939181068) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 15033958556) (lf 1080969474624847936) (lf 15033958556) (lf 15033958556)) (node (lf 1564827) (lf 963865983540903982) (lf 1564827) (lf 1564827)) (node (lf 6376054863) (lf 1130494776001740822) (lf 6376054863) (lf 6376054863)) (node (lf 3350935) (lf 8560172037099036901396) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3244369) (lf 8560181064089500958776) (lf 10000343173)) (node (lf 26941055082509) (lf 8264925057125391384604) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217785703672605851654) (lf 7527172407557188288576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1621357445551800420) (lf 1062957274601717828) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 918828892453707908) (lf 900809546141335580) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11216124835161333678124) (lf 7084369466302363254814) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 61028197523471) (lf 1135039055815114830) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957436268774) (lf 7231952413996934955016) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 7896026205551422750854) (lf 1008901984982138926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424633258007) (lf 8855337969871575646252) (lf 65424633258007) (lf 65424633258007)) (node (lf 1745097) (lf 1130537656284774412) (lf 1745097) (lf 1745097)) (node (lf 7986667575) (lf 6493929531958414721038) (lf 7986667575) (lf 7986667575))) (node (node (lf 11611185285) (lf 1008916280780783688) (lf 11611185285) (lf 11611185285)) (node (lf 4094009373) (lf 7896026217641687826484) (lf 4094009373) (lf 4094009373)) (node (lf 843843) (lf 747687708499165220) (lf 843843) (lf 843843)) (node (lf 3440925) (lf 7305649325995941199894) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 9076861042636729712710) (lf 2617368583)) (node (lf 130304007577741) (lf 7379562406379015110684) (lf 130304007577741) (lf 130304007577741)) (node (lf 4899528713) (lf 1135012667535769664) (lf 4899528713) (lf 4899528713)) (node (lf 7449976939) (lf 1130538759688732742) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739465) (lf 1134996726765027356) (lf 1006739465) (lf 1006739465)) (node (lf 3691405331) (lf 8265042151815214858270) (lf 3691405331) (lf 3691405331)) (node (lf 925793) (lf 698139315229851656) (lf 925793) (lf 925793)) (node (lf 925805) (lf 8707908112678497615880) (lf 925805) (lf 925805))) (node (node (lf 1269899) (lf 1008905279020490804) (lf 1269899) (lf 1269899)) (node (lf 9076626847213796245654) (lf 8855446056262632734764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 891797947900542990) (lf 1827019) (lf 1827019)) (node (lf 1908921) (lf 8560117990604973473806) (lf 1908921) (lf 1908921))) (node (node (lf 11745419399) (lf 1135019269370642508) (lf 11745419399) (lf 11745419399)) (node (lf 4362592287) (lf 9298059832039456702516) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 1130512369261789222) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 9076689879462610255894) (lf 3162407) (lf 3162407)))) (node (node (node (lf 73735) (lf 3424627) (lf 73735) (lf 73735)) (node (lf 61026184060943) (lf 9298077833243826683932) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044945627757707400) (lf 1135017065582280776) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 110016824881924623630630956) (lf 7231754255613330292744) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12013723795) (lf 954852741804097566) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 8855401012569777553438) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 891797947497889800) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986913395) (lf 8559955859918876213260) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551960982613777399822) (lf 1135014320695902262) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953526453) (lf 7379562416274619760686) (lf 12953526453) (lf 12953526453)) (node (lf 6241820701) (lf 1130500273425743892) (lf 6241820701) (lf 6241820701)) (node (lf 1720439936224313406) (lf 6493992585651732906004) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 15637880999) (lf 1135023662652096579) (lf 15637880999) (lf 15637880999)) (node (lf 4362543153) (lf 9298122882434240004148) (lf 4362543153) (lf 4362543153)) (node (lf 16443580645) (lf 1130512369932877872) (lf 16443580645) (lf 16443580645)) (node (lf 3391797) (lf 7231952429390097743908) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 8560181053094384680996) (lf 77978150488493595035746308)) (node (lf 12416491657) (lf 1135024762163740739) (lf 12416491657) (lf 12416491657)) (node (lf 12953559217) (lf 7527136373262611120182) (lf 12953559217) (lf 12953559217)) (node (lf 15906676901) (lf 1071953478740197424) (lf 15906676901) (lf 15906676901))) (node (node (lf 109960357789828) (lf 3252619) (lf 109960357789828) (lf 109960357789828)) (node (lf 91276186993368266130636814) (lf 7896161312436369653788) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1053954476615417994) (lf 8855401035659521736776) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 6789041405042750504968) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5704491029) (lf 1080950779504255006) (lf 5704491029) (lf 5704491029)) (node (lf 93091568025198314593337380) (lf 7084333445201925619756) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 1130533257969762312) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880275) (lf 6789077436038792790028) (lf 16577880275) (lf 16577880275))) (node (node (lf 12819095695) (lf 105558351306816) (lf 12819095695) (lf 12819095695)) (node (lf 516147) (lf 9298023799943902789678) (lf 516147) (lf 516147)) (node (lf 16980386013) (lf 882790749048438804) (lf 16980386013) (lf 16980386013)) (node (lf 925761) (lf 9002758786880050085908) (lf 925761) (lf 925761)))) (node (node (node (lf 1089541) (lf 3195205) (lf 9002839867066505691184) (lf 1089541)) (node (lf 11745468587) (lf 6715389547731715719196) (lf 11745468587) (lf 11745468587)) (node (lf 97926681079912863791333380) (lf 1080963973643878454) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 1130534360702631992) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049483) (lf 3441023) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959783715618958) (lf 7527055295275178770462) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062962225558880396) (lf 8855446073854818779212) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298240007367613317292) (lf 8707538817509052563464) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 47832447049751) (lf 1008900880973979692) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002839869819446395028) (lf 8855256905078282829868) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577650839) (lf 1130504670935449612) (lf 16577650839) (lf 16577650839)) (node (lf 16980549845) (lf 7305793435686459179020) (lf 16980549845) (lf 16980549845))) (node (node (lf 1368227) (lf 1135014321366990912) (lf 1368227) (lf 1368227)) (node (lf 1400987) (lf 8855392014166615818286) (lf 1400987) (lf 1400987)) (node (lf 778271) (lf 1130511268676403222) (lf 778271) (lf 778271)) (node (lf 3457291) (lf 8781541973183208931348) (lf 3457291) (lf 3457291)))) (node (node (node (lf 13221601413) (lf 3539285) (lf 8707755023276515573828) (lf 13221601413)) (node (lf 90671650296583557193433100) (lf 7527082315773431414812) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127008023044231) (lf 8855337980866691924032) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175145191) (lf 1130537660042870852) (lf 16175145191) (lf 16175145191))) (node (node (lf 5301854223) (lf 107212853329948) (lf 5301854223) (lf 5301854223)) (node (lf 16174686383) (lf 8855256897381701435422) (lf 16174686383) (lf 16174686383)) (node (lf 6510207049) (lf 8855446079352376918102) (lf 6510207049) (lf 6510207049)) (node (lf 131407344877742) (lf 7305793433487435923464) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 153933104447496) (lf 1135002771931029550) (lf 153933104447496) (lf 153933104447496)) (node (lf 93696104703966975552176150) (lf 8855355984270085161004) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761931) (lf 738668406630473742) (lf 761931) (lf 761931)) (node (lf 16577781943) (lf 9076473702282449567758) (lf 16577781943) (lf 16577781943))) (node (node (lf 99517413499013) (lf 112161125417036) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559197) (lf 864790089736650804) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 1130504672546062372) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 7231916392896497319958) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 9076897092324469669996) (lf 9597689991)) (node (lf 8707709976289488486564) (lf 900805692616146972) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028745) (lf 8855446067257749012544) (lf 7047028745) (lf 7047028745)) (node (lf 16040943787) (lf 1130537662458789992) (lf 16040943787) (lf 16040943787))) (node (node (lf 401423) (lf 810737553727979550) (lf 401423) (lf 401423)) (node (lf 12282388627) (lf 7896125284738862252062) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 747682759421771784) (lf 16309215443) (lf 16309215443)) (node (lf 925745) (lf 9076861008551869251592) (lf 925745) (lf 925745))) (node (node (lf 10478164998020038606860) (lf 864791194952532022) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 3825655861) (lf 7379508373079091216430) (lf 3825655861) (lf 3825655861)) (node (lf 1728667) (lf 1071941932995690510) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 9076689875064563744782) (lf 2072701) (lf 2072701))) (node (node (lf 100617059360903) (lf 123158389325902) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228243487) (lf 9298077846437966217268) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 1071947981182058534) (lf 7315726437) (lf 7315726437)) (node (lf 3375405) (lf 7231871364596804927524) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 9003056033251550101540) (lf 1335429)) (node (lf 15637881009) (lf 1080987063388209219) (lf 15637881009) (lf 15637881009)) (node (lf 581699) (lf 7527172402059630149686) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1130537658700693552) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 8265105201110486532124) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5167947789) (lf 9298239987019668127816) (lf 5167947789) (lf 5167947789)) (node (lf 132507057823917) (lf 6124985639985762959368) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516339626131) (lf 783720904101576748) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593222676) (lf 6715425585324827770924) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 1130537656016338952) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 6493992581253686394892) (lf 2007157) (lf 2007157))) (node (node (lf 15100797085) (lf 963875884313002048) (lf 15100797085) (lf 15100797085)) (node (lf 1564861) (lf 8855337970971087274030) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 1130531059751780372) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 8560081965106489327636) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 9076689893756261417008) (lf 4630585349)) (node (lf 15772016811) (lf 7822194192156302082076) (lf 15772016811) (lf 15772016811)) (node (lf 7822338331541218279556) (lf 9298113876334496874550) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 1130538758749208632) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 711654507528044572) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719405) (lf 8855220868584682405918) (lf 3288719405) (lf 3288719405)) (node (lf 5302214727) (lf 1080980466318344270) (lf 5302214727) (lf 5302214727)) (node (lf 62129856700463) (lf 8707601867903835865096) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118208171532423) (lf 878307492130979886) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772796967) (lf 864785691690139692) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430150857) (lf 891797947766325260) (lf 14430150857) (lf 14430150857)) (node (lf 16443416757) (lf 5534689832924518449166) (lf 16443416757) (lf 16443416757))) (node (node (lf 29140078338053) (lf 954873083104755784) (lf 29140078338053) (lf 29140078338053)) (node (lf 1548349) (lf 8855446057362144362542) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1130531059885998102) (lf 1843297) (lf 1843297)) (node (lf 3522835) (lf 9003056024455457079316) (lf 3522835) (lf 3522835)))) (node (node (node (lf 7231862348606289805445) (lf 3539287) (lf 8781695121958818873412) (lf 7231862348606289805445)) (node (lf 90673421238057828838834188) (lf 9297969746852769595420) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8486466154191170060422) (lf 7896125303430559924288) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 1130531063107223622) (lf 15638257865) (lf 15638257865))) (node (node (lf 96217938911367) (lf 963856087936163868) (lf 96217938911367) (lf 96217938911367)) (node (lf 132504104607917) (lf 8265006123018195828766) (lf 132504104607917) (lf 132504104607917)) (node (lf 925775) (lf 137997836312584) (lf 925775) (lf 925775)) (node (lf 7584211049) (lf 9002893888271801679880) (lf 7584211049) (lf 7584211049))) (node (node (lf 237595) (lf 900818892459933748) (lf 237595) (lf 237595)) (node (lf 135802102669479) (lf 1135001672419491884) (lf 135802102669479) (lf 135802102669479)) (node (lf 679963) (lf 792718756098211854) (lf 679963) (lf 679963)) (node (lf 2023669) (lf 7231862345302922264590) (lf 2023669) (lf 2023669))) (node (node (lf 1368103) (lf 954875284275494988) (lf 1368103) (lf 1368103)) (node (lf 16980091061) (lf 9298023803242437673012) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 1130537657895387172) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 7305739397988488773654) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134610055) (lf 3260777) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488437388) (lf 8855337961075482624028) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638012103) (lf 7822338331533634011208) (lf 15638012103) (lf 15638012103)) (node (lf 68726792478765) (lf 1108015258624950299) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 401417) (lf 878307491057238046) (lf 401417) (lf 401417)) (node (lf 1482805) (lf 963857187447881758) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 1130500272620437512) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057856689) (lf 5534689831825006821388) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14832345237) (lf 963870386754863158) (lf 14832345237) (lf 14832345237)) (node (lf 106115288719541) (lf 9297969756748374245422) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 698140415546802196) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703836) (lf 6789077440436839301140) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12416508069) (lf 138551552344142) (lf 12416508069) (lf 12416508069)) (node (lf 12953575599) (lf 1135006070466002996) (lf 12953575599) (lf 12953575599)) (node (lf 7852630117) (lf 828759092217905179) (lf 7852630117) (lf 7852630117)) (node (lf 3359023) (lf 7231916400593078714404) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 8560181054193896308774) (lf 1335431)) (node (lf 1044936280432230564) (lf 1135030264486920288) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1630403) (lf 8265042165009354391606) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1130511270958104632) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 7379472335485979164702) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886871749) (lf 1135019264605536332) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 8559955857719852957704) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954848892909928580) (lf 918828892922937388) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 134702591025317) (lf 7896017206044386557996) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419007622332438) (lf 698139315498287116) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13724936101522781798484) (lf 8560027917512914272268) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 15033680028) (lf 1008911880586788928) (lf 15033680028) (lf 15033680028)) (node (lf 2056381) (lf 8265060175009817395246) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 1130538756333289492) (lf 6510338135) (lf 6510338135)) (node (lf 3293443) (lf 8560117993903508357140) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 7305793459875714990136) (lf 4630683653)) (node (lf 59926672416811) (lf 9297933718055750565916) (lf 59926672416811) (lf 59926672416811)) (node (lf 1630279) (lf 8855446061760190873654) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 1044942872669356059) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828891447050372) (lf 819744752848519196) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362477613) (lf 810734799580200990) (lf 4362477613) (lf 4362477613)) (node (lf 5302181903) (lf 1135024762163740750) (lf 5302181903) (lf 5302181903)) (node (lf 7449731119) (lf 7305703361494888349704) (lf 7449731119) (lf 7449731119))) (node (node (lf 963870386419851410) (lf 918841538044854318) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 65424767508503) (lf 7527172396562072010796) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761481) (lf 1062934733606715404) (lf 1761481) (lf 1761481)) (node (lf 7986896951) (lf 9002677718788222386190) (lf 7986896951) (lf 7986896951))) (node (node (lf 10773348927598900822020) (lf 963880284506996808) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4094074925) (lf 7379517383576880857140) (lf 4094074925) (lf 4094074925)) (node (lf 827459) (lf 1130537656955863062) (lf 827459) (lf 827459)) (node (lf 3490073) (lf 6493992586751244533782) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 8707908146763358076998) (lf 2617319431)) (node (lf 97318390243469) (lf 7896026204447548293148) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259987013) (lf 963875879145553984) (lf 57729259987013) (lf 57729259987013)) (node (lf 1974505) (lf 1071965573368102982) (lf 1974505) (lf 1974505))) (node (node (lf 95668115988618) (lf 1008913529384468508) (lf 95668115988618) (lf 95668115988618)) (node (lf 3691421747) (lf 900806792127774750) (lf 3691421747) (lf 3691421747)) (node (lf 7584096329) (lf 1130480481410842632) (lf 7584096329) (lf 7584096329)) (node (lf 7584194665) (lf 8781541966586139164680) (lf 7584194665) (lf 7584194665))) (node (node (lf 1286299) (lf 963869287243235380) (lf 1286299) (lf 1286299)) (node (lf 7010591510958326464662) (lf 8265105209906579554348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 882783596853813262) (lf 1810635) (lf 1810635)) (node (lf 2007273) (lf 9002749776382260445198) (lf 2007273) (lf 2007273))) (node (node (lf 10847144907794593103878) (lf 1008918479804039244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1564735) (lf 7896107282434980642868) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 1130504672680280102) (lf 1892515) (lf 1892515)) (node (lf 3260709) (lf 7305793441184017317910) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060971) (lf 7896125283639350624284) (lf 61026184060971) (lf 61026184060971)) (node (lf 13490495625) (lf 963880277192065096) (lf 13490495625) (lf 13490495625)) (node (lf 68726792429613) (lf 5460866824533992112136) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10134659219) (lf 89620801503262) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 8265096195010743402526) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544200348022960848916) (lf 882790748243132424) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507124990128) (lf 6789068428839538032652) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1302559) (lf 1008913531129298998) (lf 1302559) (lf 1302559)) (node (lf 12953526455) (lf 8264961095818015064110) (lf 12953526455) (lf 12953526455)) (node (lf 6510321693) (lf 1130494775867523092) (lf 6510321693) (lf 6510321693)) (node (lf 9335178535360133824700) (lf 9002686729286012026900) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11879637129) (lf 1008922877850550356) (lf 11879637129) (lf 11879637129)) (node (lf 12819226783) (lf 9298113875234985246772) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 882802294390292528) (lf 7852564517) (lf 7852564517)) (node (lf 3506479) (lf 8781442902787499622436) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597579) (lf 3408193) (lf 7231952435987167510576) (lf 1597579)) (node (lf 1044936280432214152) (lf 7379409283991684235292) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 46734412161093) (lf 8265060179407863906358) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 1062950674377408539) (lf 7986798631) (lf 7986798631))) (node (node (lf 3020136461) (lf 3539325) (lf 3020136461) (lf 3020136461)) (node (lf 7010555477762724118670) (lf 8264916051025648255006) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793800333) (lf 9298113888429124780108) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167084) (lf 6493929528659879837704) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1237015) (lf 107213927071788) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 7379517379178834346028) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967038151) (lf 792718755963994124) (lf 14967038151) (lf 14967038151)) (node (lf 16980549875) (lf 7305703363693911605260) (lf 16980549875) (lf 16980549875))) (node (node (lf 303139) (lf 1080969471201927232) (lf 303139) (lf 303139)) (node (lf 2056383) (lf 1008901980485697582) (lf 2056383) (lf 2056383)) (node (lf 778327) (lf 792718756635082774) (lf 778327) (lf 778327)) (node (lf 3449251) (lf 9002893894868871446548) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 9076689898154307928120) (lf 11074084997)) (node (lf 59926672416805) (lf 8855220867485170778140) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217821732469624815622) (lf 900825483825446976) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960349040712) (lf 1130533261996294212) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1171471) (lf 900805692213452828) (lf 1171471) (lf 1171471)) (node (lf 11879702701) (lf 7379517371482252951582) (lf 11879702701) (lf 11879702701)) (node (lf 100949364644899552838074382) (lf 8265105231896812109908) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080995317913796782) (lf 7305739390291907379208) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1543675913) (lf 1008901980485607470) (lf 1543675913) (lf 1543675913)) (node (lf 65424633159703) (lf 9298059827641410191404) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843401) (lf 698139315632504846) (lf 1843401) (lf 1843401)) (node (lf 13798700558169410289718) (lf 6789077437138304417806) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 15369347237) (lf 1080973872671359048) (lf 15369347237) (lf 15369347237)) (node (lf 8389107757) (lf 8264961099116549947444) (lf 8389107757) (lf 8389107757)) (node (lf 942187) (lf 792723697592205339) (lf 942187) (lf 942187)) (node (lf 3473693) (lf 8560027923010472411158) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 9076897071433748742214) (lf 4764852231)) (node (lf 103915460010125) (lf 7527136358968959959068) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259986953) (lf 8265096213702441074752) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 1062977062656868379) (lf 16040960235) (lf 16040960235))) (node (node (lf 3288457229) (lf 1134992876326379548) (lf 3288457229) (lf 3288457229)) (node (lf 7717969971) (lf 8855337962174994251806) (lf 7717969971) (lf 7717969971)) (node (lf 12396716473472877428808) (lf 1130484879457419272) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 7584194609) (lf 8781695088973470040072) (lf 7584194609) (lf 7584194609))) (node (node (lf 1286173) (lf 1008913530995081268) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651826838) (lf 9298167914032467279916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 1130512367651176462) (lf 2056415) (lf 2056415)) (node (lf 135256306679992) (lf 8707691943194918322190) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 15503581351) (lf 116553870327875) (lf 15503581351) (lf 15503581351)) (node (lf 532543) (lf 7822338320538517733428) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 1044926383417786406) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 8707908120375079010326) (lf 3211559) (lf 3211559)))) (node (node (node (lf 73733) (lf 3195253) (lf 73733) (lf 73733)) (node (lf 25841409253391) (lf 963856087936253980) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663051) (lf 8265096218100487585864) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 7305541231908302716936) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161207443) (lf 954849988058832926) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 9298122870339612098590) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262509764628) (lf 1130512367248523272) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13651122103080490516530) (lf 8707529812508821061644) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 86441664369572064459407374) (lf 900827140743299136) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1515701) (lf 864786791201767470) (lf 1515701) (lf 1515701)) (node (lf 8389369933) (lf 828743699054944276) (lf 8389369933) (lf 8389369933)) (node (lf 1024113) (lf 7305649324896429572116) (lf 1024113) (lf 1024113))) (node (node (lf 15637733513) (lf 1008923970718318659) (lf 15637733513) (lf 15637733513)) (node (lf 11806208975238779568176) (lf 8855446060660679245876) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 1044931880975925296) (lf 15638241477) (lf 15638241477)) (node (lf 3424565) (lf 7305739405685070168100) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p31738 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46328f0c5eb0c221b4431f51df8bd24572875c4170c6a43aa8eec079215d476e84f915ca3b3179c36d863ea3af1f942e2881b10cd459603b9164a3ab105c03b8529089d46fe02b861f237d474e1fd819490eb224443a51d18bea13cc38d51cf88a6021a8c7c5ff231d22163f2871b103622128e6c1810269472e0208086a31f140c8c74811914620441c651c98ed22d228c6c1a12319471e0588116a38b186425e9130a3870ccc8c851c188f6021a226c4170c4e11cc22651bfa26e1bf4431c73f10c61f928dec74906b946ee01e80868867105421951b98076021a863d0c701a146de19981d8893f1054023849ea26f068489b51b582d606528b2c627082e11bc8b251b38302034a8d8c52522a546be2ea85d7004946b6207833f22d646448bfd17f106946ae0c0913aa353105c2fd804708d6127e25084308933127c24c856ca1ef09c406a488b882e189423790f690c7206c445482b9122218c2e247998f3220aa8d3c04b2295469604680d4a347068402b91378c3e44da8d0c65f0d41467e206802f08514676285919b865a04e28c7c415231d46663d687c6a32f08bc1d651958342187c19f81d8a327189c20b846f0899463e025918ea323068431081d8a31f11d4219518d84f2075a8c5c27101b5462641a917f03ad461e0b580430179461628786fd0e7d21ce43987e484b705ac00480150a06045a129c25b04a60eb28c1c125087d46064248830a2ff21743f1517d8bce19028bdc62b0e9614862ec86c68a3b148428e856ca2f3444c434517784f6075a8bac181026d45ce03c90bea2e31824280911c8d8b1054362516f808605ac89f516d867e1a9a439c81b10e618f28b5c61d0a1e10fa1afc63100da113a1aec35d07320d7a8b4c03b2289442e0cf910a8d4f0684353516783420cd40ec91250c854596292844ea2c700340048132a2c3002409a46a78c2e01840ec4449882e1122195c07308990c9e1958391064d04ee2918448826f04ec00a81368d471a9c2e486a2a2bf226c3f5c87b0fd5457630a8640a2b7088c14551598c1a07328abc08d016545561f98356a2a703dc09a5151899e137426a8c92a29f028c53c514d8c0a426a0dac19f006209140da514b81ee046a8a4c1130649451e04680d0a28b023405b41eb834e18cc0f55143868a229c404c88d101145062e98732a27f023405a513d82ba055c05a44e589ca1c3243fc89110fd44ee04680d2a27306a41148024a26f0cd40ec5135802e178a899c6212263103c21e512f881e019421f512d8fae220643c8880a257012c08b5129834e18bc2f1512781fe147427547f9910e1fe2892c6c310d1434600a90d0a247119c22d8cfea24338ac17e8d94a23f2264421c88d1085447620a8477008210ca88dc5e30ec61c1c2b65119998e133465a5117800e1f44447878ea22b1034213443b881e10ea889c88f105d44460cf81b4a21f01a404347038ec61c0a886c40d0bd6118421347038e0615b2885c2fd0bda00d40db47318e621dca05ec0f7022d02e605c800b017944260a883e3024205ea883c15107ce032c0be51058caa1bea881c51522031e7c3e450ff8efe2c0287ed0fd18ce1dfc63450fd8f0e1e0c66647758b1e1dd208ec2c90de5046608c800d02391e56025842e8f27001c3ca879288a301dc22847b5911a1ed2228c4170a5218c422850fb8bfe10b287cc5ed036943de291844e8d9b18443668642a1eb0f1c0cb50f3830204d4868c01b01a50016002800121a143c617483aca1df0b841ac50e9830243a406850ed8096046a875c52508a143a600d8134a1cf223c43450cf82ae433a872c0f70271203e43c880ea1c710540d2804d0049220e302849d08591e663cc8882a1c335a46b3856ca1bf1f4c43550dd8c1a013421850db90ba20aa86cc1810266006c06847d391221f4a86bc18101ad435631390cca1a703dc861c049063e046a3edc18121851e763ce87da812b057404a50d18bd6190484f8428a19f15b41cb81748897105c22550cd882e113285fc417217d2d863c2878116c1432e84e8d4ea19306f401250c7803604f2862c3ef0815430e069801b0265430632f86bca17f18d422650bd834e07aa85dc3c3081542e607b8132a16f057c0ce50b582be065a859c6312163105c22850af882e18d42284877910e21da856d0ad199a1a545af50ad8d221a6c5ae50ab8b0a1292456c887115942a63b0877490932244413483b914621223d0c7a110751fa644b87e88f3f1e7c42650a7858a102a852c82b10ba1f62851c3c5211942863ff888d0f79427e413889110d542760ac815d01a5426e32f869ea1331ffc4468898a12f089c15050958ba6176435e489da0d62272849c3eb157d42461d082a8a11f06a40d583aca11b089c135508b85760adc59e508987260a82843c76107a61a6c3bb486187b221823ddc81f0f5b225c3dd47a38f461eb2842c1bb07960992841c309103e1ff644b87fca103106420d856ca0ff138428a507d8ce6093283dc22707960eb283cc14f0b060592430c2d706891b1630484328d87223c3ee40d98d86174436240d781ae004c06c47918f2221842e25077851641d645487f590f61fd23f7c8a30fdd41ce07b8024912b225c44a5071903a1f1645187c4a0df22ac3e6c85f0f99228645188a0a0db0f2c133506b8f461f023d4c7bb112e1ea2834c4830945) (ReplayFast.packedGroup 6 0x3ef425b922a8e3b488c12d9211041a1c7402d8bd3096e401c7f48fff0c2e46dc361886901c2133c8048f1497a7083412d92111e2200ec043801318ee04940918c111ef60fd41ab818b05c216ac5e98c7909ba31ec16882cd187e21ec1b591bf23123f927bdcadb024a46b40b591bf23123dec7f251bf9ffe05047bf51ad832a0b2c0594f1181c2486c78a8fc11e211c767de8fbf1f6a1a9e904911310d21b84321425b84b61a9c7a4806b111a07fc8e146a7a422096c79c86a7244248748c78f31042605047a646a7a3863d4c8d6806d06be47cc30b91711eb23d547ab833f0d9e17a443986a684b71c740ff825a908b0e3c1b0471d84b6488c9088211042646fc8f580e101ce3c3c7f68ff108aa21147f787df22e217fc8c7849f10fe3fe488e8f7d1fea13b418085ef8bde1da438e51eb84263fa47f284551fce463c7bdc1411ef546fe0738fb684b7488c12d820d01ce46fa87cc5e90c79223e30b8621200d096e91190f90082484404380e1246647ac90b90f904b6050444752339e2e116c78a5231906a048c220522f80824802914c05f24523ed2916d13122f2190a915cfb500ba3ef4914d0e91f6d3f0619991889f733efc7dc8fbb1f823ed42f5805d10f1191643486438c8a16d4321522790d218ea912c5070d89488e036844aa44301b4444521f890a025290bcfbf08b63ef2908c069221e4844444803b0422485c90f84b71dd203b47a5521f9ea248660738ff0a42f48440ff910f00d2003409c832d242e222401d92192312486c7a45219a4323d4290bc06924222224887803b008248741089216a43b3d4422a8f4ea42f039c0708f0ea423443c01d8041004e00340348139065a484490b921d1ea63d447748f4f0c2a459c41288490d8621ac8ac91f71e921b940fb8f4aa43b485c034910f008200ec0068139065a484490c84b72312486e07380e11e1e07dc786521981c23c5290bc0690895485684f91f6a42744948fb5211889643e687c900708c2400a907d1f70bd600dc435884923d1402631f91f70bce400c24f9008a41b185489851e380ba478a8ffc61703ad47de2f5863ea3e718b422751eba002116c7ff51c39ea6116c7a851bf9fe2116c7f951ad9ea611847a75189a26645ae8bf9158a2cf123c88650f988b6115480250e98c4209e444bc8972265436632987530eae1c342f1507da412188413c88969147188c8604897906e1f940eb488f9f02116c7bf488d8c6a113a444c627089d221e84091ea90fb185c8b3487b808647fa43cc61723e5219e30c918890cb01bc86c486180de43a23edc06f0fb5217e1df907c90bb01d48fb485b866a46fa42cc0652359215e207916a908b01948e1419f833e43e2398c7610e6105960a7816482f305440bc417d82a205f20d9c19f036506e60cf81b8836f067c0db4167829e059a0b4c14f02d105860a7816082c7053c0b14423881a108a212c40d084910ae206842a90470d94430417f82a205fa0bdc15102f5074e0d081d2887f103c21f41d78342075a0eac1a103a91106207844081eb208c07a480d904620323e7c8230f9d1f0e41187c2902b217c40a481b90be21123dbc85f0f6d1e6e40d879a8f2f21743cb483590ba20d23c7c87b0f1d1eae43d87aa8dff223437f47ff911a1ffa409c89710251e9644b87a4902f228c40b408b9146022a402c8a31009215643c8888907b221c41e4007911e001a37fc87d0dfd171643385c490a721942e2455190b61542428c8550aa1206642b8550902f21442a8481590b21542409c8530aa10e3640c838c8f5f20541c647a7902e0e323d2c813071903d63d780f481171e94045478f8f4e022a003c78f000d1e5e3cb80068f371e6c003520b8bb21a7a904c62100ca481e25b9130a38b18b4224519180be47128acc06523210d7e20b835e8657105c19545f3834a4562272c76309c906d62f981b4a24f106c893513380ca44ca3bac7610ee9441e2d291068f2b10543ca4883882a220a87dc41521f51c363b1870c846306a411844878832121a0bac15702e907360d281cc885f10542174435882a10d2334c7650cd11dce3b087728ee31d843b8476f8ec21dba227c417089d0bb60d582ec89d7106c275418b82b2062a3bbc7610eed10c620a8430885b105421651d58c62475286ec41521b9421e2c79086a40b017c0328f48a4070e841cd8358a3e304c40ed80d684df01a48e541d98c2e06848f881d884d309a41c9826ea40301b4043426384c60eb28ffc16b022a47f600d80b2a3f718b4866519d88e2105c291835ea307197c34e50e782ee066a417c615233a439c8ae449f8c0a127a3eec1a10c2a103c8ae8869111e1f74417918303b11f063e0838d10be20628fbc0f723ed0db639e836c8fcb206c3f251f987ee066a8cec1a1081e1f7441781d9233a10fa8fbc355027147d601e910e912300f4426c06b010d209e24284a88a2b0104277c067010d10f600580d4885320d442e88710dc618fa213c037081e21ac4348891111e209c4178427085210fc21e84f109de16742408551109a14528f9d13723e3449432050f380d243ca8f7d1790c7d04ee318813a9083225c42047bb8f760ffa8f6c077215d47ae381856d01fe13aa8f4c40d0851479e0d081d8a36f068430b91b6a31306848e282852311479613891a4a2ef06848bb484d909a223442a51e38c2e)) (q (ReplayFast.packedGroup 6 0x10401f9055202617ac03590df0a2a42fc82e50df8072115c0db90df22b91456229847108ee417482a915d0072145443550b3905a1e740db50af8da240427fec16b032d3efe01f80869f6b0e6c13544f189e23efa226c06d089913c610690431f6a13c47d882110406418c8098617221617b47fe507da39646dc0348fe0a02347ec832500fa0ba01b486a4fb588a60844831845b08c24174917905489e313c482e806d08e246ea278c4f11ed6017c0fb901d1f6a46ec10680690422080c8218fe120c6404c2f6845b201b0ccc0ec4fb588ee415423d906309e23dac02f8453096e372a28ac7d3036d13c610890630a2a4154230851520aa0844831900d09e23ed228ac4770a29403630b8fbe9f6b019c043821103ee418c80e8fb5201a3cb400d806708e241748b38f4f104940367da8f2d0406404c01885ed041a410c8b3882d0f3a442c0db8fb1200b0bbc17f90671fff141408d4ffd8fa621ac3204feb8036046a7dac03b011a3ed40fb8203203a404c30b8feb20aa11847f34feb80ce473c2f6861700ce18fc4348f4f20ba11b40434fe7807217b431f886b10921f4c88a9111091208cc8b44fbf83ee40727dac0670d9e1b948328f59a06a3d5e14b91a489e300ec79686e1101d12b630b84f0894f129c2ab84ac9ea71b0c7a791590036466a7a8c62100ca09ec25a88969e9f18840328f4d8d863ce687b81d69e2717ac8ed91669dd30a74437c62f2179203e90a916686db0fd41ad425b8c2a21ac434884922264434262913080b7016c0358f1304b642bc7a8425b84b63c4c02d81ff1ea611dc7a785eb08a618540fd8f4d03ee3d2c372917f10de203c434911310d621240768ee9010a0db479c806310ae3ed47ac84c50846443427680371f7d0db60768ee90c2a114c7f384c52262001427691871e6213cc7ab874f1eb210ec085836c9fd31c7c2f1436d87fa0db27f3c5eb084644342768037230e3cc27dfcf3102d6046408b82e3003602cc1e5874f06453c4e02d81ff1e253ee612a8f178cc6223a789cf1304b6114c78b84771f72039c7f94fbd87da102a7ddc7eb0f4d3ee602f84b71f6b1854898911310d240246e58fee9e931b943678ff69e2f096c238805b03ee4862789c1f700b5141e28384349e23174434e4d478cce223e047823084c7095413148198b5e137488c478f891a4432353c5af032d19162c3876e896718b4858425380c246da02dc25b08f6096c229825300b63d4c7f58ff31e26109602e907c80b7094c12d84b308a611c402d8f491ea2018444787dc80b7016c2128fe31fd21b9425b86448967094c259825a89e3478c37292128967020c22984710d4e351c79c8f491e963d440d086170dca103c902864310d621a442486c3222645640eb9133087e0cb413984af0966439409c8f3101e611dc7a79167006e483c3c984f109c21e3c40c46a7884a3f8c7f486e5096e017c322c6152459109621286a71fe110968f186e50d861912129c25b08a6083412984251ea63fac8008f111e2711c48034f11896e3f02786c16b02311096129820d04b6114c2128f491e9a018419981d9111f17a42f58f10884b094c12d8083084a223c307861521623fa2447c4771fce17ac02d84530c8221a48898471240e3fa2212c20d08a6185c23b84251ffa11c47ff888f2411109630b805b08a646dc3f186c3106a21a490484711e2d094e106825b0106114c1298d471e723d247a98f4d0c2e11c47a8920508ee3d3c2f5887903b20cb409c80f71e62109c320435f89da461a129c25b08a6094c7df8fb50c2e0d7c7de9209222621a423b8f151f750d7e106808308a611b48598fb884a7083412d8083010a114c786835f1e26094c8038feb2002401425b805f2412219c8c48831201a0cb419a88490272404407b8f81006e1094279874f201d094e1298fe91fce12dc02f8dcb8c2a44c4447d11310d23c52129c88f00ba094c09c832d2342479a129c05d0036056c07e80f72342479c19681370d4e372c8018f7f0bd600dc320886b030621241299115091202da8d0c7e30d8620d443492091e2f400c78ac6e123ed3c4e23b825a884b10948f48489091a1794805825d0dd64682786c25b08a60d7c78b847701c23c547868f13241217ac889886922b93c5e0708f1686bf11c412dc35f04b601ac0fb8f4b237203b4774517f8c7e47dc2f48f119e9e45c47ab425b86be07fc908825b06be45fc02d806b111a07dc90c84b701ce3fcc30a91b922623c3c4189113109221a48b38fef22e23c428b3c03322cd45fe7df806b111a3ef430a805f096e44c4889886903ee3edc804c6e50c850d7e12d921106be40249108f511e923ce442c87531eb143a6205839106ad40261af825b2422402487445f58bea47a2874c21322fe12dc91490e901ce3f8a874c05f21d23f047f6517fa4424862804c21106bd1c7638e8adb0242305238ec12502462afa1afc71d24223ce47a4825b06be488c7a888591eb21d5410b4fe5a3ce45fc21f4f7b8b62062a7aac125087d0d7e38e8f532422096c79c8f4906be3d4430b8061041a3d348db8fc10d8621a40a08f31007a133c8fb863f1e9e17945e9c50308650d7e030806d06be47cc7ac8f550d9e21f41068f4c8e3b488c12d92110e3a2f4c10b80e71fe63fc47f18615241221648898ffb10d21d44788cff918ef17a4370863e97a7) (ReplayFast.packedGroup 6 0x25c123417f824e1df4837817ea47348d414552378f4a201c1a052358f9a1fda919c1cf042d48b630586070eed48ae16b836710370c243fd88031022206c2a784f8a453088c158824ca44b19e4910c57f0ed948761ea90a8a42f1fa43fe9216a4370e1c18452198cae087a90bc24d07160c2290ac7290ee5484e0f39154a4231e5c429520f8d1e1a0c2f1506387a6418a903c1bb064148161708324a3e3157425451ef8c0a10ca8f5c1e106ad472e2b184a8a2ff0f4c863c5870ee542660e78342a0e720243e450638b0e407282ec7c3108d410e0dd8322a06b0e64192501d8d2642a2809c63108913f9608281649fc342641844fc3908613d27d8c2d710213dae17c824e9eb30edc2bc80a5021a05a27abc4870ad93cb63d687b29dcf076c14f4eb180ee112a239c7ab0f95015602a847300ca018c74e447380aa3ac40308ea280ab015402b80591f85084e2399220841f01bc83941f58c42075a029c1f500a63dac7969035052e083c8218f6b04263b9c0a1917e9e5b084c0778ee69dd3142c3ee41f583ea3d6482e423981f20bb20fac2131dce418c22f81f50472404a737c0711dd11f760c0806f218d090e09291588473084c77391cb1ed6084c773820103da410c80e8143028a3f847d8806f1fc907d683185ed1eb241740fa8f6b00de3f84038901d04263b9c22f80590fb907d61098ee720c63d6482e845f0c2a01647b582431e5a03a40fa901d04721f44361911322b210fc28581251ea63f820fac2131dce03a481a8f6b00a63ba414e81f52086050c7f091f110c1090e10981ad1ed6014c0468f5704320a7406a4239a0c6084c773802d033e08e412182330bda06dc0298f6b206a0a5c0d680bf0d5239bc0e78617043647ac36188690c7e1b2420482d2a3d7185c02b91ff23ce0b5c1f087a785161fd43d34f599ed601cc02982131dce03ac0778f591e59460626784d52301476e03991fa827b060409e45f589e617d27f2c0f70c42084c77380571ed606048e690b90a160cb47f251cf80ee149409c51ab90221f9c1265181a22a4604899451f8c1a147a8cdc5252161455e1d691478e0a0bb283ec047085d2f4e2348bd28dc71b8c8fb50658c1a013421a4f6b9ed6084c0728ee6a0ab117c8ae451f809a10ca029c2131dce014c8cd44f18a3e146c2b6405389e2418c1098ee708ce41541098ee700a201540298fe123563daa82ac2131dce472c278906322ae404c2f691db20fa4174832861104263b9c36780e50c7e3dac435886900e61f4c361819f036e08cc177887b1f62051482a9043228e07d48e7515784263b9c8ab8fb123d63dac0a280e32086080481a51eba2ae3ec483e905d00e644ec82ac2131dce04fc82a5157808a455a8f2c28523fd476e1098ee7004e00b401590131f62455e1098ee701ca03bc7b5903502d6095c8ab51cf84e247fc80e507d84263b9c02c906509e2418c308907d1ed6219c8c8901d106a21c4071903503da404c2f68640a0fb084c773805920ca13c48318f4d0bda03bc8099035040241f48214f4d8c221b3c25a8f4c89e3084c77384f1239703bc81a51b380de46ca8e1c04b244940462fb9010a2ef186c8bb51bf82d6455a8dbc50b2161468617f91a0a35b17e488a51a18bee06da278c2131dce13c48cdc0eb1e5945fe86b8fe08cd3120c334511985c20d6a278d06504263b9c10781f92086407402b814320fa3f847b5916520ba13c443350f780de469286fc16b016541f604682131dce050c0a28fe11f620604021816b235941560c08fe0a01f0604037913a8a2b09c444b44f18426117477344278b5e0672109d00f0426417403684712371084e213904309e2185410944f1884e410c27882138426418a278c4f1206a41f428a806b00ce40747b591e30d8621a48334515a01e00ec043907d201e13c481a845308ee4154833851510d240743618065084a075c8f28f6aa15f10f404350678dca116c31f500f9e5a13c40769034a00b11542124f4da3de44c2448d115213e18fa28ac46109e2224481a44278a2a4074213906308f63d34310900e9e9b40147a65011806208f48885005a00a404c2fb85f920214016213820b20c53d3621390630a2a40747a68fe11fce1f7c3e990050416404a802c42720c6401482a9171231e419c7d88301215d40162789035007243dc0db91111f620bbc17f823d20ce3cb42828f0c9e9b109c83184f1206a145480e916520ba01947a68f6b231a1f7c3e990df20aa082c80990f700723ec40db803d01ee401287bc03705fa06da86fc42720c645c48c790671f62082c1809013215f00d40db4f4d884e418c8b2905d08f6145480e806500d213c481a80870016009c01f803b20263cb411e91111e9a1f427f3c0610666479a213c4f1206a145480e8617084e41740368471215e41f431e88690d863f9c0308fe1217f1494911507d8bd617a4808d05522e2419a7f3c61703ae09ec80844278a2a407430b84f1206a0194213905522e211dc83385e920fa3c4e3618869105f1b8c31e44278a2a407403286171cde17ac22b915d03b20ccc7f0842700d220bc07b8fb08a2b13c481a81ff20c61454229847108ee417482a861511231b947898f2d1fce372c02f88909fcf13c481a86e50c2a12dc448cf6b1fce07c4809484d9086214228ac1f12026145417e88911f6114560ff9063109a))) (q (q (ReplayFast.packedGroup 6 0x345e1d3839d1a2d346e076804e8333055c0ac81989a331c7c3b94d178542036a59bc3730649245e1ca855b122d2c56024926092d30cd41fe8968938f33f422b8cf69293119c2308cf6926f21ac31e49358c5a1af248fc059087d11ae32f9128809f11ac6ff804f123e24d42338cec926b01042308df6923f11ac6ff804f123a009c68f856b02ae156c48f8041007e00f46fb8dc11af612948b3848f105a1e740db8105010a299248fc1b51a3d24762f585ed1bee01346e049138c261902027c46b1bfe347c02783a702b60e540ae8913004a06940d385cf0bba09946e08dd1006217b430b891d123e24d431f886b0fa606dc49b911d036924de28185011af60c0c70649358b9e2394229845b086637ec298844e923f11ac3708dfe923b347c2b5855b1bee1294230880f0d921a82489c46b1bfe347c20a84171bee37ec3709167109221ac30a846123ed11ae68f856b02b6156c0ae846b1226009420a84171bee37ec252848f08aa26a423d81b4922f1d5c3b94913872a0e9c0d282650bba069c235804f0bf6347c2b5839d0ab6244c6fb84a5091e1a843748e07054224d435b89c6922706946e0839502ae0e8c8c784751af610cc2808e0d06520c0c45a809f12252446393877291cb056c0ae91ae89231744352446b9a3e0e9c1ce846b0c4618a4150849111ca33b2248c15d02b20374248446b88d6013a472c3a7073a05740ac81ff05420344458c0e11a9d11ae2358e070ea61de4708446b801e00441d1856701bf197c86c404f88d6037c68f804f1bee01040dac0eb19d9013e06f8d1f1c0611ac2f88493009e09146e0803f19da009c0da9115104a1b0c0248d7b007e33b40ad8159027e05146cf8df122c604d40f7832d0a4a37448ac8dfa836b114c2328459122e37fa027c55b0ad6107425580df1a3e380c249846b072a0e9c135804f007e01246768d7b036a06e60a28df0836b06d46bd831711ca2c4a0dacd7b083a156c2b38e0d0a1222c2027c55b0ad6107425580df1a3e380c24985f108d6009c1ca83a704d637040dc804f036a244418c8777239238320dacced1b82124c2f881b50fb2087c86d911508a6116448bd0d51bf5244624985f102ae0464276842b105a1e740da41b99b82055c5168027007a35ec082815703721f6486d8911085508f651580a1166d037e11e8d3701be42746b24911820e28b2120c45519f908f61ca83a704d611ac48880ed004e3354020803f007a34ac11e8d19122e34cc3ab8d171a3234ac1ca855b0746159c69d83290a12090248bc19f0fb2436c3c7491181d242740718d14921f124c232911491cb055c0828a2c91c71d7410a48b189e62d02120c4f306062c5211ec23d24ee34da11ec23d0482373206dc15d02b2036a248c0db1a9d11ae1ca83a704d615ac0ad855b02ba05644588e031a3e23946e08245092212ac20a8025034e175c4718dd108d606d46fd87d10c42019436181d704e2036c48e80cb1a9d12466e082450922243a472cd1f1c060e541d3826b0ad6056c0ab855b02ba06948718025095637dc249891b013e230a458c8b1072a0e9c135891102b60574472823f048234640d28025048205740ad823f1a32438c2ad856b0956346c1d3839d213a0a7c68a891704f219e449b49179a360e9c1ca839d0ab60a7c68a827921522522472c395074e09ac48888b11a4a156c2b584ab213a2392487c15b02ba245c48d802491cb0e9c0ad839d02ba056414f890f11ca009448e88e31a5e245a472c159123e246c4728d2f819635642498d149a4b0e541d3826b0ad6056c2ad815d082a009448e84a9098a245a458c15b02ba34dc6928025034a373411e8d37072a0e9c135856b0ab622c425489169163055c05088b088d74334236846b043134961ca83a704d624446f18d3702ba056420a84171c7a394c019862100ca34bc6e6823d0bf2444469287d09a5f462c730820b1a5d3496361918d1a49462e6f184171ca6105471e918b21b6459a8c5c0650c4205740ac87e323c634960eb918b1ac924462b5815b0ab605740d38025082a12ac4888d371a4a37340f88d2f81d23412692c157047a34ba488c55b0ad6105425589110ab615ac20a84ab047e246c692848d1a5534960ab823f1a49244620b841502ae24441208d2f9236349605088b29223056c0ab8d2b1a5e34642f881ef03e207cc6928cd51a6600bc23286db0c2a18fc435884923d213b40a281171a2d243e0ad815d1222243c0125277847e346293ac223049a46ac3f388a10fde1df419d82888e63162c1e78730a4e702940b352718d021a342f1526f87aa164c92590a90e3e496a936c6550e8a110c35d81df0c6d49ae4048820a4d31d94332856ca4cf06a40d3829ea4cb15dc7f25263825604bc0125261863e122a92fc22d0549497620a84190945496e345867f0bc5496634884aaa4af15dc92952558c12470c2198251815a05d2125c251070a092a929c3bd013e059a928c45508c63afa927c58d0e4e492a187c23f061d49360f0835ca23f15ec389876d223e4922925c3d50ee5492627084f8a43b164c90e42ad87660ab4924448b8c160732153c54d091613da151c2a707360a8a924c2230499491e34884a2a48b076c1ae52438d6e0a2a920c587215141de35b90770ef948fe3898308a47b0f24854417f8b4e0fac39e817ea47747544468358a0df) (ReplayFast.packedGroup 6 0x3d4442c90e11ad6197c472c62b0d8d20de0cf842501ce20b61ce806b074e019c14f81591bf6353c22d84b71712031456b4425837239340158d011bfe067c3608067084a039c69d46c1a372013a0cfc1b908a6239449c84770d82067c6ff8e4d084a42740738d60884b01ac0338ddf084a3582360c0090076013a0cfc19f0a2a055c0ae882d122d067e48b84530a2a0e9c0ab8561073a159c0ae80b3016a08cc2448689033e24ec028806b00ce01a4554829f0d8214ac02d85ed106e38cc6ec84251ab124ee0ab815d016a1224059823312d617ac41b909d127525ae84e896a912f019444b419f9b8237dc01c819e90cf01944334939837214540da8d3f08f924762fa83032165239647281b9036a145423e80471239239647289178106013a472c515007624720dcc65b00560e541ce83a31aa606e40f989170eae07fc0fe832319da34346728cf108160bfc1fe8bcd0efe2f3a0dcc515114606d4472800902ae05740dc8233016506e628a88e5001200ac0dc80511272127c0338aa99a6614540ab815d016609845544d338ad615842ad85671bce390472b900521c12aa649d896b11ee1f44361917701ce352a4b5c0e71ab124ee0738d48927300ac28a81b5093e25aa47bc0390bf24442472c515009e127c0158d7a83730e9c1ce82a10746159c6768dfb1c0e37440dc8aa9009e345c01d8d4f11ee239425e8285127224ec86c4aa99bf60194703815900ce01a46a78d331b3e12f414287e324622aa26a9c5150dd200ac6a9804f093e35ec48e803b1acd35ee68b8d7b1bf6381c6e88df71a9e019422a88669af7013c8dc896a9acf33b41ca839d19fa342467b84b508aa07f4678840b07fa30fa6a9c515001224740da496b99fa342467b8ce708aa3d4248ec15702ba02cc34a80b4911701cc3ce47e582ae0574416402b81de00aa30cc019226906e630c86211bcd067e28a815702ba02d40598489046609846e085f90fc900ae0158753037237ec22e819f1c2203946a7807100de374442c8d9e837306e403980e51a9d06e620b81b91cd600ac28a815b02ba013c01291a91bee118c6e8839d0746222c8b2846f1c220d846cf833f12d506e6004804f008624746bd802b1aa607f40dc4d53805601ec6c3491d8056359c6e681fd1aa60514004804f008624726a9c0e31aa53736004879d009d359e6b385150056228c0048d1701c6352a6b3cdcd0a2a00ac7308d6711471ba445148978c42225a6b3c1cf0012345c0718d5d1ea2359a730c009009e011c729c46308ba38ca6e6cdcd005538f624482330171378e00490d49b9b00248c94d878012013c02288e2805701ec28a81b50056114c24f89491b0d37260d28045004900ae0158d8781de37fa69fc047094244f248ecd7b01c634fa3ecc10b036d1e760ac913a805700ac00480ef033f0394865402b805606d43ce851502ae057407780b3033e42943ec479da27a06d2015c79d082e06d403d8515004e00bc016802b1cd62474234849e923b37246c3860704c2073418a821c8f3b06d4077879c905b0984059479d8f3a37ea3ecc489094244346fb419f8a2a08cc130819f1b811e7602c851502ae05746e6851502ae05743ec80b501661224250823304c237dc8868dc1105a1e740cf47d98c2a055c0238045123a37dc6e08de3017208cc0cf87d10fb2444c86d91311c43131488a4de3808e37dc48e861509124454412825b222647dc26791309b9b009c017802d1bee37042508261017536c636191131eaa45626b2c5eb222934de13886c69a67186c8bb81d7050a353a3ccc79923a1346e0638d329a0b1bbc2fd86a091ef056c0ae85db0bba0092360c62b0d8120de01c87e5a35a20b43ce91108a2b056c0ae8dcd1a6e14546b28d05082a011c88f91af1ca612dc87187e5106e00944d582111c7920de88f90e3106e08447304837a23e01a46d8806b1bc6438c28a8d65235e394c25b845b1f82083471047e5a23e34143f280831a351f9622985151aca46bc72984b700be447c68284791cc2185489888370fca05640d388f71bc603140eb50e39b9a34dc87183a7072a462a8d7cd051b9a34dc023911f08da01b447290cca23f145488f4e6b82b605740d380790049380e01d80b49a0b156c2b584a30a2a35946e68d37227a00ec0728d048a2b472484e80711bc646bc70181590a2a0a5c06b45159ca61884032909d00ce341422e81591cd612d428a80d6a393373469b91af1c06458c0ae815900e60afc06851afa1c6373469b83a7072a0aac8c5c26722c715ac0ab855b02ba02e405980470945438e6e68d370ad6056c2ad815d008a438c6e68d3722c635948c580e71c05462e022815702ba462a8b1cdcd1a6e01140ab815d22c6380c8c5c2570165458e03380ef1a09447e68280e51ac9438e87184a3227937366e680eb1a0937360708dcd1ac9203e230880e9c7b116c7304e0d8b4e05f206dc07301b537c62f3863e9b9b019c84e4d3b9ac2116c6ae4cd59a7603840728cd49a7733640758d149a6715ac2b0855b0ace438425a8d5c9a3f055c0ac819491631d6c3b940df802e00641d185670c46037a0dac8b1036a347c0778cd49a3f03b40da48b1836a013c03380e701da34520dac04f1a3e22c403381b49a5f0ff44bf4d2b8216447a692c46d23b5346e0ad815d082a0104012404f809e427468d80e71a29)) (q (ReplayFast.packedGroup 6 0x4a3617081e31a2e0c843918111021e483c89c8266a44f42141d083209c671634719473b8b4e442239bc7370e761e449134225844a1ac4144428d81920a321a3c1250e7a0d1a896d12d0e354a2e1718322a5131ab491c5287953e3b9c58552858d26245a941c7bb02c14a060d6807b043d49fe3358d52a4fb027c0a7927d048e06b4190832705aa1cbc4088cc30f722f3a93ec14f0fce1fb4408906b05aa2f3c192872f1985022e0458246a4f71cd4354877ca4f31ca46805277812e028c0ba8591195145263969148a4e71a541345261899e32ea92cc4c51971495606b8f5aa4971a4c90e5241a3321f62918c1ad064537c634887749acf2d7c6f88d6719b9489634a8266a4230ed43ec4df197622d7c65d82231be147fe32b86f2a3e306ac83d45538aa647c28f2c399064147863b2822b075907261e581c90e5a0c8a773c5a71dcd41be1e687e90f4a367c16a906f194d47463398223049147363fa828ca207440c5d74fc181623f02837c3210b2206b48378174a3932c2c6ec8a3ca2c7458c59251c78cae0b340dd8216a35f0b5440851ad87ce05f28d4c0c918b1464e1c5834aa167033c859425182220942258c21700d6087a045c1ad064100b606483e104460abc1df814f013e37643dc87bf0fde20443d587eb050e0a2c16e82df01e20934123861b03a21acc2588677005a022c908518d80e203528c5c2ad23031fac3df51639bb229628aad09d0bc6088c4a0514983860c9a89ad0230ed2409a88fc10f02220092888c3cd2291441e270891ca207031458050e385660aec5d750db8086471a865c3a107260c8a859c0cd004942c6618812315894296172870c8f331e642fa509d924a24a42f15093941a28442f150898ce62d126ffccb91bfe2c0283dc2e30049419e396875ea087441c1f39238a00b15ec44a876c9fcb131462c4fc18b2205d26a3c3ad0ada120c24282308ad7156c2b591630951024e6a38231012612a27aac2b3056e2c2a7a6c6550df13c9617283ac9dcf03140be4e6b95121f6464d4e619cc22e7c0638aac9cc303140648af09caf011c21a4e4d803604e2383c7070bc5390606385a502f938f615d82b716b938ce08981749b3f19e46cf4e11845619a2703c3d1016209aa6ffc0c702f937ee40e83fe9bef06b410b417382e63c926f8c0c90515379e09385a102f5378e2b184a29bbf08b44984dd98b06494a6e8c5e31b9607a41ac4dcd8eca198c1d64dcb8e861d1c2f14dc9824a052a6cfc0a30499361e0d682d5064535ee08182d50649354e6a78d529ad70a2c6b3c7ef103935860ce816b06410db6170836c9abb0f2c16181c91ab3089c1334d53858e1bca6a7c6b90d76178a6a5c4db2301352622a825a95530b1c554493b87de24ea06fc45b01bd151e30b8df0854f151c1534d4388b63d3269fc4571b952cde3978b3699b3182466c49ab858626aa489c5e91225067e2fb819e9a570eec6954d3b8b1e4962699c3b91fc9345e1e590429a2301bc8e6415580ae47920a9c05d231903d60a980f4811705540454cfd877a33f248bc3cf122d238e1e088e283eb01940fa45f5806e17d2686c3bf24492f4e0258bd28277105c09d485780c6215a2b3c6070acd15861898560895b18242564d0987924902680c5932495223603c888c8be701342f94cfd8b0249ca678d0dd093e099259bc2e102262cda676c57b020e0f040b24ce783b64552672c7430e8e49c266ec3b3056e0ffa66cc42d0b2249525e7c57d24a51f662c087d895af089c1e8826504ce02ac05380251553077410b82150dd2019c15149c79356178c3b182e520f526ae0ef86bb212d25ae881817a92931684091817a92770b24844840a92730f94849493187e63b9a48ec4810af2154248bc7290ee1238e2c1816691170e6c1c782cd0d2a09aa41bc07103d520b634d87748fcb16bc0cd47d98142059a3cec321021e44e2360c32f050d159e02282610399127624b849d0ad90d26301846a868f0d241c383468ac303e48a3450780ae47fa256c04b0a0d109603490e482bb056c0ae8dc88373197c49a419f860606da06fc0651e99036e1008324805700ac0cf806d08e21b02015c19f082e00ac28a8157036a33b406f845308de11a46808cf70dca17ac06d8e6b004e010c0228cdd19ca24746868603037221ac8f0863f1a12184c32f91290e0234420dcc8490fa6443471e88f681b711a467b846f1a0233b4372845319ce185c25691f719b221a403986c3037218b406d90b104e214940eb806119c106e60398d1681bf037c01581b50a2a127c0cf81b9129234020dcc1b5082e378c73587e511c5037e01581b5033e14540dc8d011116378c66c8ced082e0e9c0ad839d02ba39ac673829f04f224c401280df1a1212e45c441b9805614540da849f19ee33b40cf86390dca06e42f580090fb221ac8f0863f1a12184c8f985231a2106e60da84170a2a39ac3ce419f8ac200ac0cf84250a2a06d424f89c719ee17ac67e861519da06e4833886b10d2444c2b387d98fa621242f58027008601148f48cdd0fb233922b3c02b036a14542b38051226212dc66c80710f3b1f9410c45678ace12dc3ce8cd88ac3067c2b086c08acf056c0ae89ab135a00922b0c425033e019c416856101ce35722b0c19f084a20b41ce806b074e019c14f85610ad601a428a855b0ace20dc6a58d4308b6) (ReplayFast.packedGroup 6 0xd2a28eca9f0b4e126c37c86a9051e1df40bf80d7066a2d5c28e8f3ea0f3195c3798ee70d5248e2802c2d1259d39ae5d88e6b0cd6071c58583bf004e0f340c682d1155a1c3c20583ed16ee1cbc39d8ba5200a1f1a735c1c7004e0f340c68e6b20f2025c7198ba50af62c2c0518b97012e0efc556870f173e035c73092e5048a1db444987c525d30fac72052e58b2205d458a82d11e9541e6168907888e711cc07850799cd6009c1e6840b031a0fb45568b770e761f2c3d59105171a020473080f09cd70aac9674027833a39ac83c8027079e1dcc2c78a7925ca135454952e78fde46ba972c2d120f20f3c966c40b07e2065a918c2b3055e2cca735c1c724624b3483c83cf004e1cc43b887730cd6163c7358b5d25c713545a252e18cd619d43bb858f172d4b369188baf20f20f3c01387730b1e4a6e26a8b96a46341e41e780270e621dc46f8866b24624a6c735c3bd013e0abc1118e6b23034604126529ba0f20f3c6f881c724fb2d142628b4ca46341e41e78df1172e13145cf5079a0f2067285dc1cf06b141e683c90bb05b946be6458a80a0f3067494d83c3004e071c85d92d1235e0b841918325035a040c83c8b5f258e0ef49665079a5a20f0483c87bf0fd64b4c04f8223048d46be0e3929b21764b441e1802725c2088c8d78c3907c2027c1de814f24fa040c0b087b90f7e20443f582d52462091a8d7c223013e0ef40e392d1029e37643dc87bf0fd6091c42f81ad186e0c8c1f091aea5c3071c85d92d4a5bf01ec040821b0cb62cea966c223259a058296ec77d0d6e2d3296cc3e10fde0a361468b4ca53742ec96552618e96149c921c5ad031547261f892d8804f009c0ce515f9916316288bc6570de1322e1f480c92485009e39480268f53020459d4027a176009c16ed2d71529009e85d802724c23332013c19707e2472485d915f013e0ef4111814f038e4b441e1870f05de160c6ec87b90f7e1ef439787ef0fd6210c42f824d048e283c5058cc1253619dc0d683e92492204466382d50642009c14387a9039e01ec040821b0cb6322a013c5ad017e030c060818b026202f4950802705ba445c0db515f838e4b52686c3bf1a1a457c6cf50bb85a242ea96dc5ad0262062a85dc19707e242ea8e4c19707e20f0c38781c725b24722357c6af20854b66168840a9cd70ef45e78e6aa5af1dfc54952d596be4b4e3bf8b5ca5a30ad41578b5ca59f195c37d52cda302091a360c7c70f961e943fa86c0a3932ec451e8b0b175e47242c183c10ce61e763e1879ca5974a8c5d852c9813e1ea22fec6030bfa1bc2963cb5f013e2a52962c14f0f814b0e3df87eb04953a1e0758e869ffb1ee41f487c51dcd071e0e38ffd25863402258c0a704ba12c401252c38e52071a7fecffd03394b06319875ea57f13844b5c5a112d54af611382bf04cd3cb6796814ca56b15f495a52bb81b218da95ccd0103394ade2be83b5256b041c0b25071a0e23b9a7fec3cb05960dec20581bb06f60b2c1e5839907360fc47fe52b3974a28f45d492b1820e4922957c3ef0582102a956c5d50bb61af294ec0110046045a94dca93020e330275cc3f10815058e05081629ac30f043ec47d59d721f222dcc3c120f1071e0e385b92535071e1bf85b9038e0e6c1cc83cb0376358484245b9838e10040e385b907e20e6c1cc83cb0fa9139e27387410e4642923eac1bb1ff916e620181c7a53a16e495689971336071c3ea929d21f94ab615f81c68fab089c1e581bb04ce19ac01587d4a53b071c16083cb20f70dec205507585c20d5a7a0c08102953aee3e480811d731ed40a541c786fe071a3cec89f0ed918a675d87691d71071e94e85b9079641ec4cd8997038e06ec31482e103c20c840ce81110f3918a683d819b0b7241ec5c18c0b07c24a740e381bb039e3d0410f8629217a01c403a818b0b5a3164630873d20ea0ad432b8c66838f16e483d92ad1816066c1708357132e266c0e352ad8b7241ec5c1929d037608540cd8f41a44e16e44cb899b033a1e74033808300da01a40c58c450b5a316463080c9087204947a0479d83760f2c3ce507ba53a0f2c205479da0f642141d0879c9d0b3a140758eeaa5573a140708e78a4ab398492a52a99eb621947e2522783760f2c01e803b244d4a9e1d6856901294a9600580d08f53238c3d480f0a5471dfc5d752a18efe30da188c311075941d635b85a3051a41d43be41c7825a04a40ce81590796071c89c8025075a029c2b4929f830202520e3c3cb038e0444190529d85964a6e16690fca0f702ac83d52998102311294bc06902714a561ac87350ef947360628ee70d5a47343e5507b879605ac053907b06413ff61908ffd2109271e22986408fab1f5434189c6a51b087c10b806b03d547ae10f821710df01ac4375029807a0c9a2dcc3fb0b7135768f085e31b962b5e0f1835890ef04b48f547d7900a1ec22dcd0fd033a055c1e585b9044e0b0c3c18a13142e1f540dd82670d06271c1cc837f15ae043c19047d58d1e357233ec0ab04c916e6364819d079608cc17787831426285c5d882b303760b341bf8657238e087c03585b906d24a3461c45b99fda40842f681b30faa1f5c3e98877110221ac31e85b90b76183c30986110cfa1c6485e9029204a408c813874306910a3635b828ca5271d24098835aa52304841a2528f80f6020410c86591919)))) (q (q (q (ReplayFast.packedGroup 6 0x31648598251098a314214cc6472581022e8fc928725ba0f340ab8027038e0a645098a1716be30e463483d907660adc0cd83691be633741d6881f104208843f487b501163c6c93b81030222043c8598f5b01ba053214cd1f9250e4b74013819b25e6497c14c85df25db173497c4299a50e4b740cd91f925e60f34192925f004e043c088889302ae0c8c0d290b30d760a642e5865124c3498483342998d760c8c0d291970bc6195c2738f25045a0a642a092ed0049497e97a83cd06460694192810f0222009c859925f0546077401252f3a50e009c396872325e64be697b92f51a9d4bde3c18996a5e74b749438027079a47e40ab919725e64bd63c1899aa5e74bc4391872d0bc6191c37c51f9a50e47e401352f18352069c15052efa0463fb41228f1a8e6f132c39b52ed81060872975c6070d3d4b960ef82a2a5bb4a1c0ce52ab8e7a1df2949c2e10e5a1c8c6e851978eca465a947c5d10d3d4a26096812900494a1e01383c3218949f60988b569e4b1d8c79252318086011419351d1879e48528d4d14f146602845a24e85a5560394742514f813e453a8c9c4c5195109462c883cd04a1009e1bf8026a223073c1ab50ff8f923f4e3da81489b9b0fd49494d8793a6275c0124d6782ae42042c889d691271cbc8884877955a1cec5bb47f796be0abc5d840279126009a3d1c185110d044e1fa8358804f044c87e8fd3004e1fdc0e381131c66361c11183e90f061e8c65d47f79fa6009c08981c71c66361c11183e918b21e8e06485a320ee1cd4189c6570ebd009e08990fd02261e8c6348a1714263f4c1f481c7004e38cc6e68d8704460f3439187f70b2243fc0ba83130222043c65d80c90d6e168c83b8d670e6a0da461c83f506b221dc0f1802524e2209a87fc027022631a41d983e90446071c7198cbb0d6e322c6b387f106d21fa461c82e101151fde65484c51975022e1e6809702d6022a3d1c1c7004e044c7198fd31b0e1c3c1118d0d0f461e0c397870f079a317c628857b0b2205d40818c5919161fc4420924918c2132c29b8c448f47025c0b5878304460efc1e691a918b2322c11187f10fd2091c0d6832105c2302c1f485a3191641dc3fb873d0f463184078853725313f4e7e98bb0a0df0fd443b4fd382261e0c5c14f55851e3b9a719cf5524622e0a6e6c1130335361e5998cb98f062d7a44dc2230d5d044e0898893a4f2009a0becc8b1699044e0be8027031a071c96a811317622c0c360cccd06770abc11181a387d203140d14113804e06340be90ff004e0f340be811306760fa40e392d504460abc1df81510d823b9c3e387e90f4a361c8e846c184460abc77387cb0fea24da19dc17d2545044e0be8027031a044c16fd0ff1605044e0e3817d25aa4b2c157822307d203144498113199a068e9448ee6822703141f481c725aa088c15781510e1e009c1e68157077e068c1708ee70f8e1f2c42087f5050e073c1ac877f20de040c0898cc10e9215ec9248cc683474b541df80c507d2088c15781511dce4a843e387cb02421b043d287f505aa068c16f82870676226c3018dcd0d3d226e157822307d20a2c143861b113621947af8673126f322c65c489b9fa63f5433986770cde1d34507882b126e3f42449c0c507d2088c1578ee70f961fd414588930d5a3332449c3e907da3b9c0628223055e05441df92a102421b0420192a8851f1f341c6417d851e009c0be83cd031a224c335889b155a2c0c1578223077e0b442058399064606b41248e330fcd226e449866b051e009c0be83cd11360b44205839907ae0fb419181ad2326088c77387c70f961fa43fa8249077e322c65d519396ee169c88486570ebe1f3439a9079915639863be86a90df1226e449866b051e009c0be83cd05560abc2058bb107320f5c1f683bf0b4e0c8c1928b770cae1d7c0d681030242442439a87c70f921fa43da8809028e01ec074821d049e073c8c94893851e009c0be83cd031a226c4498aad04460fa432b875f0e6a39845788e6b8b4641da449c027079a06340be828f1136224c11183e9018a0b4483c4893804e0f340be85a707d60b4420583ed1125226e15582af08162ab41eb83ed0b4e224e5bb86570ebe442437987350f9a1aa4455877c851f071c5858027031a2a7c1f392870f9a22ac2d3817d0cae1d7c39a92dc82fb401433580271cd6063414782af044605f458183bf1136224c719c7ef19162bc244dc70f0eda15ec3978af682fb009c1e68e6b038e4014335828f04460abc1f4870f018a05f404b80a31c660b4477387c70f9622543fa8287039e226c2c88175162a195c10b489b993632a42bd83bf0ed905f60628223055e0fa40be8ee705a21f1c3e587e90f561fd412580f1050e06b40e7928e82fb0efc12687e70fd61f1444d817d0a861db2147ce6b004e0f340c683e9200a19ac0e3870f16be2a7c06292870f8e1f2c44a87f5051e025c7198b530af61db41c280ed051648e635482d10a3b195c37c434b842e087c03590bc851f39ac013818d07d2071c94387cb0f562a7c0628929200a0a3c07882d100f6020459d8659043a1be43918348851f39ac01383cd031a0fa40e392870f9a22ac3e488090f961fd43e38895153e03145af90050cd61c3c0ab82ab08160e7c1f68b2502421cbc32b8b530af61db41c2838324fa164428e8175162a085c0e7828f0ef2) (ReplayFast.packedGroup 6 0xabc0138a4b11a6235446888d7077e40846f7830f1276042408582d905ee0bec7f68d0d204e17cc245901f007e01142f5842b1d663c6c412807d0132001a187d2671f12453c08c8505226a33943af427787e209da127c02d023a37643df87eb013e0efc1c0802706860b4432b87a916d604144ac824f07120e1c96e8dd90f7e1fac04f83bf25e60bfc6b3424f85a20efc04f8dd90f7e1fac32b87a9020a0fc420583910f7a1ffc3dc88a1029e0c3c1278811046a0c346e68ba90b3e3722127cdd90f7e1fac04f83bf07160bc4960824e861f04146ec87bd0ffe1efc3f5809f061e0cf24acc09f24b2499a49bc38b05e2091a3d4c2af04464b041264343805a04746ec87bf0fd61ee43f7809f25960abc111885f126d04761c0811c851b076c901817d248904761f8811d161609de162840b07220e4c673817d830224c208ec027163228cc1dc8583029e0fc41f492d305a2195c205839124d6373408287b90f7a1f0c5ab88a10f6a1ffc421889f0b3e09dc3898b530a7a1ea40a6811d05ea05f213bc59f24921db45a9866b0de61aa43be873506b6047c29e87a9028d05f645083e9102209dc3be873506b61d7c08f870f028e4a04186411d804e2c64519926b0f721fbc08e838b02f904760138b19146649ac3de87ff0f721fbc45081050cae0fa46e483e9004e2c6451983b9061a06b410b81cf051900b61c0811d005a28cc969802716322c9416b83b905a2195c9358367020a1ef43ff8309060a1c3c0d6928d0ebd00b608e8027005a04741c08343077e2ddc52c9163055e088c04f87bf0fd6217c1268247186e19ac0d6865705a247ac3794343877e04741c082d7068628f4157822306ce0b741f082d11bde24ee3d287f1235d1e760d6923286870b5c08e838112b20d9c965833d8cae0b4496e4237877e053c3e08dd8823b0e0408e8b25004e2c6416b8a3307720b149358367020a1ee43de88050ffe0c24182870f035a4b4c32b875f042e0f9439a9098823b0e040138343177e0b140138a4b1bb21ef43da87b91142484c1f2865717d6168c08e86f90d521df439e833717f214c429b8bf317b2041c0408146823b195c0138dd90f7a1ed43df87eb0f72027c0a783bf058a24ec08e8e610f3904761f288a1004e19ac11b9105023a20445ec86a901021df419e814a9cc3195c1f282c511423726387875f0e6a398249dc657058a256c4af9267020e2fcc49d90270f3a1cac390927e92770efc38787690ebe093439a838b12750d0e1c08f6b14b24b5c1b382d7077e195c54085a31b920d0c39e8a8f0a6214dc5448a6d02160204184814d24bf1edc4014343858a2a042d1836707ca0b5c1df893b0ff60c1c0d68217039e0d0c40488a71cc137261b382d70e1e1c4c3af8a890e6a14f4298893b14da2a3c3d880811b913dae1c08f6b24be0d9c950525f9bb21efc16286570fd61ee4450809f25da497a979c09f0f3a37643de87ff077e496411f830ca5db0d9c61285a30cae0efc38782ff0ed21d7c12787350712398292cc09f24b2497e960879ca4b30bfc92f4f6b87020b147b58dd920d6027c0a783bf004e041493382b9186e0b5c1f29259046a0e327b5c2c51bb21ef43ff87bf0fd6027c0138657020a4b74933830f9ed60efc187879c9ed70e2c1df87691ed524ee1f2880511420d0c3be81cf0d5224ea96ecdd90f7a1ed40829259035a087c03d814ca58b073c10c52c38e1e1d7a272c2e90e421392148c29124054b0633586faa54f1cd466492938b3e1df2943c10502c149de11a92679e3621ec7c44823a4ce208a91fc10d247d49ae2c18d32a4cf49ac1ff5261877215f408681649bcf0f8c6f35259877649646ec525f813e37643b492c2a4b30414921c7bd0ffe0c12839c03d002a0452093c1270b420d14839817aa18b0b24862495984460efc6ec83e1258900b6600895912ba292c5df8b6b163200b45f5521fa1420c22909c02723f31dfc5ff479d8b060f043ce88e28653007400780b481b728cc95a8b528117036c1944027811649e40ce837b004d429e0048116804f009c1f7808b079e429a8cbc32500920c8a8a8d15124b2329a8c9c013001202da858c3ef214d38f600f8011016538362d383eb02f537fe1f58e0c9bbf2c042d38dfe9acf1da4127472d9a1e1da468341cb8cf2329a045c08b0396009c16390fc868f08b4054921e85cb02dc0ba41cb81160b14013416f9c7a2ccc15c8c6681170dfc0454111a162043e092812115f5022e01392dd250e022c0888a13142e066c396810e82231e0c0e5410f868e0b8417283f3079a055c1928111021e05bc0b58d6719ce06040c28931075242026b3c025216608b4953472d85c20f341f98157232e4a4a1a3c3f3034e499c0c0907483974b74943808b004e066c17082e5132e266c1e683f302ae465c94983250222043c85981ca85cb04b490941cb9bbe0092045c08b250e43f20e3c6030d3d022e8fc928725ba009c0e3808b05aa0e840e58b5f187231a41ec819b06d232ec66e881d100a0b9414f81cf068e0d04664811f24850b96013818923260b8c1d281ab091209446b390b28397022c94391f925ba1cb492f802703360b9497680270d760b8c17281ab1a9e19440e590b324c1072e08881cb064d1cb6013808b250e0b9439692f924bf022c01383a1250e066c8fc92dd054a1e0c17181ab1336)) (q (ReplayFast.packedGroup 6 0xb7c00383c7172e4a8c06283e925aa088c1df802723f2234c1c0815102ae282c5078ee70f8e1f2c3f487a50fea0b5416b82db05b20a2c14392a10d6a1ac40e783ed06ae0d643a488610f2224dc1788097013a026412481750cee454c2e280510f351e4616d82d5077e35541d687911ebe092433182f9038e3d823c8c6770ed21e447b088690e9a18f47ae5295831a43f2844c3791b960a320e5c1cb0ce242220e5c1cb16b949069208e409a330f4c68c529387a60eb2943c37906b14a060df826890470d944114fd387723f4c930527f803a005c06840918122121a888c38b05aa4444143527d8036005406a527b890615b293ac36706893ec61f08fb0a1434284699526785ae1f02921c3b9020a490c699525986f2487c1f981db057e43f432b86b9042e06fc6e5923325f148fe1dc9261214248fa919c2e906b1487e15f81db07e6425a909c4e90e19450e1f290990e7a04948a151c1a38208528e4c53d010d46be3b182eb075946a600d800d0169458e2628cb2a29f0f145cb513586ce0c120d1c2b5034542662cf92aa800f001c0cb502782162a22416c3d31059001e003819ca04306940d38216a03f17243634fe9a5ee284a6e4cdc917fd24462c5891080fb0e2c16a807c9fa7043490f40af837a02bc1344fbb85960f1449d4f6b86ce30e275cc2e706b5001e00382cb07e20f143d74eb38d221dba730c3c9127510ae3e2842a8d2f163c34b4e0b86ca30da17dc21705f608726dfc3791b7e339a6e4c36b18cd001e003819c9b7f49141c88d798e8e2562016c99b0f0e2842003c00719d600b26b3d0a102c133ae1e48b9787de0b143d74a9387921dca34bc6970e4a1dba4acc58f0eea1dcc34286971fd100b6016819692770fb41ba840a91a70ae49688bae9007078c1ae47f78c4e178a3d5c7270edd18a600480d484ff2f2c3c38bfe805b00b40ce411d87ea4b6a078c2fd05e63eec12340db876e0472016c00707920fc431488d10fee10245858a33004e2c641dc83c9020a00b459282d706ce036c8d4858f0ee61c3c184880320d6256206dc02716320d9c16b810525a20fa41dc814f02c21ee43df87bd25b220443d587ff039e09fc18280f1035a4b7a016c027163228cc1f883c9020a2d7435692d10772053c0ac8761127646a42c78773152600b411083ad05d20f242c787731466234c39388470f86036a549c027163228cc1dc87b912b31c9c06d493b804e2c6451983f1020a2d7435692d10772053c0b087b9005a05643b083f1079208841d682e9004e2c645198105077205843de884316ba4b8c469c3f1079224a40ac8761211e163c3ba87730d0a1a5c38787270bc6372c5a981e30afa492493e835c805b1fbc45083e910220a2c14482d5017e073c96d8359005a2d5a468c2d10f5f0e0420546298702001c1e491c90c511ea63ff87ae8c5318a454984cf150118a600387a90fda18a43fbc38107923ae23f6c3e907ca2dda314c7ed081218a23f6c2ab0792009c5ff8b6b177e1ab44688223013e0ef40a7824d24ea1fb42a1906b24a518a604f83bd004e1fdc5bb82d707920d9c08281610f7a1ffc184870f0ee6163c31447f785561fda3d4c00707920fc41ba840b013e009c3d488d307d22daa469c2ab07120ef41e483e9175e04140b087bf0fd6093433586750eea2e5a3d4c2ab06ea027c1de814f07920fc401387a917fe2dac356822311a209348d587e70fda0b5445087ef20d60a2492981cf0a864a52468c66b0cea1dd45f147a987e20dd41e4809f077a053c0ac8761211e009c3fb8baf020a05843df87bd0f521eac3f5884304420eb417488d1017e4b6c469877325c215bc2c7858b049602e408c92b305fe3bda469c70f0e4e2e942be92b291a3250407884d509b601ec5cb8b8d0eea19ac34286970496178c0d6864f03c6086a3fbc09f077a053c0138223250e1ea61e487b90f7e20443f58937049a091c33582f70eea48f4314c0b90b16046477b433d87d6169c16283ef03b60dd419e87cd1156102c1c8839306b249ec150442b903a33721a1c65b04390cf61ba82c507d6169c6ff817b017e047c187c9310742339a003c007032d0b767e987bc849f0d9c1b58c0a800f001c0ce410987b23372003c007152a4b1c0848c39004e300416b83810772053c5af824f199a0b441b3810502c2499c3dc87bd0ffe0f941828277846a2042127c02718022d7c15c824f17620b141b3810524cd093e01383e116be088c60082d70772053c08282458f820582084ca95258e0e040138c010772053c5af827717621fdc11183e902123334168810524ce058408ec7b90f7e20443f589368213088c0138c010772053c1f886ad02121ee4943410987d222843f7881105120b540e78dcd254e0d62016c7352525001e016811d077e0e041f8802704ee093c51e8a4b05ba0abc11182d107d2102c1c8906f000e04241228301028a0bf48d787f10f4a382c6df8ceb05f700fc24542458cae04241f48223055e009c52588d311ae0efc122870f0e260bfc3af8a890a7a29b404082fb229e46bc67287f10c521e948dd8d7885f7088c157824725ce1f9a122c3e90cae088c157802714960efc8d787f10fd21ff444a87a50f520c342a482450ed9042611182af004e292c1df82f1235e1fc43f482490cd6441453684cb150101f61ac81cf0511001e1f486570446) (ReplayFast.packedGroup 6 0x195c4cc8995004e2f2c3648307250e153e39a86b08a232b3c77385610f95024e041810f0336020c087865706f231a415582cd16662e0c11181cb18a2265c4cd80271796024c3758ce50d1a1d7c1a382e924e21ccc0f185310a7a0d747588636868f266c4cb8ce50cd60fd41bc8dcd06b231840f18d2b24e21c8462f41cb804e2f2c686871318be14f42688c4481270fd4041810f17060b34599822305560fa40138bcb07760de432b800702ae164488b86a90e02024c0e583470a921d7c39a874918c2167c695877d18be2294453853d051e1e7c622854f1cbe116c28845498d522e0c1f483bb0e1e31640648c8b0f4e1fc42a488950619072e1118e1f1c460eb416a81cb2355024e33380928e03020c166810f17060aac5998223222e1aa41f4802717960de432b855d0ebe1cd43a48c610b3e1ac63be88a90ac31fd48af455d9706088c3878c5919161dac3f888410996311429b853d18c2317c290c10b24910d1e1fa8b3317060b546e68c610b3e01f43f48937012e12a42b1855d0ad2351a1a2c5c7203d0c2e62c80c90d6e38943d343078b3e0b6c16a82ab06f2073c0f682890fe61fd43da88a90efa1cd439c835b1056047c43581490c7a0bdc800407d914a1fc43be873500f9043e0878006851f088c1db87a483d71a54703410f878e0b4449d8027172e0e0432b810f0b26340490e8693051e05d458a81ea851f195c2b381eb843e074610b886f0df1043e0f582d10702195c1e387af0736063449d8b970fda009c0e8875f0e6a4a340d686fb0cd61a542b3810f02ea15bc2c6828f0b4e14843e387c90f9a1ff444a880911561df41838b6b0d6e2faa183c30b060e0b5c1b39290860f30e43898c2a851f2ae458183070e262bda087c1eb078e0b4449d8b970cae0e043d7839b03a21d7c94686fb0d2a19ac0d68735031a1fb40138103021e169c29087cd20f1043e55c8b03158a0c1c1dd836705ae1c4c1828af70ff614c4402810f068907460f582d10702195c1e387af0736063449d8b970d92009c38786fb0cd61a5418385210f8e1ff44208895051e174c3808721069606b42b381d102ea15bc1858be3098a2faa185c30b061a042c661430d87761db20e8c1ad0e1e040c861830b0036005407b8b6b18022efc5f18bf301a242f406281210afe13fc7a38f3b1e7e3d0c20f81d110f90a3e01383c705a224ec5cb83810cae1ebc1cd83470e66163414785670a0a05d2185c561061a0c2c1dd8f6a8ac30e0c16b8c392442307a183cab916062b1457483bb06ce0b5c2bf876d11321ffc1848307021606b457b828f84ca087c10b80ab00d647220f5c2d107020f1c0c6893b172e1fb432b8027051e169c29087cd115615843af87350efa1aa437985d9251a0734004803f03d608722ecc5c70c0e0d2a2b0c3c705a224ec5cb83810cae009c1a390050ac21a942ec85d10e660d2c2c686b08ac30b441e3893b172e0e0432b83470b22158439985d306961ac62b38b1502e915862c8865707020f1c5cb82d112761be428281750ace47aa290c7ed1dce21da1a4c5d30a410d1e2e3860b06950a3e0138ab9153e2ab456282af068d072e07087a6810701440e580830335068e1bc8ce68107001c1ea8083059624ec90e8687105a3404301870f0b26009c5cb8381122234643f6828f004e068c26a8be283470e043f683490ac2169c94d82b50d5a068c77391cd0d620e143e387cd039e1ff4455877d066a25dc4b98c2b0bc6042c3268df706191ac61c092548ac32ab456282b5068f0d9c92a428f97fe2c0461b873b2126330416b836702421f1c3e4864d02161ff4404830b0f3a0d0204ed25f0611020e90e8d0107aa164c3b08b9712221c7c04187ed07021c3c0ab8027051e0d1c1a487910d5a1ac404e8a9f15ee2b141db822302160d9c18487fb102235fc71285610cbe17141d6479196ee2c2c5d28877076e042c1b386c18f8e1ff4184409d851e0d1c1a487ed07021c3c96886ad0d622414201809c8d63068c773838504461f1c5a98b250ffa042c351c3670611027657b8ac502160d9c04e45c59e2e08c40ba838b80163faa1a4c38b05ae2b140d18b76851f009c5ff8c3705ae0a3a041c3d507da055c6808381172e48740419150868f009c58c8ab906762daa147c02716ba2ebc8818bff16020edc11183e91bfe054414740838ec2423c38f8603004e1a1404185d5120a250450891550345020e3b0908f1222372c4ac864d03c60d7494380fd0106149495d4083826a1504004808305eb122c10d42df815605d20e5c1cb000d0a2e29b92990299072e0c68c67099e31620c2c1db06f2340438f83d5122248742c987611b7e25646bc81310252193414884eb0a820fd40ab8185030215b424e82a9068e126c0dc928902ea00f423e417386f219340f1821d042e00fc0e6409da04a3e2432f8349162a1afc326821680a3001c94a90fd000e0f1c01382df172e0e0402882cb081624ec1eb809d176230046668c39018a0ad40908367255102760a88027254647e495080c51dce0eec16b812106ce1f1c3e487a510120d0413992a880a3001c1e38b9705be4b5402886c1176101463bf809d03961a8c00383c7172e4a8c1f492d504460efc01391f911a60e0416f8151194e01440518d0d02e60bd48d5409d800e16443bf805081331f1c3e587a50fea0b5485d828680a3))) (q (q (ReplayFast.packedGroup 6 0x1dc26e4c58902e936fe2dc919902f535e66999199129135761e48df09a8f076c9434d0d8c4e1122666c6910ccd1abe06586ae998314d40cb41638b02058a112c3e90449319e1bf91c6824f0f4c0934b37879a2cda0cfc035033d2ebe1dc926497030bac90943a7874e00ac335839504d52d760378f5296170edc90b4b018c9a436257bc0772475056e0ad91ae959f0c8c8e1832082cf0ef40b34a39871e0d6a508c5010649282e1ee8948932b01d48a948d3818a46b2453c0e71d0922961fc83ac913303bc0768e74912b004c00480b290ef18d42f1470189421c02437cebd08ae3afa411c399071e0c8a408c01b001a02da07dc0fb022d1eae0d287aa8fe7164c3bb47ed808e10ca3d5c1a904cd1e762b9857118991e6e335802a8f231e4451482b314451e4615b82af14711dae86e842d0f2a1824193474d80e208723a0c5ff08651ce62bb85730ae229d239bc3cd23e20c9419181a5223d1c860d281a7043512462e384908aeb15d42bb857314f91c1e302842c8e03181472b46c1889e174c27546b1855e2e0234cc4d918e919f62ba85730ae2327a33bc0131c99199e2c587aa8cc70b5c14746298a1e3eda30cc5fb213509ce93f82730bc5176603392a5010d17161bc81db240624c22b0c607039915761b38f3e8a9f0dfc8a44549837a19f21ecc3d91045144601d913e890b002c31443e380160024069434780360054068430ba1021c1c2b642738c32007c06841278d321c943b840f187c6049a06dc14f01b603c40b441cb87a23f020dcc3e5213105be1f48ee682030b543878fd2813b041481340938e9204d203ec2d71fa501461e48910805b0ec4184400780fa009c049809d000e0144049802d00fa1e1c0e58d010e1e0f54488921d07f6009c5ff8c3719820ec4139816f02022c0416b873b02161b02080c71f0e4a1a1c84981df044e2ffc61b82d707aa1d840ab83f7075a0a7c84b91470d5206e4315914301fa040466381890a5509ce0138bff05ae0ec41ea89111982340438783df04e5072e680870f07aa24443c382bf07be009c5ff8c3719822d741d882d7039633720c2c04904c9024e03e83fb01260612183c3b107662c62145c2e70345061603e878700a2001c680802d07e6055c3b083d5211e487403e83fb030a0a2c0b7882d22a10a2e0138bff076228441ef83ff103a1f146ef872503b60de414690890e9a1a1c17d4185804e2ffc1d883df05560ffc40e881f0f8a377c01383f302ae1d841ea908f1a020afc90e891116ba0aac6608a1117fe19ac38781850216329c051921684ff06848eb81d4805b01f4013802d04fe02763c3809c84ff001c0288d010e1e0f54488802d00fa1e1c87183df004e2ffc61b8cc107620b5c139c3ff03970a2c40f409d9c162ffa016c07d000e014404e802c821f159c10f409d87f6024e01387871b9100b687180270059020e83883fe805b340438f87250e1e0f54488921d0b261d841bc83df07f6055c13f802d0f0e066c1d88a0d19820fd41ff810b103e1ff418482d5075a357433185c480fb020c08780070126020c087800700fa072c1b180271796302c16b8c69013a0c1c13942f79fc20c3204ec083021e31a4003807d0396302c5c18363004e2f2c16b8c590d6e0272127c7410e8a483a0e5c657132e266c01381cb058e093c680921d24de1a4c0ef82fa849f009c5e58c6918160b5c12782f7060f1aa404ed143013a3182145c7fd02160c2204ec02717960eec2988c5f0e26042c04e828a85ef072c139c657058e1be20e5c0930395092613983408397072c32b80271796302c16b824f04921aa48a18c61259e176432f86c70ba618ac3af85310e65092628e81cb8cae0b345c18b3304460aac0138bcb18d20eec60582d707ca26644ca86c9049e072c35486eb18b203242d187a720ee387c70d86770cde1cda0e5cbcb18d20eec16b83e5061505ce318911a81270f546f881ca80fb020c08789971336009c5e580070cae0de403e83d51a024874488926f1be21c94335869318be1d1c0f18c5102e62ccc049835d01460aac37583b71706047c31b8223086e14941268c610fce167c270883b0a2501f6041810f132e266c0138c6900fa4964049c65706f20b1c0ed821d042e00fc0e686070df501f6041810f000e01f404941cb9fca3142049c19b18d2009c0498c5103960f4463483790cae265c4cd8bcb02ae4b3c33586830d1e372c3af824905d2483c39981e30a7a087410b835d05e700fc887424987ea0de44cb899b1b9a357463087211a56317a0e5cb83166638cc11181ca81270de432b89971336009c5e592cf19ca1a54340868d0ebe05cc2f182e9068d01f60498083021e2e0c1668b3304460aac1f48c690a22020c087865706f20aac1668b331706088c0e58c510722265c4cd8027179601f467283470ebd01f6041810f06f20e446e68c6117060aac1668b330446195c1f480271796445c354807d049215742a442498b3e088c2a7875e80fb020c166810f17060aac599822306f2072c62891170d520e446e68c610b3e41bc1c783e9004e2f2c1dd800700fa1fa4179830704920bdc0b68f98860f020c08782cd166619dc337830685e716445998b8317960bcc1788937012e129c25485f318b2121406480d502da3cc2183c083059a043c5c182ab1666088c88b86a906f23734630859f07d2) (ReplayFast.packedGroup 6 0x9f42128453233a1c4428f850308b6386439f8daa8e233d0c38884571b4e376c70b8df904a61b0c434874f1e2e20ba388cf4314ad109613e81d3006e114c10381f1084a1c444724a579c3237f46ee8dab1c6a094c2f58f128e23157c2b2852b007e0e5c1d2860d0a3e10c48b884ed0a060c940e681cb0e2238bc6dd81411b2d1c461cb83a5064a0e7c1ab87111bae369470c8d83067e143c5de810514ad1c467a187111b3a37746bb8deb066e143c1808bbc8e230cd43888db71ae236ac2f483010dfa22148ac471184a61f8442a87110a1e1cfe0a08d8c8e230cd43b08141186a2ef439f87111b292dc63068bd291cb116c2308e3483a700dc0e9820b040638041038e1d07fa082c0f88de1040e38746d78333073e0ea4101803f006e114c1d2835709de0a7c7008d6304f20e5c2058b70884b00dc03684531f7d0bce3b28fd284fb00dc0e9c45305e500de105803704fa074c727427d806e082c7a886c3040e38740f88de10406380413e8daf2226019431081f522b2386c8bb815304e20cb4212850b22f639920e9c03704163d4436182071c3a07c46f082031c0209f46d7876311ca358c13c805d02a6074c89b860f065a3dac73448e5841607c41018207006e38047a886c31c3a378413e8daf08a23f0213ec76500c23f9c19991770c1e074c69b8e64806f3d4488986c3040e080c0f8839f074a3d8401b835704fa478c30b88e51b4a35146928dbb066a45640ea8dab04f611c48ed8db49a4b46746d5806503ea386c8bb82710a1645ec6da48e58c2e1d940308fe722da075c8bb8e271c5e09c4472427d83e20e941cf8207006e0d5c7a891130ec6367413e8f431bba018c42b843f226237b4285874b0c5612d46f4427d807e01b42388086806f07c410182071ea23d84804886b109200dc30786171a4a3d0a01bc1f10406081c7a88f610d861d8c13e803723c6075c8f38271065a109479d8f998c623dae294874a9e77444c361917723ce0cb40eb827123c615a43b1855f0ab2159479d874b0c5621948704f3b8a1610fc4328d5e884b0cb410384251a3b21946aa44259ea21b0c89b88651ad900de13e81f10406081c7a88f6122260e7c1d28f6b1bba10fc28584251a3a0d6401b4d1d8eca0ea41cf862b1f321b1a212cf3b21e6353201bc1f1084a35dc10382031ea23d84804886b109200fc33b82f308ee376c01b91670f1e359468e8de50912098405b4fe18a4a3ac2692c3a5073e07c4103919d06b2105c3b28763034a3d7c2f18ddb0c1637ac2fa8d770a4a109213ec27d233a09f40f88203040e3d447b086c30eca34940328fe11fd6400413d88e51cb140060ea832d10c93fae1d48763073e09c415081d50c563f9619685270e9534960f8820704fa00041018f511ec24024435884907520e7c69282a10c563d7c6ed8d650c563d7c6ed8ddd00be353403487650ec606940c0913b01a61af468e801f1a9e124c3038de49a4b377402f90d71a9909f60f88203040e3d447b086c304fa34947f08ddd00be35327f0d1e300ca357a692c3a5073e349213ec27d1f830e941cf81f1040e34961ac87da84fb09f40f88203040e3d447b086c31f82478c6b683351aa909f61cf81f1040e00041018f511ec21b0c3b283a91a4a0a7c7f0827d23c609ec7e98d6884fb1d946a6827d1fa637a27f0c1d51f83039c6a64d25882e0e941cf81f1040e0d641018f511ec2402443588490d861d941d48763034a3f040ea8865054218b469285e31bb6181c3c78de49fa718b43634fc184e20e941cf81f1040e0d644324f618d86374c6f982531b423d84709833522b237f47b5c471217d3d863618df304a63684361919d0a4e37f40fa915904e20cb48bd8e0910ce2d746a84f51840607c410588691ea238046e9861718ee383c32085eb22e237e27aec6cf1bfa18b47044f5190d2081c0f8820b073e0e948048e1d1bc23d7472780651ea21cd442c8335226e0d646d791890fc620d470d850b026e060425b8d629ea3082c0f88203040e21a48048de11eba393c3108065034a39a47b081d70fc620d470d850b1ea218ac7af8f6b1f813d466f08f511cc93f063b28763073e0e943a585e306ae38741d48397073e102c1fe892f1f3343cc14f4f6b841607c41038869201238e46f088251eba393c31080651ec2075c3f188351c36142c734803f0ec60e7c1d285c70c16070c3a58e6706ae17d40348d8f01ee472408d4f61841639a40f88de10eca09c413d88e51cc93d7e3b28763034a105430685e29ebb082c7ae919d1cd13d7610581f10406081c7ae8e39081a105c6f08e1d0eca1d8c1cf83a5034a1cd430f833506b23d7c2f185e50c0e182c7318e670dfa09fc7328d371bc20cd430f806d03aa1f8442a91b70e7d09fe13d865d04fd3d7e6f0833507520e7c31682a11cca09ec2388b729ebb105c6f08e1d0eca0ea42b487630756157c1cf8559074a0694306846d02e6178c73483590c5a0cd41508e6504f62dca7a9d1d918ee39b27a1c6150c2e377244bc27b112d3cee88986c323c637a48c88ddc9e63393c71c84591a053c5e2f585e91c8d3b9e43991e29ceb0df48624e5f8bd6115c8ae4e578c2e19023ccc3010f31393608382dd2569226e065889a879f0f3c2c392149c4b0484884836721fd387e01785f123d1386e310912e9c170f0c411840a9bef00548534ddf8792)) (q (ReplayFast.packedGroup 6 0x21a463b8e710d9e03ac2a38d3d094239b2212c6c3222645648999209065a12d409c806f1ad1096e13e808b08be016421b8f5f0c1e00dc31c821d03a6015431b825b084a39cc63b8869222610fc285920916ba35b2212c60d0ec61d842808733063e0a860a28d9684b7117c02c887910fa179c2f486c9105e036473682bf162a096a045c27d006e18e410e81d319d2019404585010a3e114c3a78d130dc221f2045c0651ebe00dc1cb83a51a1e17a4150851f09da140c66f808b060217cc16682591a0e109468991370dfa2212212c7610c56342c472876918050a86032845310f2344c06f862b1a1509f601b827d19fe3d7c3168d0b0abe18340d284150ab21d942b483ab02e61de4689427d9ebe00dc31c821d0ec209f41508e5504b2124425080eb1a610a8613e81d3006e18e410e8397074a2dc4234851f0a02022c2f9825904b509f602a827d00ee109213ec5e703a600dc31c821d04fa3d7c3078ddd0542397430f886b10ea3d7c3158e590cba1d3c72d87690cf6122486e853d20c9187e7af860f0bce0a8472e862b0e223962150c873234509f67af86c9105e09f46ee8e5500ae179c3658e590c56397443c84530a3e140c0a28d8c84fb3d7c316827d16e20a060a28d9284fb1b2c5b8825b828a36420e9c055006e0e7c1d281a519e6375c02b825b1c2e3d7c13e8e1903a6189c3168359043a3874713873f1ebe18b471386271c3a183c02b828105411096292846908950a867af86271c3a119c321427d84b6385c7af827d1c3a18943118e2f0ef2389a13ec25b1c2e3d7c307803719e6375c02b80550c72117c10e84250c8621a4361911303ae48241388d5500de46940758d2684b7375c01b827d1c320a8410e8e1d0bd600dc67984590c4200bc02b842504b618fa212c6c9105e1b5c71142a1806e33cc13e8e1908b2375c1d4839f034a08143008df3084a192432786230542389c13d88970d562e3a212cdf31bae1d941d48763073e178c21282a11c4e09ec44b89330d5619644a144258cae4ab213ec7650ec6069420b827d1c3a18043fb427d9bae069402a803719e6015c0e98e2f0c3e0e941cf8359082e18e4232821d04fa18b4713842523ee1cfe36486cb105e388a212c057050321a436181d702aa09c468e427d8c3e00dc679802f0eca1d8c0d285e30c0e388c212886b10921e3a0e9c4170eca15a43b183ab0abe15648ea85290c6205cc229874b0bca194c19681d91c39015601b8763073e0e941ab81d3040a01546798dd71c3a369430b827d1c5e1cfc42d8e171e2a243c1408e18921f185c02b8db110d1216e7af862b1c4e157c0d284150ab21d942b483ab0c1a05cc70c82051c3a216c3a78e2a90b717a406f473f88ca117c70b8e190c623d7a13ec03700aa33cc6eb8da503a6081470e8397074a45b4361886904fa1cfc229846508be385c70c8b710be6284428f473f922638ac58a813f1b0510962f584650c8109f60e9820500aa38746eb8da522da1b0c4348617006e33cc16682591c4609f422f8e19084a1c44713427d8bce375c6d2916d0d8621a439a861704fa18fc21286cb1c4d0a0e01485e7121d01560e9820500aa0a0c42d80550ef201540e982830e7e24d402b846710f924d630986c9105e24d46f28d9d1bd2179c4b6864110d2444c42b896892db117c4b4c4251bb924d6364882f0c26015c89b86c310d2050c6da8db322fa117c2128daa905f1d943b0882e884b1d9449a4283840a00dc6818ce919c60a0c4b488e51a1618b467f842510b125a68b686c310d2018430b803710fa18f422985eb0bd233e468785010a3d23963b287610d921b2c683882f84b24baa141d16d0d8621a430b80370eca1d8c0d28f5f19f217ac72f863d19fe1b2420b85e30c0e341c36586bd1a1501560e98205074a0e7c1ab80370ec601541418d13050318c414042838e7e20bc3188282905f015c20b87650ec606947af85e30bca20bc42d8281201a36ea42dc1431b5d20be3b1882f050239a2417c76308ca3924140c5230e9501560e98205074a0e7c1ab803705023d7c02a8f31105e117c2328e34905f00dc2128cfe80ab0154417885b1a0633a467c83330bd6076242dc143105f1d8c6d78dbb1b56369c7a1874b0a1610fc8bc8e5e850300dc1408ce90e7f050c6ce4281806e0a043158d130507050c6dd4281806e01540e98205074a0e7c1ab82810666338c6d78dab1b6a117c1418869222612d4906469f8a3e140c6c7442588a600dc6818ce308ae050467c8cdf0a06147a140c60f23ce1b0c43485c7040a00dc3b28761084a0a0c14082bf058e1a7c0a18d031a16341c388c5e70d9618f2212c0371b56050c67f42818c1e479c3618869040a0aac01b828305021b2421281430a57116c6814425806e190c388428399c636bc6da845f0d990a0621282810286342a140c28505020a0c29547118286340a295c6ad1cd6309a212c76116f21dfc5bd41d3806e087432681a5074a0e7c1ab8037043a18043a987650ec60e5c2af85651ebe178c20b852b0eae196c20581d3084a1c4439f8e1912d237f239fc73f08b2369c70b8e470a1e216a39fccf319c60cd428789708e23344c72e84591c9110966748ddd08b2376a13ecdd71b4a386442c8e2e83a7157c2b284170a560e941cf835712da26dc39e8e2f1bda0ccc6dd403783e2080c103803703a6) (q (ReplayFast.packedGroup 6 0x33fc1798d0a8117015401b8033040233bc04486170dca18f42f4875b1a1d0156019875b0112022c78b808900aa1b0c43490550135022e044809b08be015436188690066080404580f323be383a079c08900aa1b0c434809b08be402404440dd8bd611948cf409b80aa1b0c43480890c2e00cc100875b01363d7c06e85e70bd2383c72d8e6d01d211a424f8d3c81bb119c31f86e51eb9026e019875b00aa1b0c43487df109202241008f1708ce185c31f809b0dca37e204dc6170c7e00bc26a8d6480af098435240558112119c019820101120154077861700ae141c0d08df9005e17ac06e8e0f0c8217ac017840d10d621246b2919f0bea12242768d7d00920c5408d80f30f26030404d8d5122de348206ec5eb0ec61d8418b860b0e6613b48f4909f1cad0156044803304023d7c077805501ba18b43668e0881bb01546fe91df1c1e022e30687630ec20c5c280873280ab3d7c30b805723ce0cb4434911301163824316862b1bfa384c906916d1b42015425b8d50811705546a888692226183420a861700ae479c196850704e21d942b483ab0abe15640d288651b4245b40928e13123e05cc6fe40898066082401b8d03040201de0778e0080ab444c70d850b22e900ce01b839f074a01540e98033011601dc10e8de101120d6406e8e4f04b203dc8e740dd83a600cc03b8de10116015401b821d011239a419a83a5073e0d6421b813d1e6207640a2850b0cee04dc6c781810092358c06e825b1a6904f603b8033011601540e98037043a378404484371ebe18dc12b813d057e036212bc2cd027b1d7c58a82588113095c71c813d08a6022209ec2571c723d7c3158e650abe0a0c0d285590eca15a41d5841502e6393c3a28dcb027a09660a28d8e827b219c6b1806f01ee04f212bc74f006e107415082830eca15a42ac876104ae398c12c882f0d4a0b1c25280e521ee358a150c45323aa3cc212bce6705060e5c1d2825705420bbc19280f7065e34d4212835f1c3d10964148881230e13b42f7432f81ba358c2938d10854319ac733841d0ad215642b281cd009201146c785091a6a12ac18084f309262f7a12bc257057e34d406e8d630a4e2182141c057006e1d8c2e386070c16071430681c31cc6399c71c82a11c9e3cc431082831fca479a150ce391cce015c3b191d50a52114c3a5832d0506479c2dd87991b1e03dc29e811a85071f7c42485f51c3e363c140c4ed229509f68688d108113051434f40778c9a0694300805d0116074c3b28763073e1d841d28f5f0bc602246ee875306b2397419a80768113022422c87610cae196c4e0877f138907668b58e1a811302243a98e48811302246ed408b8066074c01b81a51a06180432687650ec6178c04587531a2503d62058d2e811733a4044c39f074a1cd419a83590ec201de4be86570efe25e202ec7650ec6105c3fb403383a6015401b839f074a18e410e808b03b233a467c86170bd600cc67f807700ba336c22883591a260cd40448e570c7a114c47291db1a15022630b88690d86075413885250fb901de01b803319fe185c3b1807710d21b0c89b91e71a260cb47cc4077806e00cc67f80770bd6185c29280891a2621e431e845311ca47cc6854089938e4752019c0371cbe17ac22b806510f2344c20686170342333c08f886b10d221c442486c32226075c8f3843f241a09c4196832f0a1616748bd8d0b10ce12ec3598cdb105601bc8d28f4f09c6335c04480330f2e47a488a8579123a214407a85f50dfd076604580370c7208740e9805503b2016422f827d005e17ac72f8d3f10d62124710427d88be016430a8ddb05023924141827d0c850a0e22f80590c2a21a4361911303ae479c21f8271065a142c8bd8e4310ce1f746ad4281a346449414141d9811600dc31c821d03a601540d282811bb6015c0ec91a30d8621a423382838c2e21f413ed17d0d9220bc71f41d99c6a1d8c724827d0a5218c48ea85e50e96114c19681d88503074c02a85eb08ca0a042128283109221ac3208e571e8611446f6428380aa074c140842508ca0a0c15084911bd617d46bb449188ca17ac3b1805703b20cb40a28f991b190a0e2f5802f08ca4454244919f09da01540e98281084a1d943b0804901ee124402b81d9065a046c08b81c303761a948e78e5502d60a0c698449181ee01243b285690756157c2ac81a51bba37b420b81730386046a212c4650bd60e7c1d287350c260d64320886b10d2212436191a31bba37ac03b85f51aee1494872428188ca17ac3b187610c161094309864110d621a442486c3233e468c2768280884b182c23285eb0eca15a43b183ab0abe15643b081a5084a105c2f181730c1e19044358849233e0a84276831f0e6510963a78e5c84fb1d942b483ab0abe15647248e35082e05ca12dc25721bd022e13e808b08be016430680370c7208740e980550ec61d8412d8425092237ac28082818e660c7c14044919ebe18ac6f6860f0c1a01342b485590bd231dc37e886b10d221fc8899131092210d425b8d4d052e01bc8d280d90dd612a2248c4ed0a061c6c1808d76884b016421b8f5f0c7218dc6f4874f1bd617a46a14281828a35da12dc08b04fa3d7c0e9805504b618ac293874f1ebe183c212828108be219c2488c7710d22d740a28d40892305146ca44259ebe183c306804d01ee140c21a845f084a) (ReplayFast.packedGroup 6 0x1d5c04080f51da50bce008801f1aba492c05b42a1820a0222146c9f702160222141c3d502e90a061b78fbc84f7163c8e8425b90de117c232903684b31d5c10d42578ec2055c2c9908084030b841b781f587da0d5a0f7c107139d07b626689ee83b313344f441d591c2418c45941d38832105492341558b0e1d8420c841b02a9071600c8011227a013a0e1c2c1214506863c189c482ab05640aa41738f02269a0aac5ab0ad904f63c28789134103d621c89e681e7163c3b940e98b0a4972071c2e10796481a06ec0190022021a04dc3c31ce9022e3de884309ed0226013895e80ef17b431f405f8b0e2a4a02bc4b7096a35a202ac4b91abd013631786c6806f1e3c84f86150db247da019c4e1109a4922002c45d08aa33e2001c033000a114c8b98005000600cc0f9803719fe119c7274005800a000c01981ef034a013430580891c32015c02a8e3480af0694019804d0c16022400180571caa07cc72781ed1bfa1b9400287650ec2017c244848f0d4a0984698405f8bd600bc88a884910d6190a02bc03303e6000c0d2804d0c16022472781ed1bfa1b9401b87650ad21d8c2ac866b00ae128c23e8e35091a26a463991290de9015e002803300060694026860b011207bc70c8055828636ac0a28d8d0a02434a026c005006607bc0f681f3034a015402680570c6a02247af85e5011601dc36c863f10d6212402f8e170286369a045c07921d5015e026866b00aa0014001803303de07b40f98e191c9e37f47a9886b1092050c6d581451b1a015c71a805f805e1e3a02bc5690ab2140c8329187095101360028003006607bc1d48569034a015c20a804d0c1a3d7c04481e303ca38640a18dab028a363428180bd01ee42e48c390ed253e1cda02bc05f00aa001401981ef03da015c30381c50386388c71f8e051cda3d4c435884901ba17d40a184ed1b22452c6d9405780be01540028003006607b43b28761034a02246fe8e5b1c6a1b9463b802f101e21ac6988849221a122402b8e5481131d943b1841710ed017e001803303e61d943b181a51c9e398c20b8635011101560028003006607bc0f681f30eca1d8c0d2860f1ebe015402f8e4f1cc6105c044c6070bc5017e01981f303da07bc00180050c1e3d7c01b81a500aa1d943b18397073e184c02f80890c0e178c20b8e1908fa03d2044ce2300a6050c0718db280bf000c01981ed0eca15a41d5855f0ab206946fe8e131c0a105c303817280ab015436f86d91c01015602a8e171c7238d43098e490286369c294808880ab183c2da802f091a4454424886b0c86387472780790286466c6d74005800600cc0f781ed03e600dc3b285690ec615640d28d0319e633bc67f84170c6a3d7c2f18cf90bca181c30581bf0386341c68786db0c8621ac43a884910fe128c2468423000a1cb433d4005872e0e7c3b085bf000a1c643d7836b18a90016389866f1625000e045803303e600dc02a8d030c2a07b4677809b19f217ac21481a50ec61d940018037006601540f98d0301160014671805f01d2178c011801f00ea46cc09c8cdb03b6464409e8d0a81d3077c0f1862f1a1646443ee8cda80bf18543b287630a1610fc02f8cdb01d2178c0f187da81d3007c8d940e38a4e0222002c003011600cc0f9803700aa340c30a81ed19de07bc67987650ec60e5c1cf81a500c6215c906843f1a26142c319874b0bc6102c0ed83fd027a24bc35b8d0a800700cc0f9803700aa340c04d8cf90bd6022c30a81ed19de07bc679840f0ec60e5c1cf87610b8e181c30581c50386341c6878f530db621ac42485f519be001421f850b0006338c42b8d130e96102c0ed83fd0e5a04f43798c6a800721242fa8cdf10fe022407b8d1302361bf42768717084647a433680031055001630a8063000a0a04671409b811600cc0f9803700aa340c30a81ed19de1d943b184150c1a3d7c372912903be078c3198d0b1a26190c43491132322215c66d8ce3096a3ba421d408b806607cc01b852b00ab015401981ed03e601da02ac03303da1d943b1845f00aa105430691290116190c37286cf1c11022e045803300aa3d7c0f181df0eca1d8c30684152252117c30a805910d2444c898891f0a1612d425b81431ad21f746da408b806601543b287630c1a1054894845f0c2a01640f781ed1be6389c368864310d2444c25a913080ab117c30a803303de07b402a808b1be6385c715809b038206ec371802f10d621246b2848901d2038c69391451aa9022e02a845f0c2a0164045802f02aa334c0a280f282ab026c18f802f08be185402c814519a203ce72f8d3f10d621a4424911301ba359448f857909c213e4240859d1099026e30587630ec21ccc2768e5f213e0372045c0551c8e05140a18d891b4e141486940898ec618cc1aa874a80ab117c30a8059006607bc0f6805518ee21a4889891f2262142c70b8765028a050c6c48da710ba01d407b91530272344414681e31ab61b1c25e8e4280ab117c02c802f1a92477a019c03700aa33a4019820101de374a02ac089006e03cc8918055006e022404588690d8600cc1008cef01e633fc03291771a1607d4138813d0c56344c8b68ce30c2e478c66d809b065a444c7748e1a827b1d9436340f380aa00dc019820119de022404588690d86478c66d861701360cb43aa8d1322da338c2929174813707548ac827104f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43ba0b9c61321f101de31080651a96352403b415d8a06469a0aac043237d04f6020842e81d303a409e8b130ce22c6a09ec6790ce62f92074cbe7163a19d46014089800602246e38dcf060235ca044d12105fe0c0c6c1404f851e207a00fc00504d6099c04690c8803300140ae804e802300348b04005800a022400f8173027a07640ce4005800a055400f85b104ae0652002c019002203a429f8087000a007c0d0897e81d316cc2d8908102b203a20ecc3d51be20b9202ac7490849001620b84150009007e02a801f03b202220e2c3ed038907be1b790ee83ab0b4449d41c586de446207ac3eb129103761688381243102ee1e487ae80af05441f58f5480ab015402b80bb1382007c17940bb80ae007c04484c709ae27a202bc057003e13640444057803e022402b8d5d08a10156168865900a9015e00f832f0111015605d86f8803f16cc00f402388b6119c763401f8176064400c801f0b62034c07490810046015c05d841700aa3962011c4170046006420a88fb0a7e14d406e89ad026a107c21440e98a7e007c00c80d30176105c06e80e911e6346c4d640e9882e1054729824119ed00160028cff08c638d205dc0f5011202ec0c980f5011202ec2c481570046006400881c5210203a429f8535031e25fc0438135132623bc040812319c503a63c180e8838b03d42d8808881d302ec07a808901d203d404485350a7e16c450489c501ea022405d858902ae105c011801900221054840818f121a04d40438123085103a62d88256817703d404492ad0832105405d858501d2129434a8e3c81774ab40ea82d10176075495680f50112176c2e68011003e02d40e285b30b6207bc84086a5073e0e5c37d875d081507be16781ee83ab075415388c30b0602ec4ee42a783aa15fc2c080bb11c107560ea8985098a26220f7c019009e42041cb83a90006099205dc0f5011216c42d992ad0032004400f876120c6420405d8395009e1bac85441d581ea1234153801f002202d407a8089003214fc29d808713524a740f780810f06075473b42a7876a053c04484d10fb21ee43de8843091e14d429d89b7054e26ca247c53f01110a9e083859f09c20a9c40b448d9186131446341d581ea022495681d51186277404f90631235075607a8089255a028405181d485cb008c008801f07aa164c93c924b1222046c17241d3879216bc24840f583a64ab42d787890f02123424780f509270f24248c2d107024b32247c4d313b9123626989848903164c393811b02e90a061e1828088bf0f2422cc381218911463c089c483db0f1c5cb41d3a55a074c3c081ec82e71e240b94429800a36aa212c3792489108e1e1907a83b313740ec4421a56a041c796441f8246278a20dc659010d0eae0858e2486bf0abc77a434b824a3932197c4d3099a2722182c10502910bce3c2808882d3479420540f59a020f542c982f302ea008c008850524f2046a068c6912439022604482ef01a2001c0118011003e03d42c983d5243a34046f88693016e3ffc0ba40f58112034400380f50832105446b81690772266c1ef836b060a207c3d681610fb2025c69d89d6864b0f4c3498770862f0f4c80e41d38b1e074a18ad26120ba13e2182c8d702d2266c1ff82ab11ae05a44cd80d1000e176c2ea85cd0022177c00f82b319ba250484e8227105a0f4c34980b504d50af6505812321fd0ac611180cb2085034606892f5142d0346003816911ae0f1c04482b105a20e0415e80d106ce0c12068c2d101ea03447c442bd82d2235c1e3800712520abc86289408563001c167816911ae02240c6890502ae0fec15e858d0562000c8408595062903460b488d7031a24141e38019003e0e045cb893b128203444bb90b9018a04842ae431582d2235c00382cf078e03d47128305927625da15ec23305de241450b86c901ea173420b8023003200442ef8415003e27dc399811b0e26072c7c88fa91f3e361c20f8421137a19647d786150c7e21b43fc82bd04e203140688f368563001c167816911ae0f1c2ea841508361634158816b0a121d6c32b8b9712760d2a158c007059e05a446b83c704ca0e6c3d74169870205a2150c6932479096e3d4830482d3001c1688169142e0f24150894104b6257c1dc80f50562001c349923d0ade0c940b242b182d2285c1e482a1128224a418a85df0b9a17542ed90930562102c4f383f11136241218ac2a11282088c0b48a170792096c4af83b9029e357420589d707ae0fb467e926712ed05a6150894101ea05a42dc87b90f8a0c5c1c78314864b1ee43e2831788160fc40b7890482d305a4167800682d324a404f82a11282088c155858304b6257c1dc80f50bb617542e685df02d21efc3f5885f05a2424a150c3ef05420c5612d895f0772057c07a85cd004600441c0840b07920f1450b8929039a38f42c185b9013e1f0c44f8115047f3bdc77a8ef105fe08fc3b642a18592001a146c6931ab1096e177808881eb0a8407a858d051903d608184150836022408589f70a120c544cd836b01ea105c00c8011082a14f43ad89bd010e096a18ac4150112042c4fb80f5082e008c00c818d120a0c5429e8531137a280409a808102463a8c22b8ea0862b042c4fb80190022472207ac089021627dc0088019239203d4150c2a111ad03d61468103082e105420d858d0a7a14c428489bd1402) (ReplayFast.packedGroup 6 0x341490e404f82da15fc0d3800f004208342e6855d09a6009c492895b022a028c2da83d70806265c0cd836b07ea060c1fb8f071e32348c66e8973127a0ce4027455d8afe274c0b6855d0afe274c1688789130117360b6857f050617344e985bf0ab9173626984d5141a16fe168819c8b3b0ee43ec459589d63d5a2bfc3cf007107660ac876103b1157626984dd13b1044e0898a12898f06ac0d283cb0641044e29a811289370dfc01c43578eaa1d3c193431589c20c52089c00f002e044c1b187830f0e286432b8721050b14fc04341138072175c0d385e10356044c39a874b06e616ec1c783570042005c09a80390b760f2c3c18a050b3e24ac2df80390f060f7c2dd83cb071e069c00781a9003a027c0598f1919ba060440e8eed11421df4354828505522512089c03906fe008400b8039022604e424d87831409126e3c1897b0e7a04947ea4113834e0dcc089835c84b3163c759416d84b20ccc1bf8039033a05b43ad849b1a02268a24dc37f00721e044cb44818f02268a0b6c25906660dfc01c819d001e00740b6859d07aa164c0ba80b71be21e24003416d84b20ccc1bf8039033a05b443d848102fe1672240c25906fe00e42ce825906660dfc01c92b886c3027c0b042838b260a0a0bfc00f00421202065c6b7019605fa1a5c461112107d60d481ab078a1eac3cd83ac83b30fc41e4908e8227069c00b8021035604d4089813881e31e0c0ec409391ba1dfc46c408993461dfc4ce407d8e7a03c203bc177032900e601c85cf001e06a401085e1035601f40c98191022a14ec399834b0812101c2018093075a02244a98963116a239c1f585a700ee36fc08f812103ea252a1a5c07d06670e0412cc1a7001e005c0d291c1204107d60d381ab03e904ce39e857e80fb01f401c81330a7627ea0ecc787143104ce03e87830a76262a03ec03904b204cc0ca81d900fa0fd43c181a70356258c2ca88dd0772393408f85d480fb00e412c8133032a07642e785e109da1ccc29a807d12c6165446e897b140a0ee41a5407d8042005c09c800f09da046c2bd83330e263ddc03e88b7024a233203ed2b700fa1ef44b7884324910cce45a894b12ae0ccc092855c83b313b44a688b91346176c2be87130f7a210c924898f03b2259c19982d7247d07660d381ab07ea04c43a4836082670964007802109da046c2e785e100721ccc00b818f03b2131c4d188eb0e2604cc24d8f770a6a04d224dc1a7023e048c4c78379237904ce4758017004204cc24d8966898f1e0c484836b0b4e131c09185351409126e0908f7683b300e40ec42598072042c0ecc5cd129901de083810b116900e629f800f002e021c2ef85d70a6a113c29d85cf0866008408d8039129e178c0838259116900e629f800f002e021c2eb8535089e14ec2e78433034e069408585e303b23a547498e8d1d1e00e42fc8d4b137e01dc32b8e9683b314fc29a853b0b9e003c21980170bae113c043810b0bc626d427085b10bc20084275858700fe076412c88bd06520c5438a81a7034a03ac77c8ef11de60bfc03b8ef70eba3bf212cc53f001e005c04381a7034a34043ad825883b31d840078d8b0ada03ac07780e51df63e347998329243a126c0ec45e38bc611742318f9a8bc73a5422a8e928bbf14ec0108535001e046c29f801712a626bc2f188fd010e02040c788c9065204142ef8e768bc727c400b85d7089e00840bb8123026a26bc2e7800f0866005c04380811d42115475145df813e0284490882d13950ca6007801d016620b4194442b885639022edc8b924c2262a2eac37906ad17363c189628b7f1e0c46e433386ce0da44a64093834e003c00b802102b2055c2dd8115012604cc2df833311ce22d40908da31b3635bc19a8145020e36e46708953233a1d4c29e8da91b5a116c4a743338042005c0ac80930266069c0d283331baa37146d18d81067e0c0c716874f1c510cce0d381a50b9a0bf46cc83331b7917366ba83331add16fe010801702b2024c099800f02ae16ec08a88e9116e252c0828d6f024633044b74093873a05640d38017004206ac04945bb801e00840d581a506460c843978116851b0b0c14645b582ae1d841ea908e8b3b1e243c18a1281270d5c04983588b2b258c1b589a28aff0b5c93a407d86ca01f22b4ce85114e22622b2c2a525e211422afc013001202d22aec2dd0b71156634d8e068a5315ec40944d78a5230dc26b87891819151e085852b8e2612e2294c4d7181a14d429d853f186630b460c84e1031e2b1c50585a102461f243cf85130872309a293c0810299135e26b8193186d142694b800d221d141e06b8eea89f3166c46944e3813e460492b44d7899a309a25cd24909722522263c3dd21fe05ea25ec78318750c562be810d062912ee09192be8973210c3e44005811a010c00244b187a6346409390a90d0e090224fc073089512461d28761072e000c1908732863b011412f831d0915083e0238701086a18243bb4005800a083a247c0052511093e002824e891b00144ac446b800a12c2228c005216510a60028ce4883f00142354419800a483a20bc0051ba110560028d4e875300146a9439f800a372a1b7c00524c50cbe002926e8603001492d42f3800a49c2172c00516010a9e002913884af00148944241800a178a012c005004905a61e1816883b309748a241a186e6)) (q (ReplayFast.packedGroup 6 0x13b4285848d0a82134c2ef84ed0a1611a42f745f5827e13da2f7c785081e11d472585ef08a616f42db85c10c7621ac43a80eb09fe1c0472887810cf517be234847719f5177e2b8859f09da142c2e1840d082616f42db840f0baa0ea441f84f709ea042c0a0813f0f021e1438c887f10d6177c2f784530c7611a423b84751da517be24685408bbf12342a085bd0b6e114c31d840d081e177c81b875d2089177e238846f1d9113fe246840d081e34b427f8d288b771e044d2455d8f12269227fc4690a8113ee0c68998898f257424dc48d004d123e3878d0085531234209841102a2177c2d082a909fe1e7c42885710af223544cc8a1513aa0f1c6f88006891b14d42468193091e16ec26388ce891f123c2be814f093610342098411102e20fc27d449b8a6a126c24681910a6a167c480448d891e14d42468991081a104c2ae88bb029e15f408384f7107e175620984110b3e205a2aec535091a26440c784c711d90b061608280891f17bc29a848d0826103c24789911176167c0c788ed07d6048c2ea448f8bde16ec1f5848f0bde17d42ae448f8bde14d424745f58a6a167c2d388cf031a24022f7c5ef0a6a17d44f984c7032223fa2fac0510a7e064430085830bea270a300c14f0a7e180447884cb11f1180629a84130822169c40987c707d639044a489e08bdf123429d898c8bc3120c01c44098436102410c43a98826103c1d445d58baa05ea2ebc15f032917568808512891b12342f085350a7627444e685df0baa175c47a45e18bde14ec29f818f0bc218042ea84cb1189180626589de8bdf14d42f783fb0b4a1e0c30045f5899627b22f0c5e1136117be3c385350a76280c2fa85ee8863112422585c7001210c2300ca070bbe242a2fac5df0be917be2f788da8bf3213427b45ef8baa27e2246c48d0a7617ba2fac18f120d17be29f84d111e226c40c785e18baa22fa246c5a70f06123429d85df0a6a27ca246c151082610442bc8817107e14d42ef848d140d177e2d082a92202282a2eec3b506d61eec69945d7831e2302146c125051917562068413011715f4083808b256d173e90d83fe87530ea442585128b8b1eb46b045bb8322064c45745a59be20f540ca455d8aba252227fc5a102a2104c208852909fd15763e4879f055113fe42582a889f7041c27b44c78b4212c6154884f0f9e03d224dc5a50b422782247c193119d1236206841309ea13dc38781071a02233a240cfc310a10aa6209840f0246144a148c1db06f20fcc2e282910551114627d854509fd06160b58185023509ce139818a8853089c1c882e704ce1574022802488331a6465444158586069c8ff4407878a23421d4c4110826204a1cfc2bf12610dbe14e808d2319070e34a81c28673009c5ec433387324242197c7850efe323218cc319020a042c5344319948a041c5ea430b860644b40db428b8c06198401c400f801e0a2a066c00f0199001600780048603003c258401f801e007a02ec00f00b90bce007830a85cb003c247424f801e093a158c00f09190a16007833884e7003c2284241801e10a20d5c00f083106a60078318834f003c20a41a5801e0ea20b6c00f073d044e007836e8127003c1974089801e0c02030c00f05e5013e00782e48073003c1204025801e0092010c0612329005e35b82b0801f013c00780210666005a010c04f00720084007816d034e319a010c00f02da17742e781a9004206ac0d280390936345c83684c7210a1cbc86d869c803b02948c58cfc801f003c163804f01120b14007c00f059600740278088803b0b34007401789023fa2007c04f002e003c0c982d1000e1e043c28a18801f013c00b8409080e0a1420185dd0bae003c00e80b30baa024c35f8113211e09cc4958a19013e1ab469c42738baa16ea089c04f0b9e17742ea800f003a02cc2eb85e102b209cc08985bb8b76176e3c080068bab0b4400b45bb802e102420385ba850b25143c085db1279044e4a2892b11ba242404f80c51a29005e02782ab002e25144958223128a268c24081130baa1f2c3fa8c8b13d5005e169804f09024bdc0d3800f002e069432b803906fe0a1410d45db832616ee2dd80388227044c0c78a128bab25140b789088b9b0fdc07844818f1212020dfc1bf25790a2e1e4848c819f1be432f86fa819b033c0668025091e0a2a2dac657058e0d4e10e803f042d0d461a98351075901e603c91fa8aff1d0c174835a8abb0b0c846455b87aa1fca248c00d001204e2235c7630921105e374861887b30f1495741ef87da07ba1c3c4d714b50e0e3448e1086cb000c6e140db877a036a19cc0ab08d50ca61c3911086330fcc20b428d87620f620fac383126d07661df8d9e83330fa4735417f85d21c320b8c22703d503c63b09292811303c4044411586ca0b5c01640b787a60a32027c57f0ec2013c1e980b7211e066416581f4816f045402783d30afe06a40d2817f0d2609b490e8328809f003c00e804f016616d408a80b702e215fc6f8817f8672001a08ac4030665013e08a804f0afe07640bf800683b30454027857f067205fe0bf8df0822b15fc0ec8333080616d40cb404f8ec217742e7816d009e04541e481d90806423c2ad923d0d420b2493f8cd482ff0f540ce4115809e05b42ee81a7034a15741ea8283022a086c680831902fd15762bf819c86731e243c2899c822b) (ReplayFast.packedGroup 6 0x5bc9748b9c83db065c0f684c1032e1e0416783c7127604dc61a84f506c60d9c2058bfd09f70e6c0dd908502d605a227acaff078e0b3c49d8c3502422eb4062838101ae3cfa260c4c1032e0f1c5cb8b5715f62ea415780171965130626084ed8f0a1e0466544c189820aac164878115fe2d6c5d68017196d13060cb83c709820d8c86283c712761e0409b8aff16b62eb461a80c5055e048406b8f3c8983065c1e384c0898f2a741578aaa89831e0457f8b5b127630d409b812109822e5c5d644c1855e12c61c08fc4893707144ca81ee885306ac214448f8b260a82124c7c70f921e944048248891b0a8c7a6849e88274b0c3b6441187e22342206c2d11cc10aa61e188d0845b0034275420f844e0afc2ac40a5859e24ea019c22d014a0aa4247820f0f021e1450d840d0f8600cc0a78411082602942bb8599102a2ebc4b283c306fa1cbc04d894707d2123449683bd044605946bd838c891b10343e180a500662ebc4b283c302be123416792cc855300cc0528577029e104c2088599102e20fc154422d845a1f0c206c033014a15dc0a78413082216642a8422d841e014401980a5045a1e144fc8d5d139a33f449192850b3a2552154c107098108b60199261014a1e14116896123a2163c26989da845b083c6ae8033014a15dc20884130b32053c40b883f081a13d43878325045a494c48c422d89a60292107c22d006602942bb814f082610442cc87810552205c4d287b90936083c4c6449b8066162c6668317130633f448a420f806602940a78107041d12563af865102fe00e2116c7890149043611682e4814b13b4246849b133200cc0a7840d082610443c18787142a283c25889d50b02205c3dc8839107e04344ae8917250a19ac49380a5092904360198581091a131c4938317064a162c387810d13e9131e0198581091a103420880a51eb212544fa866b0ccd12c6246849b13321e1c5078783142a13b4019814f08261044666858f0d2227d48e8876f0afa257438788170961126e24684c713ea00cc24d858300a2285224dc411082600cc0a784ed102e1ee4019848d004e126a276c48d0b6d131e2468033029e104c208857d004e257493087b90b6e205a258c83f0219126e699895c821b00cc2068413021a13f2215c36b07ba10aa207c5ad0226062a154c78905510ea61ea849b19b2131c141425d815202b4012403380661e04019840f075209740c684ed07f6134c25844ed89da01446ae81510b321e144fc9279041e042c4b044ed89a605442cc805124f227344a8810b041d097612e8032875300cc2ae80330f120ea2260c40d082615c427b449b8096470c8f7855a875300cc1d484d313050ea6019840f01a20aa63c2899e8067103c019848d13fe0aa41d484c1091a49e44ae836b06ce126c4cc44ad85a20a021d4c48d142a0ea425644c1891a001a256c48d142a1dfc507443583c600e21d4c48d13fe0ea40c689030b4e10d424dc97509030fb4228c3c711a110d60a8848d0826104488487c70a5214c44fa43a9891a1142154c48d07522664260924f091a0ea44cc849b1206169c0a8840d082610444fa8783142a1e1c6808a0f0e1e034415484808753123424d8903095a27d41d48434895b123429789e5099626ea21ac5a702a2123420684ad142a10d42d3848d107e1f14884897502de0cf449f44ad882610442bd884d09d9126e24684fb093613fc2dd83d50b261234206921d1a02001c3498691095a22c449389d501463c8a2ddc48d098116de2d189e489ff05ac24d44ed881a104c2bd84f689371234206853113ea06344cc849b12ba042c3c18a150b260f54141921d0e0222c47c944c78e02156a260c7831429103e24688d5081e123446a88c50f021e1446f88db1aba130446042a9891a0aa44fa857913a90aa62b885731399097626689ec841f103420984110ae217e2019c033041e097446584c7055222ea263c789041d0976019820f04ba131c3c485bb249e2632263c12309d9123e3c089fc84bb083c019825d091e131c276c18d11fe01443c0890a898f083c3c484cd130d12c647a88ed1aba1374483448f91960aa4207c78911750aa6028878111bd097620784130b2e144c42787cf1c19083e019848d11aa27d4246859f041e12c4481420f891a493c2474033891a0aa412e88d5120600cc107848f942a12340c684518f062662107c4ed02aa1234206818d093626644ae83df06d6042c107881f108210d62478450841f123466e882d124d05561ea8593041e0a0c02584ad086a18142ad4033891a097446a84ed0a1600cc0aa84c70af215ec4ea8a15091a034400344c7891a103420985d5107e13dc1d4c10b098d0556246840d081e38c467a84710a8100ce24682a904ba240c46a81550af200cc246818d0f0e26620aac4ed0a1612342068155004e25740858d8502d603ac27f41558b3e103420985d5075220fc2fa403384ba12344ea8a0f11aa167c2858155091a1044013895d021616dc90e8a150af61c4c01945b7891a19ac3488d2b1429055624689d511aa13b420680eb09fe039405880271aae05544ae810b1b090976276850b091a170c20685bd0b6e170420784d30bbe17bc718854108e211bc2298cf51c6e1e1431d878110d621d443f867b01d638ec27f80e501de355c6fa825d02aa361408581450e3238543ad8e448bdf))) (q (q (ReplayFast.packedGroup 6 0x109a2eac311105a1e243c0878518d517362aa8de28b830b3496745b79792041c52145a5844e17322b5c4cd09b2137463d455d8a3e47bc13640918cca02422abc5930e8a0c02255c3d102ae0eb48f082270d8d10f636386f28707120c255431189ba13342698c94854f000c188427387ee09ca097c47324fa10f2095c5c70e65044e9348382814f136426684d318d90256097812b054e04ac1e881130236029c0ba85570129111e11382bf09f100f601e828283cb111c0f286368aa3046c01280a705051526239843d887a046a27cc3d10a9102ae05380aa84cb089c161826489db13342698c4a891b15c42b98ae488b31e043c28b0482fb05f42d7845882fb02dc08883f102f911660788196880b3404049875903a31aec37c40f1822202dc67580b7080a04440788593247a49e42b382d103a1101608880b701e20f2422c840488e70054004811a880b044405b80f105061014680859305422c540e8c3c912760e0432b81d101b9101605b82d101e10f4e27c80c508e503c605b819301e105f616580ba81e320642ea8cc6816f0444078817d0b4a044405b80f107a605f21edc6f1058e1b1a1e9c5870b56418c34880d10ede37c41c7856b0ec21a5c666853f0e3e1d6c3ab86f1034e0f4c44a831d2372469410d818b04ae120c44343d38952129c241851f22e20cf612b821a82fb044405b80f102fa418c20282b7168613145a5417d816e0cf420281110a7e0f4c1ef817c87a70f3c1e9858107be13442ee8bd687a71344535433d880a044405b80f11a02418c1e780930c8e0cf415584ed0d76077c17d848d0ea218da19ec111249e063c1e78d010e1e4874335906307be0f4c19e83db06d610ac66e8c91195a207c20ac0a302162c2a1edcbe1098a2fa219ec3df0aa20cf458b43d38b6e2b9a078c415022202dc1e983db01e22bf465a83cf105a2fec2158b5887671a140b640f1882a0f6c1e980b702220f7c416855d16b203c41d98a91013e0f3c5fd84b186d6041494144158f0e0f6e63184cf18ad0f4e1e98ca3098a32d21e9c78708090cf63e283b106d637ea0fac3d3122105f61e78be114ee0ed42ee810506d615f41ff8c99103e1c9c3d6917f067a0582078c18f016f03c463085c10222009c5fc8415196602dc57d83dd1c821f1c3d680d1199a2a3c9308cbe816f32cc0138bf902fa2ea405b8b57056e0f7c0688a8f199a32fc2be85dc82fb009c5fc83b105660f6c06480d1151e053c4168b570446027c35b8c8b0f4e05f43f887e903e9105607884b0824f1a4c19281270e3e1052078c789099a315a05bd087016e182c113815907ee03c44d58705034e0e0c01c45ef8ae215cc64c40ab81560092260c1af03621302176c2ed10220a0a2eac4cf1965171608581488b8317046308787198d17063c4878518c515762e0855c89db13b458482b31661170615b82b918c5157659882bb16b1131e2e5920a89831304263455b9ffa358219ec33d01460284518433d9686027c53b4111867a044465b84cb0a7e32222a8c5d5153913d63b190f084ff0b34882422d845a10ca019c03304fd131e0198852898300cc3cb441384520b9219ec783041304442ae84c10a7e044419e84f5098e0b2410481910b820f042c1809b0ab61ee43e187c5113e17142a883770cae104a2efd1fd0269104e37d866b0482104a2ead2e91695171656d84cb15dd156e2c18d331bb22c5a104c2c9078a1a541ec82270df6082413344c7822214fc08885c1067a13d40c885c5098e156c6ff87c70f5a3764676853b16a1131e5558aef15b62a7426380c901024b220f6c2cf03d917161678695259d13d627a81108ab30dd449d839119cd13d629f877f196a132c643433d822215642e0858309ea026c19e819117c22b9c69987b90f8a4ba4648433d8ab204442e084f51ac21ee40c887c50b6e0cf42a8c73b25d2308a27ac58309ea2e540c88ae7018a37fc3e387ad1a6633b42dc855117c2326408183c509fa0df4397903489eb35843dc87c5032213d42db40a5878a02922dbc4c515dd15662ac85c10b6e17546b087b90f8a1dfc57e873b067a30ca2acc5c10b6e15643bf85c5175517563bf8ca28b8b05bc3bf87c70b8a328a2e1c105020e2fc22e0c11114fe132c29f8a6a8b7b15ec389830c8b77028c126c223055e09322dbc19102210766157822303b1162e0838dbe8abb04440c984c08ab703140638b9c8ab31dfc57e44c18222315c29f84cb1885101662784c518ad068e3bf8c628223068c66481110f0631820b8c2c302e1068e3c081110f1231920bec2b307b6088c6b58cdc8223130400384c10ab23324088817d031a2a3a0bec2c90b060f040138bf902fa0f1411383d9127632cc1b18c3105ae490c0d682670d2a1314650417d85922e5c5ab809f004e2fe420281a302fa30c20d1cd3320d604140a783e505ae0d9c9219277071905f61c9839102fa068a2acc4c1199204445d4818d07e2001c547802717f2160c69987b90fde15642038b568ab30abc1118c8b196515466ec8d61168513063c084c08a5f0fc420344ff8f0a2d6227ec2cf08450446088819a89db0adc35844c1899a32da0f6c695220904460cb84c103da332400382cf02222ea40b884b1a2c63282088c2cf004e2fe41dd8afb07d60f1c0b78afb02a224ec618813702220d9c16b8249096107b60f684ec89eb) (ReplayFast.packedGroup 6 0x7322cbcfb922ad0bee684805f0e3e0224323867f0d160f3c1c082d105f6095c28e455187e6076c1bc816d2465151608f857e87430e846f344ed8ca21a3c37d44b98a6a1cf405b449387c613ba20cc419089101f616b807c84db4194136448d82b6159220cc49f083112068688550883318b48b982a285bb0d9c16e8d32861717dc18543118372291c0858a74837304140838bde81330c4404c81b908321204927818d0f121e72240c099037215c42a2841909a6015492785ef091a048c1f5896b0e7a30743c484810f3906e620c809924f210643c481b9031a13b20dcc4190132164c1ea87730e1e1e2426981b9249e124c2408bc5159a31341f584b88927124c55a8ae515821484099880d108d124e09180f507d6124c5ef85ad1771124e3e488090f8e21042908133183906e620c805501e102663c087890832134c02a8601194a124c0c6809b06fa2bb40dc8b9b02460fac0528b371692327c04c8735257d124e0c684d317ce015465283c715da03d43e488090266075461044198f12124c2cb86a709a61064307860114be4a143988313165a31346038bcf024a1cf42e187b88c1f134c1f78781099a325a20cc4930d4e16bc0ce84d307e204bc30785af0f022f9c1dc8baf0f721efc40287eb026630840528b490832027c32a82d1019a1bec5cd866b0499187e04f8b208927134c02a85af189e1e042498ca4837303d43c087cd184222ac91c81b88c1f1e0453e45f986d60ec41ff430586d60c122e1c83b20fd16d60858a548973042c25c42dd820a0b722d6c73d257d166e092812315791666092873d20fd11b639e84ba88a3088c40d4413821630ba1f7c3f1025d0c4e394891706e61a2c33f816d06250f2e0b6875e86471f5c2cd42a78e261482086c3cb02b20fd41b982e1240a465c19191e103920a9c0b6810c87431f3445581b886db0dc483a430f891e065a176c5c31492042c543410d88260db2066c379058e076c2da80cd126204341874229888e03341a5412f87922342093c05117e902ee1358269074208a40de82e506b5029e375921c80ab1e2405384d3017604bc0ab85ad0c0214c468092790ec20f54093879d189a1c3c38f8bc5165a0edc0858055180e0f941b382bb05ae2b3440d83f704420bb41d640558176029c2d78055033504be21380bb8622029c04d82c907de134c3c08451031a1664236812f017602e453e8b4918422f9c1de809f07ca0d9c16b863524860e0411a8f1a8b8b0b1c8ff459b86ce171202ac13100a916661bb893b0ae70e446e6445188a2029a1bdc3c306f642c2228c3ef08a21a9a176c23905d9139e87a893a8883076c10d44118146289a00cc00300310aee2cd83aa814f029c2fc85af09a61e043c2859917362e641e4805109ce2e4c5b48493031a2a9c1d581d516e9029e05385710ae615bc2fc841107920aec02891d1031a12343c28c9d062e075430f4411814e14c433e41d382ee42d2053c78509a6029c2668c94814f134c1f485f90c6201442738633014e104411181d3031a34045728ab515821c3c30741d38bf2074c3184411879204bc2088a98814f04bc1f485990c72088c31d8093055e05bc06287cb0fea0a1c8ad81cf0d521104053463b82ee1a9a31ccb2116820eac58946338bf21034318c12f09a60fa43c085f91692088c3188c210c662bb41f8863905522f9a31cc5f9025e2d241db82d70c6a063453e4635829e1f0492946338f02134c0978b49055e005c64b463184460fa43a4837701322bb40c68dcd14fa0b540a79253077a1f0204cc3ed04460abc1f4815102de03143e580990fea0edc1438be70c4b073c0f7461f82a22d0460e8bdf0e76181c3e341c5838a0462273c72909ce245c1be80890cae1d143af461b899a2bd2303c3e90cc515d60bb819685770aec2ba446d8a621ce215dc0510e710ad615d82b486370ee430342a786360a9a104c767041104ce1f2813282fb04bc0be439f88da48ba1a5c227073d08fe1db823e850b17ac1a540338c3600ca130c261050904ce09281328acb0fdc2b244e3877a138a01bc455006d18660828dbe8c1f042c1db922a8c1b1e0462e460b8f022e1a304c107179116b63c28c52856b0ad45c282b9160d0ad615a82af166915ae3568c5a85770aec15982b71619155e01e9200839b07340248045050500f601d803c8887085c7df821c8033089c00c412b82561d7a220c4430c961d1431b4429a1ba33c413341e78c42110200cc1e7085200641d6442985d207a421444fb878a0e0416592cc881f133426c878118f9079600d800d24fa103a097c12f078a16b40f285af0c124b32197c5af065e1e0464744f9899a102e26e878119790f663c28781198901c6038806704390d1e2e38f10849f019c85741e58a6e04bc12785ad0b260c046808557243a49e4028924b031a0f143ad875707b2102c1cd84f903ca0d1c2ec874d0aa1079606c81e5010e087c2b38568887b1be406786c6849f04bc2b582cf049e0df427d84fc849f14c4097856b059e0f1430490c50cae170421e86f9019e093c36391410ebd18261c0812e8beb1e0455845d58f022e422b5c5370ad516b6165812f8baa17d4057c7890f02133462e4095839602c434a85ad059a02bc445812f012a062a303c2d7020a1a8a300c78118a917e63c484ec887b1a3c2e485c7059a06fc21e45f5a496)) (q (ReplayFast.packedGroup 6 0xac00c401f857e487c1a581db044e02342af91a9227e380c00f81bd230617ec10c44098bf6460a203cad30efe2b420d1c1a318c90f2e3b1876500710c062c3830086530e3c7da4317801e32e2183c00f1c650b0e00783068577164c003c00f000d04ae22486270255001e18b8006804f003c0134239801e009c5e541e9801e001a0ccc329051d05f61118198826b08e44524127876e16ea02bc56b00ad006611383f309ea069c161822707e613d433781e9003206ac1334057970a1aac5bf405580a229c2007c055099a003c02b8789178d003e02a8135001e049c02b860c824f015c22c400f82fa19040be83c9172e05f402b84d30c7607343c2817d02ee04d402b864b09b2003c5ed81270a6e03c20bec13500ae18ca09ac63500aa133431880578f0a015a057c379026218e202bc78900ae02bc2668c5a81330de41e54057815e13942038057013220b40c6865b09ca014402b8099105a103c1778407039a02bc15d800f09ba2c9a02bc4e5080e3404387815f00a20f2405782ef0466073404c818d172e003c02b8785076e0e1c57c8aaf05ae0d9c1f085710216114202bc78509ca101c1778233039a0264007815f015e19b402b400f801e19341c0818d07da1d1c0f18625250e102403482e7007a443c29b813480af13941e48b970702101c90e80990d0a3404301815f00a202bc0be816f246a015a203c0af0b5e13ec203849b09ca01442d784fb080e103c1e480990b1e1dcc38780af062a13fc29b84d909ba2cf2203c4070f0a02bc2668a82880f139402883c9172e02643ba866b084e163c3b9870f09c60c5426c8406884f109c271817c89cb02bc27c449b8f0a28d202bc0c507d20edc157822300ae0b5416b8387050e0fb40b690ba884f02bc3c28a8a881f02bc3c28b54880f02bc3c28b8f0a6e2eaa0bec0af0f0a2e9a057c0af0c1e109c31a80af82fa02ba1d0c071088505f61d0817d0b5e0b245cb8657078e065c066840f0a6e044426686fb080e19ac6958a850cd21392236c377127615cc27344078f0232c21ebc53102210f4e1b38133024a202c3db8f4087431e0426c853d099a31f20f6d2e918f905f60f6860f02fa02ba0f6c42702fb02646ae817d078e0e840f681d511a206341eb85f507a614dc2ea80810f022dec1b3873b02421f521e9c5f5022225243e488090f0204cc5bd43a182fa0b3c0f5839b080d07b60be83c71aba07540c681ed08da0d9c1d081110a6e1e04551849b167e048475d43a18702142c092813701ae3cfc06480c5153507b60be83c71aba07540c687810c36088c15783b700ae005c16b8c2882fb35741d08d5d03da04440be83d30a6e13642ea43d39aba2ebc3df87eb0f020fa42bb853709b22cfa0f6cd5d03da0e863c083d283db19746ae8675014a07b43348781074119d66ae8baf0f7e1fac3c083e90aee13345a7457787020b441dc8577055e088c04f84e3048e036c33581ad25de441406e8671912a46e2208c2d123fd0e661cc84108cdf0b0c84b412b8892404c2e9812a8cdb0aec1c3446d8f022ca2093c12715762f041f4846c8cd315dc16e4663872228e2312c35b06ba0e440f182b08c13182430fc1050216298216ec12505b909b683e826c8b4b15f495845518b96154217dd06305f50a9e2bd82a68aab05642d2430b89a62daa0c2c185023100d601a830a89374ba45a744118822294a22cc78515750ece2c7874f0d2e0ecc3b7440b819a1e421ecc1e300c10f4e2668a848743136460d43998142187a154d1930505059e1de918102cd015615482ef00aa16bc1bd819a868741a435e432f8aaa472a18fc757064d0a96238863683830704814422f845e0a9213dc1590f4509d62e585c70e950156331805509a6183413d8281055616bc13a80990a16065c24d84ad08b20f9c4a480c516c20cbc3e582230e6a1fd4312828684f7198c30684d300aa16bc0cb850b0b5e02641ec827b07321644334837d07860b4432b840b0ebe150421e86f90c5e1aa41a1821700f60c7c0ba8097074213341e982af164519a613a87810c35102e8bd86f887b309d4285813708150cbe1f384bb07b214f426c832e8817116406281230816036406b86b71e89126e170837d03920fb41e18157039647840b6849a87330df41e1839884f70b3c27e839b03d6065a02ac05504ea044202ac66304f6015426c84cd0f02357429b8c7c8ccf0abc8ad427b89f209ec02a46618cd200e232fc6f70df2191c030465b8f0a2a82305c08d0049134e32d865f09a6196c3058d5d0cc1134e32d84d316d1196e3c082750cb50e66449839911a1198e30687e48cc31e145b6465f8f022dba32ecd5d0f02196e2668ba28c171e245b2809904f6182a325c4d317c91926050809f1625190641680988c1b18341548785099a2fb231cc749100518ce3c28781180518363c482a90c1a18cc31acd5d01310d4e10b83530ac118ce15484cd0c631e045f7460d899a2f1a2b5c6b70ad50aa62668789013209ec15444e3855e138a154c40b0c1a0fc4154460f81a20262272c4cd1851138e11184e284f31d0c2724275a3a2163c04c424982a20484124817904f209d491b425b85ae0f8412d44eb898e13aa300cec108c23af22f7c391108903de07b912a84db1c1c13645998b3e1662191c133024a0c8a2e1c551007116b61b590830bf107361ea8593245a) (q (ReplayFast.packedGroup 6 0xfbc0f4407d83d2439c03e8d5d08be009c0938d5d061e167637a85f4861f05dc18785a70b3a01441d5866e8b3b169c88487c700a2054430383ab09f1049e34d86a10d3a05bc3e387ad0fd2167434f924b243a15dc33581268983131424d4427818a031c21340c387021bcc0cb407d8d0e0484013858f06ce1cec3e487b500fa192c29b8f410695030606080c3098116460ce85910d731ae430d45278a4e118422d8fd68dff048c0928ac2891b0fdc1e88447091a06aa37ac4c5074d1bce1e390b08dcb028c04f84de8dc708cc367809f14c91826304861f14850f4e038810507a50d3e10c821f069e20da36fc6df08b6115482946dfa096118482d46db86d20dac34e46d587be0fa421242df87a20b7a1b8c3710c1d1b4608385ee8d9f0284051812e8d83062415781bc8c3313445dc4547862e13fa1b8c7830695038e1b880e28a571b7476e440b88e2488a07bc50301ed008e20584610045149e7ed84551fb113d674984611d2d011602290dc89e313c4360440f8f062c12205c40b08c61154769440b9d921174822409d881e13d41e78cab0962314c2058ca30a4e2bac1f5819314f6027429d8c9c8a4f103c258819118a513d620784f50962314c0c88aeb024614d465144f580e212c4629840f0322064c5758a7b07d6169c70683b90c321f1c65587ad256a014464e44b18816328c0fa8a7b081e1e0c2588cab15d60f3c9278071057a3272205c535081d07d6207853507be102c651840f079e01c40fa8b47013e0adc25641f5881e0f3c03881f522fe327438783148963063c20744ad876a12c2205c78319550f4e038810b15150b965c782b3188d05ee1728eb9004904be0bd812f143a13d40c88a2907be0dac3688a310a7e14ec5158a2f07a6042c51385270f6a1e1c4108a35081617e20bdc4f502f628a451283cf095905ee0978a1d032213d2097c6d11462048c2d383eb0a5628a40978a3502f61f243da85470efe28da2a3c4f500a20f3c5178a250216051c040853f145514ae3c38a35025e01da15ec36b02160af2256c783146d04be097853b09e904be27a86cf145e1b44518812f0a56288a097c16f0f921e7c3e388410b32289c1f684ad144a0a9c0978a368a5728bc3688a310a8e28b42bc83eb0592026c512810b0646289c730852b146d151e1f586d1146228bc6ae8a370af6026c2a38a248da314d427a46cf83222872366c1051ace16ba35fc2d103d20b1616286bf099e136c29f8b888d97171c94746bf858a0b441658b0d17421afc5d98193032228fc55783bd013e4ba43e387ad179e05845d381050e6201c235fcb0d03222e8455792e90f8e1eb46ec8193147d0e967d68fdf028241021a1d0c106850c860918125158d000e1d2800306410bde1b382d70e260bda13fc0a50d2a116413f86be8a930fd408e81e50a911afe265860e8d73131422c4685878a0b3c91245af85ae041489a45a1991611622c5c5ff0c0a1bea2a8c6df0daa1b9483044e58f06139223cc479008210ca038c5af00e22aec2d081a98b5e06a45f284d10a7e2f6a0d4c071157616bc0c78a4d0d7e2fd495b87bf0fd6162c601882d1636027c2c386b917f61ef442185a50e1e1dbc33582ad16da1a143b983910f5a207c3dc883b0d2e0f7c2cc8cdd17820d8c2a881a88d7f14ec2d746b98a6a16ba2d0c1911799162e0388abb0b5e06443c18bcc813b1684091858a801f003c04e4339801e0ce2359c00f21591ac60078aac8d5b003c5d846ab801e32a2353c00f15291a960078c928d47003c3c646a1801e2dda34fc00f14b11a760078bbe8d37003c60f4699801e305a347c00f18151a1e0078c388cfb003c63f467b801e326a33cc00f185519d60078c5e8cdf003c5d2466d801e330a334c00f190919760078a8e8cb7003c630464b801e3322320c00f15b918ee0078a208c73003c5744635801e2b12319c00f157118c60078c688c37003c628460f801e3112306c00f163117d60078be28bdf003c5f945d5801e2fe22ddc00f179516be0078bfe8b1f003c6004577801e2c922b9c00f16bd15c60078a9e8ad7003c5a6455f801e2d1227fc00f166513e60078b5289eb003c51944e5801e298a271c00f14d9137e0078a7889bb003c52544d9801e2a22269c00f09bd13360078cba8957003c540449b801e309222cc00f18b111460078a3c884f003c5cf4425801e2e0a207c00f194d0fce0078af0874f003c5f54361801e2c0a1a5c00f19190ba60078c7884cf003c4dc425f801e31c2114c00f17b106f60078b8c8313003c59d407197da003c5ff83eb00e2293472087c70f5a0624083853b17e906262dc816318062f944168b1b016b0ef41b04071801e2ffc29a83eb0b4e2fec09189490f921e7c0388bcd0f06300c1ea891117ea1384289800f17fe14fc5ed843917d901c6007819317fd01be3c38c4080330afc00c83a7044e487c1a581db07e626ac35c802b034e0f2c17484f509560f14038806e8123024453284cb14e5024626884c514cd01c604883cb030206740c485ef0b660bca037c3f3057e00641d38227243e00ac0d384f5078a26ac1e582e909560652022c53920c900ae3479280803300641148379057e0d2c89d806f00e21d4c212401f991e1e0c623401983b6006412f82bf069614441bc821480330d2c04682bf044e007c00c8267008a02d200cc66b0d1e) (ReplayFast.packedGroup 6 0x4140d3c1a71f4611547ce41a788b60aa2077c53f00fe19143758535009a106434581a70d7619fc04c85870ee60e541c9838f0a76096438383cf1a02046402f90630ec20c6404d82b904320a7c0778511049d086673781dd014e04dc33b81390b5608bc1798b80814f3db40738f2e809b01fc322868b0cfe026429d853f04b21c1c37583cf1a02046402f853520c6029c152802306320ae402680ef804608641a985610eaa124415680ef1ed90ae604d8125016d0ab674a8e8b1d1e216474d42a5911a47cc10c80090ac1095e5b18a41161e2ee400e8bb4814f01fc322868b0cfe0264053424f816e08f428481251ddd029e29f824f0a6a161c03f8773071e017c68085091ef6065203fc53b0a7e14d483183cf0b0e1c9438f874f0eb6471415280a70dd6046468490a907220e3c03f80b704ae07dc88e83590dbe14241568671094d0ab604885270a1e049430c81051f460aa62308f9a84af008c2f9825680ff161c375906300fe17cc8b882578d8a10b402384a90cca0cf203fc5870dd642a41d780a7238a418c03f9069094e095c18e88952372086a03fc31900aa342408c9063016e08f405c81611dfe3c1477d8efd1df21ef428780370f6a01fc0a342a58e3e1c943ad9063079e033c37d825706a508f6371823c836b39840ce4199a43a377c322819c81970f3c1fd84b10352032c9278c81057a044a065c3cf0f0e06a41d883dd01960152089c535016d032e9208c7a817f311c61f84c31879015605f8a1f0b4e032c53884e3079e29140898a5d00aa0f2453483ab01360bec49d82cb058a29bc19d812e8227474c05fc4e30322297405f878714dd02fe27180bf0a6a29aa05fc0cb14e2138c1e78a4503222974831812f056e0f7c2fc88210f6a207440287ef103e0dac2d5813301360fd429d83190232052408f8379019a062c6bf8a3b017e0662065c0cb148a044c535878314ba138c0c88a1f01ea1f1c42082a70a7629a2065c78314ba06d4140809b0786044c53584e30efe29bc0c8837d218a287c51d80cb14cd06d63c18a5d09c60aac3bf8a6f03220b241678a1f147604bc00b8a6682cf147c56741138a6a138a04dc2a5180a1a6404d8c1b022629440c88abf1272059c58f83bd036a30646ae82ad181d06d62678c1082cf1a6404d8c1b20c620b460c84d5181d044e1528c0503261a6204dc2a5180a1a6404d819314a1026e1528c050d32026c5b98113163e37643dc87c5032205bc55f411381362dcc34c82a5180a0aa455f816f0ab61dfc3e38c0f18321eb42c28695059e238c37b86fb012e188c0da832f0aa6044c363409b854a301404d914f163d026e04d8c190b060a9460286991bb2027c33982b90f72059c3e28389182239040c88abe81370a94602869901362edc93587b90f8a064455f92e918210aa60c88698854b0a941548699079e2edc0c78a5105862c7c831878718310b0e15b809f07be12b215dc7250c890ab69208c1085531a641548bb7079e0a92154cabf0d3214ec29a8c13057a3052152c783183508be2438665045d0a86296842e851b057c18c85b917b9096e2a886e10dba40c2129c87304a5088636481e883a3322c255411583aa001a084d261113a16f2051c073096501f621386b101920fca003c07d0146074412d8593000e07a408480d10d7104260f4810903d20f7c2fc881f06d6034490e8d01249e19ac38781150aee1a6c20a8678822b3404387921d0cd6493c068809307be17e440f87fd0fd220744028027022a040c085828309f219ec04b84d102660ab411080b724da19ba084c0270c1a1a741b48109103a20ec068924f0bea17bc2688599067214dc05b425b814606720e8c07d014607a40ce82ab05760c1c049865703a109160fb82a4844319f430783390d320f7c16182d7044108ee22c80c90849088608585ac83871b3c372855e835b0f5448880d108e60aa206ec215042e00f420d407d814601f4343863106c2009c2c780dd0c96133426585370695037616b836903d21cf40999143051a201c35482ab05660adc3d686ad0ae60fdc2e289ab044e1acc24686ab24221a9a051c07d01461a1c1b081e9004e163c16b818d0d4e0ee4082814f07ca091435680dd071a41ac0b08163012e027c35581c30ae503760f480270b1e091435686bf031a1a9c11084cd01ba027c12d83c50ae50376110858f06ce0ee408281610d9a1ee40d688050266192c1508573046a08ec1c080dd20463e24554853723750a8634284c50d5509161f2836705ae063435383b9020a07a40938573059e0f14122822104b61b340d686850d561314266425b8ae6025c050826b0d661aaa122c3b905ae0f940938573029e0e3412d906b035a05840b1809724e61aaa093c14f013e088c12240a3804e07a40518127091e0a84255848f1aba131426f42a1854215bc192870f1aba1674850831a824f07a46ae84c10d35028e03e8127061e028c31a818d0d3d0c3e2b8818d025d028e03e8127076e07a46ae80a3061d0ede319818d09b9028e37280a3031a18e2187c12703d201f41878d5d031a137c26284aa861f0edc1b381e91aba0f243b0863b02ae4874680866b0cfe0c3c408914719d61ac44478223055e09341d687e70802100c6f78fb0861f18ec680870f243a19ac1db836705ae0f241418103061220043f5824d172e1ac2093c15f032e))))) (q (q (q (ReplayFast.packedGroup 6 0x33422181bd0d82073c1f48223024e08941448287048e0b6416d86b50181028600c8196803f1f641a58d5d04bd006600f80a1031a031419c83c7018e37c41a583bb0c820b4406180190379031e0f480c58326028600b860f031e01bc07880170c1e2b2c1f580c50e6a12ec05040c5802e30fc06287cd11561f1c56583eb0c1e01bc07881510b46007c065877d018e143426784af188e034462485290141031e00b806f01e22b2c61f80c50b46032c3e4879f0f961e8409180c7097e153428940cb802e2b2c03780f1024630fc0638779096a032c7a3849f1fb9032e758827d1ecd031600b92e9159501be00b85350c1d007e037801f002e30fc0c78acb25d21f3c00f8017031e2b2c0a88c3f0b4614d40b280a18a763102037c193003f097c26282e88033031419c83e7002e183c49d809b05ae04841b3817904921f244048341039e0e0432b83a11eb5005e3c1806f003e2b8400c8b3f056e02845c8801718f9028605087cd115601bc00f8ae10b4e1e1c647865702020f7c1fd82c718fa131463a86fb0a3a033c34686a90d76170c3be84b901350286037801f03da2b8200fc06f00322cfc1ef80a119ba007c1b4809a803f01bc3c38c8f00322cfc0b78055003e1ee43f782b7019a2e441118c8b18f90286080806f00322cfc40f87ad0196007e0808bcf03510066037878707f600643c1801f17ba0b340dd837f0cae319c10f806b244e021a041c6950df500661d8806f07be00643c18ae106d602845c882b301050286037878307f61e1c00f80a100aa05c463a84c518f902861fd85d7003301bc3c3810107f61e0c00f816f00aa028400c809b035a044a050c6950b81006603783df18ea028425682b300322e420d6c323035314ec641406f820201bc0d681a90f0e04041fd80d1105a2cf456f8135085631ea0d6c101031e040403781a9905a06a429d810083530154080878707be06a43488c81211615f41e785dd17b506a602a83fb035202dc00e859f029e04042c38787167a32045e7857d09c21ee440b847f0ede12a425187250fd906a629a810082df063c080c3fb06e200740f440cb831e0152037c01d07f614ec09a80cb0f0e0404037853515be0af464340cb831e1e1c00e80cb15bd059661e8c43220e30fa037c01d00de320205fc10100aa0f3c18c80bf17aa2b6463783b90b0205941f587b91af21f140d4816e817f015400e81a9035a02fc93087bd10861ee43e2857d00be1c3c290816f82de14d456d416f82de14d45c541ad879e007403884d517a106a6675801d017d040600e8191017e00743c38c81003a01540fa8579079e06a41b5819107be177484582e522fe04042aa41a797a249846374135879e00740388787178502be0c9831881271b3c52340918892174c2e88012809b10b438382ba803b1d9c364801d000e024429d804c81231d9c364801d0a7e001a026c7670d92007400383cf0122024c12c804d01130c442688318809b1d9c364801d000e0f3c0488119009a024c322868b04b2022432b853f0eaa10b405786f9041a03be27a846308ce3e7206ecef91dfa119473b40af8ece1b240039063017208f478087791e09024e3ad80888027112c00980150b29024604487670d9200740039063079e034490e8d01031e493c0c9867f0e3e0244163840481230f540ab87610125022602686570de21d9c364801d000e147416382fb012214ec04481950cfe1d9c364801d000e418c1e7876102ae0f54680871f01270fe40498283071608c409a40939022165a044c09101121d9c364801d000e14ec29f804d0cae1bc4335853505f602dc28e82c720c60f3c0c78119015e024c28480dd063203bc0928fcd08c23f42077c257020a16d206ecf931f2e3dbc23082b8815f0374057809b06ce0da45e140dd81ba0dac30f40dd84ae0da42db40af816e020405c8119034e2234057870f0e9e06b406e850909220bd206ec0dd040603bc12b839905e23bc2077c12506623de206ece9b1cee3a2c19b8398815f04ec3af40938232037418c80810c010246026869101221bc2044c7670d920074003853b0a7e013421687070bfa191200ec0af01de1a2c33f816d0d260c4c026801d039a024c323837903c618dc10d853f0aad0076057801d05f6065200ec65706f20072016c2930315007605780ef0d221a4c0c783130a760fd40c8868b0cfe05b4335875f0a7e14d4387871f016e022406681e3250e0d7416a811f035a007409780551e821ed441081b507be337200ec219076a393400e8105060a497c016401d803a2f7a0d6c1ad04320ed41b5801d162606e41ef812716d100762688b67003a2c4210cc219178a13445e14219862a31042688c4c835b01540d681b589a2297a0d6c36b09a2291a06ec0b91dee3a447cb8f9308ca08f2057c40d0336067418980ef0d2606b40498647249e0734345867f02da01341bc80af03c6037410d82450a8103be02691168123191c328804d04b237c438f83930cc101363b386c9009a001c04886470dda024c0da4091809a02443b386c9009a001c3758e610d260c4c0ce859307aa07340d68093116218bc06e4091a43a16fc37d400f801e1b4426e407f86f204da026c04d0dd21d5c322404d80fe14ec29f82590c8a1c1c375867f0d160f3c680811900be14d404c804d083203bc01185090a4e02dc09286190122) (ReplayFast.packedGroup 6 0xcfc0fec7551ff5074e7db8021067e218a0bcc1631fe605e47f7811303a63fc20bcc26f1f6e0d8c0b1817900d6085a0fad10f1f6d074e03681791fc23eda0bcc14123763df20b1c1d31fe2058c755847b02f204347f780d1008214b4277805a82f3195c0f4416383a63fc409082250a66058c30e86211ff63f8c0fe8fed028a050c7be885d1f6d058e0e98ff10242193c10c84751fde00bc02c80e51e9608bc0bc88311066212441e80eb1e1e058c24481d503e9058e0c481630da608a47fb422f805e03947a5812100b212d47fb84c50452062441286c3222605ec0758f0f201e0dbc7db82431fc508a62f890c11fe908960f4821983a63fc432c812083eb403c7db41ed82d637da0ead16f03a90766004843283a745947db846f089a074a0eac13f1ef9074e7558135027e3fbc8c78f7c839f1b747ef41cd9dc2048482c41a38efe2b22063c1a30f0e031a0e1c011112a177a0dec079076d06ee227801e83730f041df812e836b1adc22c41ad8dd645320d4c4530c7d069e22991e88313114c88a417b88a610fa0bcc453226105be229843a82cb114c321416388a6134a00bc4d1002d0586264801682a3136c00b413588c6005a093c461002d048622e8016822b116c00b411388ae005a086c455002d0406233801680a30b8402840f58c2e094a078c3f502f503be1dc85ae81bb1ba4204402b859a00aa001c397000503462ff8478819f0f3c01340bb87ea02ea065c3cb05e5031e3c18cca818b15ec2c184d8818302dc91e81108103020400b40bf8996005a05ac0e71d05024e324809280df01bc7438eec80ab015400b40af802e03bc44485e28143181488e409b8872005a024c0490abe13142b5404980f2057c0e1853d0091025e0af8375059e0f149664079804e42dc03c858f0792023e0f486c9022901e62ed802700f218340e986330a5e42da03cc02700f20c2c6ec82af04461ee43f78c8b074d01e603c90b702be13ea03cc0270c1a07a46ec87b91076074c31980cd00f21a7400b85370a7a17542cc85ee80f3009c26583a680ef08cc024c15f004e04140ce82d10d92065c1f883b902c21f0c44f801d0702195c4688049072219c403b8007019a41bc35691bb06bd01de0af8583011d012632b815f004e041400b819d07020b4410f821d0be60124208807900ed01262f985670ac2012406e408f8ce2023c1a9806b03e246ec11f408f8ce2023c11f8eff0ed200fc2458f02811f41cc8dd4077820a009c040808f10f601dc04f84cb0ad5023e74a8e9308ae3a5a03bce7d1cfe115c740406f81ca038473d4055a4a23af422e903680a30dcc56740238b1610ca00fc47d0046005a00cc5190a96145a00bc019002e007c29d860e8033007c00b806f18860144565801900aa31042be860f0b6601dc05f8135105a0ee416e831524c22cac04d870f0f7e027c1fa83b30ede431c3f5866b072209346a38b7c80ef006402a801f002e310430780511596041c03785b3188613842cf857d029e31241e08ced0f721efc3de883b102e1fac421859908fe169415384f701361c3c5e1841d0efe04341b98c471656027c03b8c3d094a128c918866b048202cc126875f0036023c5be86ef082e159203bc01f002e0144565806f1886310400c805519da1ee441d859901361ef442185a50e1e0a9c5e1810d16561dfc62387bf0fd607640668b7c80df007c0374051803e006403b401f803e06440608051003e030404b80a1003201540578163016a069c4168b3924c22c42060c0970142007c00c8055018214ec14640c18142006402a83b924d604140b080c1013e2cfa060c0a1003201549358c7d0182026c05284cf191d030600c80550142041469985431c4a031a04bc097079e007a04bc0c1018e028400c8055018a238c04b8ced1ac237646378b390efe320427e82cf0d2a0ca2062cc830142006402a92b5070a2f3c59f80cb0136007c39d87c90f3e166406240cb85822e4414082ab059e323c3578c7c818f007c050801900aa031c5708ced0a762b62063c0a1003201540638ab30e622b640838bcf152e20b40b18ad4818f028400c8055077234cc082858102c22b54416809f152d028600f80a101960644559801f079e031a065c01f018e161c8e8801f01421ee43e280f50a6a2f5a063c01f01421ee43e280c701ea032c00f87b90f8a031c07a87bd108620ec1e1819115c2033c29d8ad901e22a5c1bd8aa501a22b7c0ea8599013503c61be82cb0376382a068c01900aa0f043df87eb0ce6027c91440cf80320154387872f019d032e0c88ab2818f031c08840a18f721f1406380cb014203d408840a1803e064406580a115c21dfc56f40cb818e1ef442187b90f8a007c00c805500be0644028870f01962b6c067c5a515b1032e00f805103220f2400c80171c1a047c38e80bf07da0ddc15887470c49028605080c18a76007a050c0c701821d9c08880c10f7a210c3dc87c5003e0a9c07a80a0818f14d400f40c1803e007406080c58a6a3222060c01d0f721f1400f80f503222b82050c19115b1007e00c805503d21b240138229003e1ee43de80a10ffe026c003831b0e2619f41148805013604cc2988668803f006402a802704520ee40f4926b003d02860f480a50f7e1fac3dc87ef0142006402a8027045204141dc81e904ce062404f82d103aa0dd41c8906f0cae)) (q (ReplayFast.packedGroup 6 0x9c0628cdd103a1fbc183801d0f06089435640978cae197c37d868d083e0d4a046c08d012e08e2046c00f011a186c29e8016811b07a406686d5019a109400785310cb6167c046873502921fd445481b50ef9023632b83790b1a09e43af872b0a02141406d839105ce05d4056825d015204b404640db87ea41bc1ac835b03c604a401c806104ba0e0a04bc02b03d2003c04184ff013e14f403b408da49a03c2015c1e9012e067434a83d101620b34015808c812f025c0f4801d040213140b140c586d607f204bc1e904fe1ae2007c1e902ee036c08e8083018a009c007811900e616e43df87bd0f861fac421889f05a20fec1e08377014a11b410481bd054e13e404b876d0cd644142a04097813e06f41688769012e092c17f8f88812f0b440de80970e2613e4157816f0cdd04760c6807281b701cc0c680c901b6007404b857281b701cc2068073031a0324336857d013e0b44013858f001e04641bb822107d2088c15780db1f1102661d887b30f6a1ff441085ce812b02040a64073804e0254039801d0b1d01ce0138073012b009c0cd809507ea02642c8819d06f2033410c80b7026204743a491bd03ca1524242866303c2182c0ba4219813202540cd801d0c6219d4389857b0216492441f87ef0d720526066842504fe13fc18382230b4102660ce821902160dac3c183b1033602541fa8027003a033432b837904421b5415983ff10421ed4114831707a20b347c4816b00560234341809902921514399422985660dac1d883ff103a1fbc112c22319161332110c01d019a1ab210cc783003a19b204ac6c9000e1e0c36480070776009c05d819b0cea1a3c38983e506460b5c08580b706121fec22c87ef0432109411d86b7098a199c30d84ff247e025427242198d92001c1dd810b0d1e15ec17b866b0cae0b1c37d414b911a052a009c0130ba61122100c7830d5507f63c1858e83eb161441341ef83de049c086905683df413408a9046813b054400b809c83cf0044887406580ca079a097c125025d075e05f8cbc83ab075408681211d95075682381351da9074e74b81151d2907460e88135024e3b020e8cebd020240e20d4c1351fb105b629f84a721561b2c2638483089205b401c41a78eba0c7a0c3c787081d05f609a8edc82f73b14090903e82f32a34082810797ee041c527414b840247540f7401981360062041c083033904be040814a8107020c01381e90cae09c435f84ab01921a7c26e836705ae02fc37c86a9228614dc32e40cb81961c0c3af408383d2020c2ba852f0c75020e16885750c761144013812f0106088c0e880c90d3e13741b38083025e11441f082d70fe20a3c1c08dee819307a4168893b07220fb4052812f06ee12ac0cb816f0cae114404180c902fa1cd41ac81e3087902e616886e50172019a0b7c0cd09cd05b62fd801e80fb08b4934406780ce195c7908115024e040478f8f1d073e39e2033c07d07e2108c29e818d00ce003c77a407d818601f428341638f061332089c783000d02ee36d868f06ce16ea051c75f0a7a1cca046c26b04560de40b680ba810b14f433c4083831a05dc22882af061d01ce3c185ba80cf0634013811880c7005c05f86a480b3007c29d8432806f1c3401c402f9da2043476d40258df21bec04191c50e0e007a002d19d02f100060b18ff30dc2000475581d300023aac08980050a66058c7f980251fc6019c78780371fe211a48f680a31fde3edc01781d509120a1201bc0671e1e00947f180011d5600dc08980050a72058c7f984370c2a016400f87011fea179c0d48d4310d2018c7fb4067800203ac7554063853a39bc889834f069a05ec3148ffa804b00040b192c4800300dc08980050a66058c7f9847708e2016c7f78ff100ce17ac30a8063101e06a4787886b10d200ec04688490d8607ec0128fe300023ce2031c1630dc23fca01bc1631fe6044c01b84711fe2185423b8fef0bd60014299805b00ce1b8440781a91e1e21ac01d808d1092085c01280011a860dbc7fb403782c6087a002c113006e3fc42388eab00c601cc0028fed028a050c7be8fb7030246c2002c06303fa3fbc08980371fe211c4755802f02c63fcc2f5808510d621248b3910d034e3c3c244811308e23aac0ea8fb7000a3df43ad84f31ff1028e30886171fee0dbc7f1408580c600dc7f881631fe607f47f785eb022602147fd852301463d247fb8611035102160b18ff303fa3fbc2f581130c26271a031c113006e3fc423881f4806f07f47f78163086e007c0b7805b00ce058c7f986150bd6044c042821910d621a442486c322ce3c3c04680250002350c7fb927d06de09c40eb8fe28003459c78783651b8200040318065006e44347db8fe31fea122407e851122d20f4412a8351075a061c09b421982c6397c7f9416f83fa058c7f781131fe6142c10c861502f605bc00084c5099e0a1210cc11302c63fcc30a85eb106a21c411081a883fb044c23b8eab02c614f40f486fb0e0203ac78741f59d56074e0728f4a82f322341ae41138226058c7f981011d55044e0bc8fed022607ec7f1411383ea142c0b18ff30c2e05e47f687550eb63fec7fc86fd03a6058c7f985251fe2044c1378fee83eb058c7f9840b1fe2044c7f7804103ea058c7f9840b1fe2044c7f791711ff2185c0bc8fed043245643f08855230a07f210cc1791fda) (ReplayFast.packedGroup 6 0x1d743ab87530182147c3a08ec3064e3b94029850f1d5e011c17f8ea7065e12a403884910906191c24a40638042075402e80c321f50176010805d1daa045476e405d8202048482b4029a12a449a010c0e50042049c0be4021819a053c02e813102b605548b9901b0a2a3f8409d8fdf00a600843ef87d302c6031428d8063027e126428f8fad1e56402c5e980290bca171c0db90cd05de11ca0b1cfe11fbe0194281813f1f5905560aa815b829e4134072c0bb1a1903360a78131019a4134313832b01ca3d92066c431019a002486685c700c610b202ece631c7e17fc02e41558bfe343486a800900c610ca0a7c10102633b2c05d80c300cb112c22485c703b100c621b80311f1e04c406180d0806310dc10881f7040608347c08f851f2e04cc31091710082443c1938faf09de3dd42fb82ff1e6a3f9c25b87df0fc61f4c41a91a10366019401882331dfa19c40558123156d05267d182111f1903d608a8f8d1ee63e0c101820d1efe3e542f6815101e904ce0998115024e3e6a099cfa3021a3e72098cf8b021a3e32073d04b0136463c7d580e71db605143ae817a81cf084402080e68137026c0988127022a412a098c12f0082026c098911d23de179402981330db2052481f910f010e3f7403580f520310526020820d01cf40bc27780e71ecd04ce08a809a8263026c08a812f008213bc04d8503026245c482f8f670dc217a41378fdd028240fc10681fb205e406430b8ee6826304547d5412f813604540808eda8137416c04d81211dc5026e82d810d20a601048b884ef1ed2026c106875e8137039c819402f805e04d4090904a8093026c5418caf0092316a096c29d01b104a61bc8490823b0e741d1815901761d4c9438136806f1d5c328803682373e740808e928227044c093810d20b1044e824811520a1043e8168115205504267eb81151fb10416784810d1e1503c675081271d4903be77081271d9d00060fa800081bb05b4000405980b2000206dd0ab000103361508000809b0134000405f80be0002064cdc9000103162d48000818714ec00040bb8a6a000205cc53f000102d62d580008157063c000409f8322000203cc5b3000101ce2c3800080cf161400040458b620002012c0010b0a188c1a14013802604d40938ee28027414c0808ed0801f000429a8001004a05c400983d100ce09940f981f1008a003a033c013004a019c0ee83d101560afc113807902b601cc14d81ff0df101e60ef81ab257a07cc0df81a480e713a4175870d02b60a6c2e286570eb6043a033c17103be077415f81db088e0f4411381570e961d8c38483ad05363d34043842900cd0096000801303ba0afc223853f010e027401281ca807b048c2cd87831591004e15f8079007a004c012c001044e01cc29f85350a760f442c480b11c0e12940c286890ac6106407c804f003d004e0008227007a01cc29d8473031e14d4013853f057e01e400983d1004a022e041801e804b22242278025068e46d4846403d800214d429f853b057e01e40e5803d0eba009404e403d807a0216000853f0107195c04e4073800214fc29d83d100e6012c058855c80f3000429f8001057e111c009802707a2089c11984ef010e443c151801500da020c0e5842900f202143aa82070a6a016c05b808b011e23dc3e8810d0d863f6c80b802120b5023e7ec90530a1e4112045c127022a3d8c073902a810b00041e881cb1b92098437d809c8107000400a84470a76046a03cc20b01ba4af201ec2bf0439004e01e801300020c04316924f031e111422384810115004e000803d06021744107924f0ec216240ab85350b62004a01ec001041e493c0aa921d22fe0f442c488b10a7e1d5c00f803d010e005423982611b9101de0c3840680e7000429d853f04d9019e00087530a7e06ea031c52d0001009e0c98000801f477400f40078e8648ca000c0730002030c05d400180c601cc0bb800f031a001c0418001016a15da000c073031a020c03c8177000e160c69987bd0ffe1ee40a780630372000401382d701de0f9413b4027804e003c05f849a804f01cc0c6800f03d2020c03c8177000e160c69980010f7a1ffc16891050cd6042401380ef0109009e03c85831a661f0c44f81e900e60b44882866b061a042411a82f9046e0f9404240018106027c0f4807300f20414031802705a21b2403b80b900ce441432a84890ace21ec25080011f163e3c0d781b10312427c0b2400783d21b24003832d001e023c06240bb80c607a4039802705a2195c1c0843d0df61be43178352811f01cc047819680c7018c0f4807305a2003c27340a3821a3a8a031c1e900e613ec16883c511a20e6c0f58b970cae0e0436480070ece009c276843d0df2174c31580a300c501ce0f486c90336003c003802701761a3c03985ba8177066c0f486c9001e044a039c0c90f6202d404181e9031a01cc19680bb003a14f409783d68193201405a808303d20634039801d02660f5a05ac07924d61ee43de87b503d2201403c8367020a007409980b5022103161b0800f0d0d02d629b8094815b1d4c0fc8ea9066a3a72054c12503460c82047c3c70ece064c047408d816a3a7a045c2bf25c90126270808a805737dc8dd400f8056003c05281e8801f00ac0f4800f031a03241bb827905a2009c04b8048805707a406681e9003a00ac2a386d5011a))) (q (q (ReplayFast.packedGroup 6 0x32c030400f852a18bc36383490b9201f2005c0010172030c28f8005001645c43af8735001e0c9c41181030186447430280b9008213bc03d8045017602dc043910f005601ac0c5815f06da00b41908387028e1ec43e2883b1bce006457940478f162b22016c1610dc21bfc0e7400f8002030c005911d0c0a02e4020802d221e003a016c0c30172002c0148001223a1a5c01380410a3e00140388087017e025c62d8caf197a085c1b5810b0e260aac04c8094805311cc8dd400f810e11cc37086dd0749002e000800f0016009c05c80050176030c09f8f0d02320e2c23980ab0752034c05b80770102056c070400b801e002c013800101720304061851f000a05740a280f1043e02ac30482d306d602fc416878317dd003e0138001017201e402280370186147c05d800f06ae0c9c09f906702621b14391801103061244241843521dd003e007800b0172011401b80c3000a012c6fb912b01f610cc00d82e302ce07241cb849905a603542b4400b804e000405c80450186147c00280bb0016003c01686c5064e208c07b8028805b012c09f8441092100a610d821f005a0652007c001017202ec061851f04a20f34219805104ea419a005c027000202e406080c3000a002c025811923de0ea4007802100520dac038878b017e2fba014c0bf18b631743398b2e8017009c00080b90016051409f400b8172009c00080f10182030c28f8005015618241b4836b017e11045dd4001808a009c05c80c30a3e107400280bb0eae1d4c0688741231e069c0058009008e000405580b70cae00a403783f70316037405686d30ef2012407340dd825a0372037c0d901aa062c1c783f501e602b402b806f06d2054425e40298cae00040558181017602e4061874109220014023918f0a3e069c2ff80d10ea601e40228037004e193401480d9015a015c037836b01931e1c03840ad80b23a640908fa68053030c14885c3005249a2000c0b9018602b40008740815b030c0688145231e02e43a080470ea600140ca80c90cc6001405d80b70172195c05f86ff00de05442b48081015a135a06ec297042901de0918076812f01ac03a813e806f001468f40278176030c05c8064800b02e405d80c3012e019406e8005006e02e401380c481bb025c046c0bb01723432013c0050172030c046805f019e1d5c0e881410286009c06bce93024e3a5a013c0270231023604682d1013e02ec08880a9017202ec04b80c3029604aa04bc08d05a2001401b809f017602e40618097003e1d5c3a9805f005e044404980a30152009c0e240a38146048409a8fd68127024c02a4097811a0b440028037013e02ec05c80c30a3e025c3ab918f034e017c0138111017e016406b812302a22bca06bcf7302423a2a04bc0b90186147c0028037027e470c013811922560f0c945408d800a00dc05c80c3004e023404b813f003e04648e1851f1c15025e002808d017202ec446821c811b02ec05c8d0d01761d5c02f81110ea6009c0028037013e02e40618657012e00bc02a808d01ae024e04080930145035e08c837b01ad023602986e7010202fc046812315e5025e04f8741008e15a4000c0090001024e28781411d29001605c80bb0186025c013802b01ea00140b4820b0125001605d80b9012e03d406180270056001401b809f01ba1d5c068865700be044405480ed81da01640868f7081db01647b940dd817602e404b80f50186009c0158037020a01ac10b851f01ba04cc03192cf028205942b380ec820b46e404380410266018c0a0816501db041409380ed1f9503d60368213111a110a04bc005017202ec06182d10422025c013816d0816037204bc027017602e410880c30056102c049c0370172030c2a7911d0266018c0a081650063049c0868fda800b00dc1f6800520ea07dc14040058172009c7dd867107da00dc2bf80bb000a027c0618119006243a42ac81f103fe01ac2ec805b010e0104099806301ba050417e809701260412018c0270186046401b80b90176001415582d103ee016407a80310291037608c80a5826601660a883d2806f02ec05c8037013e079a01bc0b9006e027404f8145017604dc1f680b905a224ec1c88af70cae007a01bc09f028a02ec09b83ed004e02e402c82d1127602941c881c315ee036c253801f0ac6120c1208647006d016604f8145017604dc7dd80bb0022009c05c81c301ba017c3928fe10eae01620a2c0bb002202e40618741028905b605d80c3223a45c42e585c70e961d7a083c16d020d05be0a8807082db0bbc085817882cb04cc0a0810882ab09041ae40a9824602a209fc13f01e10516061851f0436004409b83550d8a1d7a060c0c10242040481e413f82aa04fc0a281211f9d058e287815b822a3a920aac0f1018205040a7cea5022a3a8a09dced30c7a21ac3e9910b033e03043ad8ed881e3074c07881211f4504c63af846b110d000600083e3085d00061f1913b01a647bc00040e19cfe038474440f18202074a075c73d18121e0c61740e5892e1c1a066c0cd1a06049c67c40cd820204d471c40c581e204040d440a381463a82060cebf022a3b02031c063021a049c81e4063a072045481b405da3e61be2029c053021a04d475b40539d6a0484815402180a600840ea805d01861d04023812101d63ca2029c06300ce00840ea805d1daa463c0a880bb0186) (ReplayFast.packedGroup 6 0x1c05f80ab06c605440054007802202ec2058007017202ec00880c3002a47bc00b801900021d7403b80c48033000405d807e802f0e040004015817202ec004844a8023001c00b80b900021d7400f80c323de012c078888301ca1c0405d80450032004404f837f0029004605c80010eba007c02580f1018602ec008801b00ee0df41bb80a905d9006e024814e8033003416f84eb219d005e00380010eba02e405d80c301420444001800506fe0de41c080310266048c0928015015600da00ac3d3020e1e2c3044007800e005c00d8001017208343ad875d0176030c0888003000a0dfc1bc820704d20054020811303de00c409984a70ed203a40928412802b000405c820d06f2000c3ae8087002a009400c825a804b02ec012401b802e001c05d803b003600960888001017207ec10687550eba026c3ad80bb0186000c00284ef06fe0de41c0820700e2016c012911d0bca171c2e486bd005200ac08580ea80573ecc7d48f8701be3eba014c6fd0606029c28781251f063e9c7c680331f49009608983030265006e01d8001017208343ae825b0006021c1bc8015003302ec000875d022202e401680b504e6036200bc0010eba02e401080170dae02042954017800e00043ae80b900421d6c04080bf197a1da40e681151db1002e5418caf197a0f0421040078176102c05c80bb0186019405c80210dba00043ad875d000e040407787690172075a003c0b900421b74000875b0eba075c3b49051026a03ba002c0010172030c1bf80288007000405c80bb06f21422000c017017602e401e8d0d0eae0004061801900aa001c005800306d60ff40298657040a0c9c0644003802e02ec00381370006019c01e81830156056400080c30ca619341e5802b027200142b185cd224e1c2c25282631129001601e864d0ca60f2c00080bb002e001c09b80030cae009406180b9000a1d5c00c800b02b202ac00d8067016a1f6c68687530ada120c02780390666429402b80ac8057193432983cb016a056403380ff01fa49ec027401b80ea07cc05783270c11001e05c8001017600f468680170032015400280070cae07e402983fd0dce02fc62d4007800200f400b87530eae000c03380050cae194c326811d000e006c0bf92330ac617341c784a501e6065405884c680370f2c00180670186449c01c8483008a15b2003c3cb0006019c06180b507ea001c893927b0071006601e8003000202e405d8069221e14248dc801107ea07fc329864d01b6001c2f04017817602e401e8d0d0ea6000400280c3002e02dc32b81ff06ba006c014802b00a2006402c80bf01561bfa015c001007a005c05c865700061d4c01280c3003600a400280bb016e343401580ed0282011c0868fa70ef23eaa015c001007a005c05c865700060094061801b005207fc10880bb1a1a1d5c00280ab1a02124c0e582a300ee0ad4030401b807a005c05c864d0ca6082c3ab800300ce000406181a72196208c0158157079a3c9401c848302d6129200bc0b9000202ec01e8d0d0ea61d5c00280c3016e005c017804302d63c3408b801b01f2345c059402f817202ec01e8d0d0002028c3a98005016e01540a1802f0a1e000c25388a30ef23b5a01ec001000a02e405d80c3007a007c0e8888d016e3f8406281410286048c09280d70896404c6fb80ab06ba02fc561403d8172000405d80030816018c035836b007a00c403480c323ea46e404385090266129c01f8011015601bc3af832704820ecc038878b020d01be03580b9000202ec001840b00c600f401891f500d2021c00891b901b6120c28483f5094e0dac061874f0c0601bc03c80070e6600740644079817207dc0f181db087a05ba037c0cf01c61c8c0d083d9038d01ae01e8001017202ec001840b006201a400280c323ea46e404385090266036c253803f00220fd4055860903820b841ab872315ae0a2a01ec0bb081602ec05c8001000600140618063028204cc01480cf007a01ac6fb81ed015602dc2538077023e055405f86fe807b02e40008063028246ec099400380f202e404e8083017202ec00180c3007a056405a8090807b007403e806f017202ec0018005202622341ae80b7024a00f405b407780ee031a041c0b9000602ec0008d0d0816033203ec00301723f82037c0b90176000c000808d08160312030cfc9021a3f1a028cfcf021a3f32001c0850005011e023850f206e05047cd4047a07605047d04017812600ba001c0010172018c00180050176030c05b801f017e00c40918141026600ac055801715c500c60188108806f135c023859a80333e4c0868f94801f030c0678d010231002e2488137015602f2001c00b0176000c00880b9221d000e00080b9018602ac005802b0006020c0448132800702e405d800b0a12443c01f80c3015600ac0c1807903820d5c00181a104f61c8c0fb81e305164b3c04e400b8172022c000c0b90186009c000813d21f61dac3ca80f1027e022405581448003002c00080c3001e44742e385c90c0a0f6c2c5400f8016000405c80c30a3e003c37880190435003e005801d000202e4061851f001e1a540d6821e801f02e400080c30a3e086c00580010df602ec03c8045006e02e4061800e809304840808fda8033002c0008079008a00dc05c80bb018647bc0728605009600642e98299045a11ac24e40198d02)) (q (ReplayFast.packedGroup 4 0x1d540098779209d002e00380bb01720024000875d000600143aa8013026a47143bc8ede800b0834036805c8007002405c80010eba007c002813300161d6c089875500060434279905b0dfa00d4006400380021d74004801f0006002c003801d0eaa02ec0478110801b002c00480010eba007c003801d0eaa02e405d81110006023c103810d200d002e05c811500021d743ad80090172044c00f820d000e1b243aa8127003e412c08786130bd218f443588690fa61b0c00581fb09de40540a98f62801700ec01f8f272022400a004c0010eaa030c05c875d000e002c013812f0a3e1b243ad8363001a002408a86131db23ab437e85e902e604ec435886d01e2053443f88ad00961ed401191ef10420aac01087690e321a8c3bd85f88013001c0138001001a1d74061800b1da6000406180b90eba002c004802323de10cc16383450de1002600083810eaa1d7405c812f017600240b180b6801b02e4040400b841a028437d4009800202ec094400780021d6c3ae80b90186001c3b080731162017c0678199001e34041ca8011009a002c8f78009001a181488e80e501e20114278849c802300043ad80071a02003c067875d017202ec061801108160292008c01100b2035a008c07b026a016408d400b8c121e1c1e940078172020405c80c30002) (q (ReplayFast.packedGroup 1 0x2e405d80070012000c00280130016003408081270ef23b32006c0b901764714001400b817202ec00191c500021d74004800b017602e40038003000a) (ReplayFast.packedGroup 0 0x87550eba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31738 : (runProg 6 (evenMask 217) (s31738,get4 s31738 0) p31738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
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
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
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
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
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
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [12] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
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
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [12] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 33] [12] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [12] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [12] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [51, 53] [12] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h40 h63 h64 h72 h76 h80 h84 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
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
  have u104 := (R u40 Z2030 40)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31738 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3568,Z7516,(R u1 Z3 1)⟩,⟨(R u84 Z1026 84),Z4676,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u80 Z1638 80),Z5645,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2552 113),Z6472,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3847,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1161,(R Z5167 u103 103),Z1161,Z1161⟩,⟨(R u45 Z1873 45),Z5770,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2763,Z6725,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z452 65),Z4231,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1323,Z5303,Z1323,Z1323⟩,⟨(R u108 Z2176 108),Z6006,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2921 113),Z6913,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z755 80),Z4518,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5536,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2338 45),Z6190,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z7209,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,Z7637,(R u65 Z31 65)⟩,⟨Z1042,Z5068,Z1042,Z1042⟩,⟨Z1729,Z5678,Z1729,Z1729⟩,⟨(R u49 Z2591 49),Z6514,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3880,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1196,Z5218,Z1196,Z1196⟩,⟨Z1969,Z5802,Z1969,Z1969⟩,⟨Z2783,Z6769,Z2783,Z2783⟩⟩,⟨⟨(R u12 Z518 12),Z4342,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1354,Z5445,Z1354,Z1354⟩,⟨(R u108 Z2222 108),Z6056,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u124 Z2975 124),Z6976,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4540,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1493 93),(R Z5562 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),Z6248,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3335,Z7255,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,Z7718,(R u65 Z65 65)⟩,⟨Z1111,Z5115,Z1111,Z1111⟩,⟨Z1791,Z5710,Z1791,Z1791⟩,⟨(R (R Z2652 u20 20) u60 60),Z6554,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z303 8),Z4155,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1229,Z5249,Z1229,Z1229⟩,⟨(R u40 Z2032 40),Z5843,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R Z2836 u103 103),Z6833,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z568 12),Z4404,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1381,Z5474,Z1381,Z1381⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6104,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R u124 Z3028 124),Z7059,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u84 Z923 84),Z4576,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1510 29),Z5594,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2500 49),Z6354,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3456,Z7318,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3765,Z7833,(R u1 Z102 1)⟩,⟨Z1140,Z5141,Z1140,Z1140⟩,⟨(R u40 Z1830 40),Z5738,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2713 113),Z6654,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z4184,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R u93 Z1281 93),Z5275,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z5966,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 (R u40 Z2857 40) 64),Z6871,(R u64 (R u40 Z2857 40) 64),(R u64 (R u40 Z2857 40) 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4455,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1412,Z5504,Z1412,Z1412⟩,⟨(R u109 Z2321 109),Z6146,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7125,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z970 84),(R Z4627 u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u29 Z1564 29),Z5619,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),Z6428,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3503,Z7390,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,Z7534,(R u65 Z19 65)⟩,⟨(R u84 Z1030 84),Z4688,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u80 Z1649 80),Z5656,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2556 113),Z6480,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z194,Z3855,Z194,Z194⟩,⟨Z1170,Z5173,Z1170,Z1170⟩,⟨Z1924,Z5777,Z1924,Z1924⟩,⟨Z2770,Z6739,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z473 12),Z4246,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1330,Z5425,Z1330,Z1330⟩,⟨Z2187,Z6014,Z2187,Z2187⟩,⟨(R u113 Z2934 113),Z6922,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4524 u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1474 29),(R Z5543 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2359 109),Z6196,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 (R u63 Z3274 63) 64),Z7227,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,Z7641,(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),Z5091,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1736,(R Z5685 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2605 113),Z6522,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z282,Z3884,Z282,Z282⟩,⟨Z1200,(R Z5227 u103 103),Z1200,Z1200⟩,⟨(R Z1974 u104 104),Z5809,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2787,Z6777,Z2787,Z2787⟩⟩,⟨⟨Z550,Z4352,Z550,Z550⟩,⟨Z1358,Z5452,Z1358,Z1358⟩,⟨Z2235,Z6061,Z2235,Z2235⟩,⟨(R u124 Z2985 124),Z7004,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4556,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1497 93),Z5572,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),Z6258,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3393,Z7262,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,Z7738,(R u65 Z69 65)⟩,⟨Z1117,Z5121,Z1117,Z1117⟩,⟨(R Z1812 u103 103),Z5715,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u84 Z2661 84),Z6564,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u8 Z310 8),Z4162,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1236,Z5256,Z1236,Z1236⟩,⟨(R u40 Z2036 40),Z5855,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2840,Z6842,Z2840,Z2840⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4416,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1385,Z5479,Z1385,Z1385⟩,⟨(R u45 Z2301 45),Z6114,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3035 124),Z7082,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z927,(R Z4592 u103 103),Z927,Z927⟩,⟨(R u93 Z1530 93),Z5601,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),Z6362,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3463,Z7334,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1144,Z5150,Z1144,Z1144⟩,⟨(R u108 Z1846 108),Z5745,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2731,Z6668,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z365 8),Z4206,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u93 Z1293 93),Z5280,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),Z5980,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2867,Z6887,Z2867,Z2867⟩⟩,⟨⟨Z696,Z4472,Z696,Z696⟩,⟨(R u12 Z1419 12),Z5512,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2325 109),Z6156,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3169 64),Z7161,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z980,(R Z4636 u103 103),Z980,Z980⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5626 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2524 49),Z6436,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3528,Z7492,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,Z7555,(R u65 Z23 65)⟩,⟨(R u84 Z1034 84),Z4696,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5664 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),Z6486,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1175,Z5179,Z1175,Z1175⟩,⟨(R u40 Z1940 40),(R Z5790 u103 103),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2774,Z6753,Z2774,Z2774⟩⟩,⟨⟨Z502,Z4316,Z502,Z502⟩,⟨Z1341,Z5433,Z1341,Z1341⟩,⟨(R Z2210 u44 44),Z6022,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2953,Z6948,Z2953,Z2953⟩⟩,⟨⟨(R u80 Z813 80),Z4531,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1485 93),Z5549,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2364 109),Z6216,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3318,Z7235,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,Z7673,(R u1 Z41 1)⟩,⟨Z1091,Z5096,Z1091,Z1091⟩,⟨Z1761,Z5693,Z1761,Z1761⟩,⟨(R u113 Z2615 113),Z6533,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z293,Z4130,Z293,Z293⟩,⟨Z1205,Z5233,Z1205,Z1205⟩,⟨(R u40 Z1980 40),(R Z5821 u103 103),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u63 Z2802 63),Z6809,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z557,Z4382,Z557,Z557⟩,⟨Z1364,Z5458,Z1364,Z1364⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6068,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z2991,Z7039,Z2991,Z2991⟩⟩,⟨⟨Z901,Z4563,Z901,Z901⟩,⟨(R u29 Z1501 29),Z5579,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6274,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3432,Z7285,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z7756,Z88⟩,⟨Z1121,Z5128,Z1121,Z1121⟩,⟨(R Z1817 u103 103),Z5720,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 Z2665 124),Z6581,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z347 u72 72),Z4169,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u84 Z1245 84),Z5264,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u40 (R u8 Z2043 8) 40),Z5886,(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,⟨Z2847,Z6846,Z2847,Z2847⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4435,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1400,Z5488,Z1400,Z1400⟩,⟨(R (R u45 Z2312 45) u61 61),Z6124,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u124 Z3082 124),Z7086,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z953,Z4599,Z953,Z953⟩,⟨(R u93 Z1534 93),Z5608,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),Z6402,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3488,Z7347,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,Z5155,Z1148,Z1148⟩,⟨(R u108 Z1853 108),Z5756,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2748,Z6692,Z2748,Z2748⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4215,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1309,(R Z5287 u103 103),Z1309,Z1309⟩,⟨Z2154,Z5986,Z2154,Z2154⟩,⟨(R (R Z2887 u104 104) u128 128),Z6903,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u80 Z711 80),Z4492,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u84 Z1441 84),Z5521,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2330 45),Z6172,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3206 u128 128),Z7178,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u84 Z1018 84),Z4650,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1582 93),Z5632,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2528 49),Z6450,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3538,Z7503,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,Z7603,(R u65 Z27 65)⟩,⟨(R u84 Z1038 84),Z4714,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5668,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),Z6500,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3876,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1187,Z5213,Z1187,Z1187⟩,⟨Z1957,Z5796,Z1957,Z1957⟩,⟨Z2778,Z6760,Z2778,Z2778⟩⟩,⟨⟨(R Z508 u76 76),Z4335,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1349,Z5438,Z1349,Z1349⟩,⟨(R Z2214 u44 44),Z6046,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2968 u60 60),Z6960,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4535,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1489 93),Z5555,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6238,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3326,Z7243,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,Z7691,(R u1 Z45 1)⟩,⟨Z1101,Z5104,Z1101,Z1101⟩,⟨Z1770,Z5700,Z1770,Z1770⟩,⟨Z2628,Z6548,Z2628,Z2628⟩⟩,⟨⟨(R Z297 u72 72),Z4146,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u8 Z1217 8),Z5242,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u40 Z1987 40),(R Z5828 u103 103),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2817,Z6824,Z2817,Z2817⟩⟩,⟨⟨(R Z562 u76 76),(R Z4390 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1374,Z5466,Z1374,Z1374⟩,⟨(R u108 Z2279 108),Z6088,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u63 Z3016 63),Z7054,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z908,Z4569,Z908,Z908⟩,⟨(R u29 Z1506 29),Z5589,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2495 49),Z6286,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3451,Z7309,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,Z7784,(R u1 Z92 1)⟩,⟨Z1134,Z5133,Z1134,Z1134⟩,⟨Z1822,(R Z5727 u103 103),Z1822,Z1822⟩,⟨(R u84 Z2673 84),Z6588,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4174,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1260 29),Z5270,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u40 (R u8 Z2048 8) 40),Z5958,(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,⟨(R u40 Z2852 40),Z6853,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4449,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1408,Z5495,Z1408,Z1408⟩,⟨(R u109 Z2316 109),Z6130,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3093 124),Z7093,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z960 u20 20),Z4606,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1554 29),Z5612,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z6410,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3495,Z7356,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1154,Z5160,Z1154,Z1154⟩,⟨Z1860,(R Z5763 u103 103),Z1860,Z1860⟩,⟨Z2754,Z6719,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z440 65),(R Z4223 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1316,Z5294,Z1316,Z1316⟩,⟨(R Z2159 u44 44),Z5992,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z2891 u104 104) u128 128),Z6907,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R Z745 u16 16),Z4500,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5528,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2334 45),Z6185,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z7186,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R u84 Z1022 84),Z4659,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1604 u127 127),Z5638,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2532 49),Z6456,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3547,Z7509,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3569,Z7522,(R u1 Z6 1)⟩,⟨(R u84 Z1027 84),Z4679,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u80 Z1640 80),Z5648,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2553 113),Z6474,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3848,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1166,(R Z5168 u103 103),Z1166,Z1166⟩,⟨(R u109 Z1905 109),Z5772,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2764,Z6732,Z2764,Z2764⟩⟩,⟨⟨Z459,Z4235,Z459,Z459⟩,⟨Z1327,Z5305,Z1327,Z1327⟩,⟨(R u108 Z2177 108),Z6008,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u113 Z2927 113),Z6914,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z756 80),Z4519,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1469 29),Z5537,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2339 45),Z6192,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z7218,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z7638,(R u65 Z32 65)⟩,⟨(R u29 Z1044 29),Z5088,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1733,(R Z5681 u103 103),Z1733,Z1733⟩,⟨(R u113 Z2602 113),Z6516,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3881,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1197,Z5220,Z1197,Z1197⟩,⟨(R Z1971 u104 104),Z5803,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2784,Z6770,Z2784,Z2784⟩⟩,⟨⟨(R u12 Z519 12),Z4343,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1355,(R Z5446 u103 103),Z1355,Z1355⟩,⟨(R u108 Z2223 108),Z6057,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z2976 124),Z6982,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4546,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1494 93),(R Z5564 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6250,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3337,Z7259,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,Z7725,(R u65 Z66 65)⟩,⟨Z1112,Z5116,Z1112,Z1112⟩,⟨Z1799,Z5711,Z1799,Z1799⟩,⟨(R (R Z2653 u20 20) u60 60),Z6556,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z306 8),Z4156,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1231,(R Z5250 u103 103),Z1231,Z1231⟩,⟨(R u40 Z2033 40),Z5845,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6834,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z573 12),Z4408,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1382,Z5475,Z1382,Z1382⟩,⟨(R u45 Z2297 45),Z6106,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3029 124),Z7062,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u84 Z924 84),Z4583,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1527 93),Z5598,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2502 49),Z6356,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3458,Z7323,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3767,Z7835,(R u1 Z103 1)⟩,⟨Z1141,Z5143,Z1141,Z1141⟩,⟨(R u40 Z1831 40),Z5739,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2714 113),Z6656,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4194,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u93 Z1286 93),(R Z5277 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2095 45),Z5968,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u64 Z2858 64),Z6872,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4462,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1413,Z5509,Z1413,Z1413⟩,⟨(R u109 Z2322 109),Z6148,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7128,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z971 84),(R Z4628 u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u29 Z1565 29),Z5620,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),Z6430,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3505,Z7489,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,Z7552,(R u65 Z20 65)⟩,⟨(R u84 Z1031 84),Z4693,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1654 u128 128),Z5658,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2557 113),Z6481,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z218,Z3857,Z218,Z218⟩,⟨Z1172,Z5174,Z1172,Z1172⟩,⟨(R u40 Z1925 40),Z5779,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2771,Z6748,Z2771,Z2771⟩⟩,⟨⟨(R u12 Z475 12),Z4247,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1331,Z5426,Z1331,Z1331⟩,⟨Z2189,Z6016,Z2189,Z2189⟩,⟨(R u113 Z2939 113),Z6923,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z776,Z4526,Z776,Z776⟩,⟨(R u29 Z1477 29),Z5545,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2361 109),Z6198,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3279 64),Z7228,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,Z7643,(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),Z5092,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1737,Z5688,Z1737,Z1737⟩,⟨(R u113 Z2612 113),Z6524,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z290,Z3885,Z290,Z290⟩,⟨Z1201,Z5229,Z1201,Z1201⟩,⟨Z1975,Z5812,Z1975,Z1975⟩,⟨(R u63 Z2795 63),Z6794,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z551,Z4362,Z551,Z551⟩,⟨Z1359,Z5454,Z1359,Z1359⟩,⟨Z2241,Z6062,Z2241,Z2241⟩,⟨(R u124 Z2986 124),Z7022,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4558 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1498 93),Z5573,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2412 109),Z6260,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3395,Z7263,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,Z7739,(R u65 Z70 65)⟩,⟨Z1118,Z5122,Z1118,Z1118⟩,⟨(R Z1813 u103 103),(R Z5717 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 Z2662 124),Z6577,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z320,Z4163,Z320,Z320⟩,⟨(R u84 Z1238 84),Z5258,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u40 (R u8 Z2037 8) 40),Z5858,(R u40 (R u8 Z2037 8) 40),(R u40 (R u8 Z2037 8) 40)⟩,⟨Z2841,Z6843,Z2841,Z2841⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4422,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1386,(R Z5482 u103 103),Z1386,Z1386⟩,⟨(R u45 Z2302 45),Z6118,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3051 u127 127),Z7083,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z929,Z4594,Z929,Z929⟩,⟨(R u93 Z1531 93),Z5603,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),Z6368,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3464,Z7337,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1145,Z5151,Z1145,Z1145⟩,⟨Z1847,Z5748,Z1847,Z1847⟩,⟨Z2734,Z6674,Z2734,Z2734⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z4210,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨(R u93 Z1299 93),Z5281,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2133,Z5981,Z2133,Z2133⟩,⟨Z2870,Z6889,Z2870,Z2870⟩⟩,⟨⟨(R u80 Z708 80),Z4474,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u12 Z1425 12),Z5516,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2326 109),Z6162,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3172 64),Z7165,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z988,(R Z4642 u103 103),Z988,Z988⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5627 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2525 49),Z6440,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3531,Z7495,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,Z7559,(R u65 Z24 65)⟩,⟨(R u84 Z1035 84),Z4702,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5665,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),Z6488,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3873,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1180,Z5183,Z1180,Z1180⟩,⟨Z1943,(R Z5791 u103 103),Z1943,Z1943⟩,⟨Z2775,Z6754,Z2775,Z2775⟩⟩,⟨⟨Z504,Z4318,Z504,Z504⟩,⟨Z1343,Z5434,Z1343,Z1343⟩,⟨(R Z2211 u44 44),Z6024,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2965,Z6949,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z819 80),Z4532,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1486 93),Z5552,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2365 109),Z6220,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3319,Z7238,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,Z7676,(R u1 Z42 1)⟩,⟨Z1095,Z5097,Z1095,Z1095⟩,⟨Z1762,Z5694,Z1762,Z1762⟩,⟨(R u113 Z2616 113),Z6534,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4132,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u8 Z1209 8),Z5237,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u40 Z1982 40),(R Z5823 u103 103),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨Z2803,Z6818,Z2803,Z2803⟩⟩,⟨⟨(R Z559 u76 76),Z4384,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1368,Z5459,Z1368,Z1368⟩,⟨(R u108 Z2273 108),Z6078,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2997,Z7044,Z2997,Z2997⟩⟩,⟨⟨(R Z905 u20 20),Z4564,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1502 29),Z5582,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6276,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3433,Z7287,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,Z7757,(R u1 Z89 1)⟩,⟨Z1124,Z5129,Z1124,Z1124⟩,⟨Z1818,Z5721,Z1818,Z1818⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6582,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4170,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1251 u72 72),Z5266,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u40 (R u8 Z2045 8) 40),Z5942,(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,⟨(R u64 (R u40 Z2848 40) 64),Z6850,(R u64 (R u40 Z2848 40) 64),(R u64 (R u40 Z2848 40) 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4442,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1403,Z5489,Z1403,Z1403⟩,⟨(R u109 Z2313 109),Z6126,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7089,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R Z957 u20 20),Z4602,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1535 93),(R Z5609 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),Z6404,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3489,Z7348,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1149,(R Z5157 u103 103),Z1149,Z1149⟩,⟨Z1854,Z5757,Z1854,Z1854⟩,⟨Z2749,Z6704,Z2749,Z2749⟩⟩,⟨⟨Z406,Z4216,Z406,Z406⟩,⟨Z1310,(R Z5288 u103 103),Z1310,Z1310⟩,⟨Z2156,Z5988,Z2156,Z2156⟩,⟨(R Z2888 u128 128),Z6904,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u80 Z712 80),Z4494,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u124 Z1443 124),Z5522,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2331 45),Z6180,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3207 u128 128),Z7179,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u84 Z1019 84),Z4651,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u93 Z1590 93),Z5633,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),Z6452,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3539,Z7506,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,Z7618,(R u65 Z28 65)⟩,⟨(R u84 Z1039 84),Z4715,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5670,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2588 49),Z6509,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z251 8),Z3877,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1192,(R Z5214 u103 103),Z1192,Z1192⟩,⟨Z1960,Z5797,Z1960,Z1960⟩,⟨Z2780,Z6762,Z2780,Z2780⟩⟩,⟨⟨(R Z509 u76 76),Z4336,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1350,Z5439,Z1350,Z1350⟩,⟨(R u108 Z2217 108),Z6050,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2970 u60 60),Z6971,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4536,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1490 93),Z5557,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),Z6242,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3327,Z7248,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,Z7695,(R u65 Z62 65)⟩,⟨Z1102,Z5105,Z1102,Z1102⟩,⟨Z1786,Z5703,Z1786,Z1786⟩,⟨(R Z2649 u60 60),Z6549,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z298,Z4147,Z298,Z298⟩,⟨(R u8 Z1221 8),Z5243,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1989,(R Z5830 u103 103),Z1989,Z1989⟩,⟨Z2820,Z6826,Z2820,Z2820⟩⟩,⟨⟨(R Z563 u76 76),(R Z4392 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1375,Z5468,Z1375,Z1375⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6090,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u63 Z3017 63),Z7055,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R u84 Z920 84),Z4571,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1507 29),(R Z5590 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2496 49),Z6288,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3452,Z7310,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3741,Z7785,(R u1 Z99 1)⟩,⟨Z1135,Z5134,Z1135,Z1135⟩,⟨(R u40 Z1824 40),(R Z5728 u103 103),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6592,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R Z352 u103 103),Z4175,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1261 29),Z5271,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u40 (R u8 Z2049 8) 40),Z5960,(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,⟨Z2853,Z6854,Z2853,Z2853⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4450,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1409,Z5497,Z1409,Z1409⟩,⟨(R u109 Z2317 109),Z6132,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7107,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R u84 Z967 84),Z4607,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1555 29),Z5613,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z6412,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3496,Z7364,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨Z1155,Z5161,Z1155,Z1155⟩,⟨(R u108 Z1864 108),(R Z5764 u103 103),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2755,Z6720,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z441 65),(R Z4224 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1317,Z5298,Z1317,Z1317⟩,⟨(R Z2160 u44 44),Z5993,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z2892 u104 104) u128 128),Z6908,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4506,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u84 Z1450 84),Z5530,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2335 45),Z6186,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 (R u63 Z3218 63) 64),Z7202,(R u64 (R u63 Z3218 63) 64),(R u64 (R u63 Z3218 63) 64)⟩⟩,⟨⟨(R u84 Z1023 84),Z4666,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1606,Z5639,Z1606,Z1606⟩,⟨(R u113 Z2549 113),Z6458,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3563,Z7510,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3572,Z7525,(R u1 Z11 1)⟩,⟨(R u84 Z1028 84),Z4686,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u80 Z1644 80),Z5653,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2554 113),Z6476,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3849,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1167,(R Z5170 u103 103),Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z5774,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,Z6736,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z471 12),Z4236,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1328,Z5308,Z1328,Z1328⟩,⟨(R u108 Z2178 108),Z6010,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u113 Z2928 113),Z6915,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z757 80),Z4520,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1470 29),Z5538,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2357 109),Z6193,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z7221,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7639,(R u65 Z34 65)⟩,⟨(R u29 Z1057 29),Z5089,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1734,(R Z5682 u103 103),Z1734,Z1734⟩,⟨(R u113 Z2603 113),Z6517,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z267,Z3882,Z267,Z267⟩,⟨Z1198,Z5225,Z1198,Z1198⟩,⟨(R Z1972 u104 104),Z5805,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2785,Z6773,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z522 12),Z4350,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1356,Z5449,Z1356,Z1356⟩,⟨(R u108 Z2224 108),Z6058,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z2983 124),Z6987,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4547,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1495 93),Z5567,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2397 45),Z6252,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3361,Z7260,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,Z7735,(R u65 Z67 65)⟩,⟨Z1114,Z5117,Z1114,Z1114⟩,⟨Z1801,Z5712,Z1801,Z1801⟩,⟨(R (R Z2654 u20 20) u60 60),Z6557,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4159 u103 103),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u84 Z1232 84),Z5253,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u40 (R u8 Z2034 8) 40),Z5848,(R u40 (R u8 Z2034 8) 40),(R u40 (R u8 Z2034 8) 40)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6837,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z579 12),Z4414,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1383,Z5476,Z1383,Z1383⟩,⟨(R u45 Z2298 45),Z6108,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3033 124),Z7064,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u84 Z925 84),Z4584,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1528 93),Z5599,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),Z6358,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3460,Z7332,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,Z7844,(R u1 Z104 1)⟩,⟨Z1142,Z5148,Z1142,Z1142⟩,⟨Z1834,Z5741,Z1834,Z1834⟩,⟨(R u113 Z2719 113),Z6660,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z4196,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨(R u93 Z1287 93),Z5278,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),Z5974,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u40 Z2859 40),Z6875,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R Z694 u16 16),Z4463,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1414,Z5510,Z1414,Z1414⟩,⟨(R u109 Z2323 109),Z6150,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7132,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z972 84),(R Z4631 u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5621,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2522,Z6432,Z2522,Z2522⟩,⟨Z3506,Z7490,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,Z7553,(R u65 Z21 65)⟩,⟨(R u84 Z1032 84),Z4694,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5659,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),Z6482,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1173,Z5176,Z1173,Z1173⟩,⟨(R u40 Z1936 40),Z5781,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2772,Z6750,Z2772,Z2772⟩⟩,⟨⟨Z478,Z4248,Z478,Z478⟩,⟨Z1332,Z5427,Z1332,Z1332⟩,⟨Z2203,Z6018,Z2203,Z2203⟩,⟨Z2942,Z6946,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z806 80),Z4527,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5546,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2362 109),Z6200,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 (R Z3290 u60 60) 64),Z7229,(R u64 (R Z3290 u60 60) 64),(R u64 (R Z3290 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,Z7646,(R u1 Z38 1)⟩,⟨(R u93 Z1082 93),Z5093,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1759,Z5689,Z1759,Z1759⟩,⟨(R u113 Z2613 113),Z6526,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z291,Z3889,Z291,Z291⟩,⟨Z1203,Z5230,Z1203,Z1203⟩,⟨(R Z1976 u104 104),(R Z5817 u103 103),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2796 63),Z6797,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z555,Z4363,Z555,Z555⟩,⟨Z1360,Z5455,Z1360,Z1360⟩,⟨(R u108 Z2269 108),Z6065,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z2987 124),Z7029,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z883,(R Z4560 u103 103),Z883,Z883⟩,⟨(R u93 Z1499 93),Z5575,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),Z6270,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3397,Z7278,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,Z7754,(R u65 Z71 65)⟩,⟨Z1119,Z5123,Z1119,Z1119⟩,⟨(R Z1814 u103 103),Z5718,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6578,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z340,Z4166,Z340,Z340⟩,⟨(R u84 Z1240 84),Z5259,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u40 (R u8 Z2039 8) 40),Z5864,(R u40 (R u8 Z2039 8) 40),(R u40 (R u8 Z2039 8) 40)⟩,⟨(R u64 Z2845 64),Z6844,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4426,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1394,(R Z5483 u103 103),Z1394,Z1394⟩,⟨(R u45 Z2306 45),Z6120,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3080 124),Z7084,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z934,Z4595,Z934,Z934⟩,⟨(R u93 Z1532 93),Z5604,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2509 113),Z6382,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3465,Z7343,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3795,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1146,Z5152,Z1146,Z1146⟩,⟨Z1848,(R Z5753 u103 103),Z1848,Z1848⟩,⟨Z2742,Z6680,Z2742,Z2742⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z4211,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1304,Z5283,Z1304,Z1304⟩,⟨Z2136,Z5982,Z2136,Z2136⟩,⟨Z2873,Z6890,Z2873,Z2873⟩⟩,⟨⟨(R u80 Z709 80),Z4476,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5517,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2328 109),Z6164,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3183 u61 61),Z7176,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4643 u103 103),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1580 93),(R Z5628 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),Z6444,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3533,Z7501,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,Z7588,(R u65 Z25 65)⟩,⟨(R u84 Z1036 84),Z4703,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5666,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),Z6493,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z244,Z3874,Z244,Z244⟩,⟨Z1181,Z5185,Z1181,Z1181⟩,⟨Z1949,(R Z5792 u103 103),Z1949,Z1949⟩,⟨Z2776,Z6755,Z2776,Z2776⟩⟩,⟨⟨(R Z506 u76 76),Z4327,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1347,Z5436,Z1347,Z1347⟩,⟨(R Z2212 u44 44),Z6030,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2966,Z6950,Z2966,Z2966⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4533,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1487 93),Z5553,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,Z6224,Z2382,Z2382⟩,⟨Z3320,Z7239,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,Z7680,(R u1 Z43 1)⟩,⟨Z1096,Z5098,Z1096,Z1096⟩,⟨Z1763,Z5696,Z1763,Z1763⟩,⟨(R u113 Z2617 113),Z6536,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4138,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u8 Z1211 8),Z5238,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u40 Z1983 40),(R Z5824 u103 103),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u63 Z2805 63),Z6819,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z560 u76 76),Z4386,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1369,Z5460,Z1369,Z1369⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6080,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z2999,Z7047,Z2999,Z2999⟩⟩,⟨⟨(R Z906 u20 20),Z4566,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1503 29),Z5587,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2490 49),Z6280,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3434,Z7307,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3737,Z7761,(R u1 Z90 1)⟩,⟨Z1131,Z5131,Z1131,Z1131⟩,⟨(R u40 Z1819 40),Z5723,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u124 Z2671 124),Z6584,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4171,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1254,Z5268,Z1254,Z1254⟩,⟨(R u40 (R u8 Z2046 8) 40),Z5954,(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,⟨(R u40 Z2850 40),Z6851,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4443,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1406,Z5490,Z1406,Z1406⟩,⟨(R u109 Z2314 109),Z6128,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7091,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R Z958 u20 20),Z4603,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1536 93),Z5610,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2513 113),Z6406,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3491,Z7351,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1151,Z5158,Z1151,Z1151⟩,⟨(R u108 Z1858 108),Z5759,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2750,Z6713,Z2750,Z2750⟩⟩,⟨⟨Z429,Z4219,Z429,Z429⟩,⟨Z1311,(R Z5290 u103 103),Z1311,Z1311⟩,⟨(R Z2157 u44 44),Z5989,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2889 u104 104),Z6905,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z722,Z4495,Z722,Z722⟩,⟨(R u84 Z1444 84),Z5523,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2332 45),Z6182,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3208 u128 128),Z7182,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u84 Z1020 84),Z4655,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u93 Z1591 93),Z5634,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2530 49),Z6453,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3540,Z7507,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3614,Z7625,(R u65 Z29 65)⟩,⟨(R u84 Z1040 84),Z5058,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1712,Z5673,Z1712,Z1712⟩,⟨(R u49 Z2589 49),Z6512,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z259 8),Z3878,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1193,Z5216,Z1193,Z1193⟩,⟨Z1967,Z5798,Z1967,Z1967⟩,⟨Z2781,Z6766,Z2781,Z2781⟩⟩,⟨⟨(R Z511 u76 76),(R Z4338 u103 103),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1351,Z5441,Z1351,Z1351⟩,⟨(R u108 Z2219 108),Z6052,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z2972 u60 60),Z6972,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4538,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1491 93),(R Z5560 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2393 45),Z6244,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3328,Z7251,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,Z7699,(R u65 Z63 65)⟩,⟨Z1107,Z5110,Z1107,Z1107⟩,⟨Z1788,Z5708,Z1788,Z1788⟩,⟨(R (R Z2650 u20 20) u60 60),Z6550,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R Z299 u72 72),Z4150,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1223 u20 20),Z5247,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1996,(R Z5833 u103 103),Z1996,Z1996⟩,⟨(R (R Z2834 u103 103) u127 127),Z6829,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z564,Z4402,Z564,Z564⟩,⟨Z1376,Z5469,Z1376,Z1376⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6092,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u63 Z3018 63),Z7056,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u84 Z921 84),Z4572,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1508 29),Z5592,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2497 49),Z6350,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3454,Z7311,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,Z7789,(R u1 Z100 1)⟩,⟨Z1137,Z5138,Z1137,Z1137⟩,⟨(R u40 Z1825 40),(R Z5730 u103 103),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2682 49),Z6596,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z354 8),Z4182,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u29 Z1266 29),Z5272,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u40 (R u8 Z2050 8) 40),Z5962,(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,⟨(R u64 (R u40 Z2854 40) 64),Z6869,(R u64 (R u40 Z2854 40) 64),(R u64 (R u40 Z2854 40) 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4451,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1410,Z5499,Z1410,Z1410⟩,⟨(R u109 Z2319 109),Z6134,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7122,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R u84 Z968 84),Z4616,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1556 29),Z5615,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),Z6416,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3498,Z7368,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3837,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1158,Z5163,Z1158,Z1158⟩,⟨(R Z1867 u104 104),(R Z5766 u103 103),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2756,Z6721,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z446 65),Z4226,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,Z5299,Z1321,Z1321⟩,⟨Z2161,Z5994,Z2161,Z2161⟩,⟨(R u49 Z2895 49),Z6911,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z748 u16 16),Z4508,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u124 Z1452 124),Z5532,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2336 45),Z6188,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7203,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u84 Z1024 84),Z4667,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u64 Z1624 64),Z5641,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2550 113),Z6460,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3564,Z7512,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3574,Z7533,(R u1 Z18 1)⟩,⟨(R u84 Z1029 84),Z4687,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u80 Z1646 80),Z5654,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2555 113),Z6478,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3854,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1169,Z5172,Z1169,Z1169⟩,⟨(R Z1920 u103 103),Z5775,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,Z6737,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z472 12),Z4239,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1329,Z5420,Z1329,Z1329⟩,⟨Z2182,Z6012,Z2182,Z2182⟩,⟨(R u113 Z2933 113),Z6921,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4523 u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1473 29),Z5540,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2358 109),Z6194,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z7224,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7640,Z35⟩,⟨(R u93 Z1070 93),Z5090,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1735,(R Z5683 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2604 113),Z6520,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z281,Z3883,Z281,Z281⟩,⟨Z1199,Z5226,Z1199,Z1199⟩,⟨(R Z1973 u104 104),Z5807,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2786,Z6774,Z2786,Z2786⟩⟩,⟨⟨Z531,Z4351,Z531,Z531⟩,⟨Z1357,Z5450,Z1357,Z1357⟩,⟨(R u108 Z2225 108),Z6060,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z2984 124),Z6992,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4548,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1496 93),Z5568,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6256,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3366,Z7261,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,Z7736,(R u65 Z68 65)⟩,⟨Z1116,Z5118,Z1116,Z1116⟩,⟨Z1811,Z5713,Z1811,Z1811⟩,⟨(R u124 Z2659 124),Z6560,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4160 u103 103),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u84 Z1234 84),Z5254,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u40 Z2035 40),Z5853,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6839,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4415,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1384,Z5477,Z1384,Z1384⟩,⟨(R u45 Z2299 45),Z6113,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3034 124),Z7066,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z926,(R Z4590 u103 103),Z926,Z926⟩,⟨(R u93 Z1529 93),(R Z5600 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2506 113),Z6360,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3462,Z7333,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,Z7846,(R u65 Z115 65)⟩,⟨Z1143,(R Z5149 u103 103),Z1143,Z1143⟩,⟨(R u40 Z1837 40),Z5743,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2720 113),Z6664,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z4202,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R u93 Z1292 93),Z5279,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z5978,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 (R u40 Z2860 40) 64),Z6876,(R u64 (R u40 Z2860 40) 64),(R u64 (R u40 Z2860 40) 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4470,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u12 Z1416 12),Z5511,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2324 109),Z6154,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,Z7143,Z3158,Z3158⟩⟩,⟨⟨Z979,(R Z4632 u103 103),Z979,Z979⟩,⟨(R u29 Z1567 29),Z5623,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),Z6434,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3527,Z7491,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,Z7554,(R u65 Z22 65)⟩,⟨(R u84 Z1033 84),Z4695,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5663,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,Z6484,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1174,Z5178,Z1174,Z1174⟩,⟨(R u40 Z1937 40),Z5784,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2773,Z6751,Z2773,Z2773⟩⟩,⟨⟨Z491,Z4314,Z491,Z491⟩,⟨Z1333,Z5431,Z1333,Z1333⟩,⟨Z2209,Z6020,Z2209,Z2209⟩,⟨Z2946,Z6947,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z807 80),Z4530,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1484 93),Z5547,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z6212,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3317,Z7232,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,Z7658,(R u1 Z39 1)⟩,⟨(R u93 Z1083 93),Z5095,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1760,Z5691,Z1760,Z1760⟩,⟨(R u113 Z2614 113),Z6528,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z292,Z4123,Z292,Z292⟩,⟨(R u8 Z1204 8),Z5231,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u40 Z1978 40),(R Z5819 u103 103),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2797,Z6801,Z2797,Z2797⟩⟩,⟨⟨Z556,Z4380,Z556,Z556⟩,⟨Z1362,(R Z5456 u103 103),Z1362,Z1362⟩,⟨(R u108 Z2270 108),Z6066,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 Z2988 124),Z7037,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z900,Z4562,Z900,Z900⟩,⟨Z1500,Z5577,Z1500,Z1500⟩,⟨Z2435,Z6272,Z2435,Z2435⟩,⟨Z3410,Z7280,Z3410,Z3410⟩⟩⟩,⟨⟨⟨Z87,Z3724,Z7755,Z87⟩,⟨Z1120,Z5125,Z1120,Z1120⟩,⟨Z1815,Z5719,Z1815,Z1815⟩,⟨(R u84 Z2664 84),Z6580,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z343,Z4167,Z343,Z343⟩,⟨Z1242,Z5263,Z1242,Z1242⟩,⟨(R u40 (R u8 Z2040 8) 40),Z5874,(R u40 (R u8 Z2040 8) 40),(R u40 (R u8 Z2040 8) 40)⟩,⟨(R u40 Z2846 40),Z6845,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4430,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1395,(R Z5486 u103 103),Z1395,Z1395⟩,⟨(R u45 Z2308 45),Z6122,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7085,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z936,Z4596,Z936,Z936⟩,⟨(R u93 Z1533 93),Z5606,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2510 113),Z6392,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3467,Z7344,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3797,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1147,Z5153,Z1147,Z1147⟩,⟨(R u108 Z1852 108),Z5754,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2743,Z6681,Z2743,Z2743⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z4212,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨Z1307,(R Z5286 u103 103),Z1307,Z1307⟩,⟨Z2145,Z5984,Z2145,Z2145⟩,⟨Z2879,Z6901,Z2879,Z2879⟩⟩,⟨⟨(R u80 Z710 80),Z4490,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1440,Z5519,Z1440,Z1440⟩,⟨Z2329,Z6170,Z2329,Z2329⟩,⟨(R Z3205 u128 128),Z7177,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4644 u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1581 93),(R Z5630 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2527 49),Z6449,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3536,Z7502,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,Z7599,(R u65 Z26 65)⟩,⟨(R u84 Z1037 84),Z4704,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5667,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),Z6496,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1184,Z5212,Z1184,Z1184⟩,⟨Z1956,(R Z5794 u103 103),Z1956,Z1956⟩,⟨Z2777,Z6758,Z2777,Z2777⟩⟩,⟨⟨(R Z507 u76 76),Z4334,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1348,Z5437,Z1348,Z1348⟩,⟨(R Z2213 u44 44),Z6034,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z2967 u60 60),Z6953,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4534,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1488 93),Z5554,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),Z6228,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3325,Z7242,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,Z7688,(R u1 Z44 1)⟩,⟨Z1099,Z5100,Z1099,Z1099⟩,⟨Z1765,Z5698,Z1765,Z1765⟩,⟨Z2626,Z6545,Z2626,Z2626⟩⟩,⟨⟨(R Z296 u72 72),Z4142,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u8 Z1215 8),(R Z5239 u103 103),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u40 Z1984 40),(R Z5826 u103 103),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u63 Z2807 63),Z6820,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z561 u76 76),Z4388,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1370,Z5464,Z1370,Z1370⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6082,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u63 Z3012 63),Z7050,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R Z907 u20 20),Z4568,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1505 29),Z5588,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2493 49),Z6284,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3437,Z7308,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,Z7782,(R u1 Z91 1)⟩,⟨Z1133,Z5132,Z1133,Z1133⟩,⟨Z1821,(R Z5726 u103 103),Z1821,Z1821⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6586,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4172,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1255 29),(R Z5269 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z2047 40),Z5956,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u64 Z2851 64),Z6852,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4446,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1407,Z5494,Z1407,Z1407⟩,⟨(R u109 Z2315 109),Z6129,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7092,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R Z959 u20 20),Z4604,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1553,Z5611,Z1553,Z1553⟩,⟨(R u113 Z2514 113),Z6408,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3493,Z7353,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1152,Z5159,Z1152,Z1152⟩,⟨(R u108 Z1859 108),(R Z5762 u103 103),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2752,Z6714,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z434 65),(R Z4222 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,Z5293,Z1315,Z1315⟩,⟨(R Z2158 u44 44),Z5990,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z2890 u104 104) u128 128),Z6906,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨Z724,Z4496,Z724,Z724⟩,⟨(R u124 Z1446 124),Z5527,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2333 45),Z6184,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3209,Z7185,Z3209,Z3209⟩⟩,⟨⟨(R u84 Z1021 84),Z4656,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u93 Z1593 93),Z5636,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),Z6454,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3542,Z7508,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3615,Z7633,(R u65 Z30 65)⟩,⟨(R u84 Z1041 84),Z5063,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1723,Z5675,Z1723,Z1723⟩,⟨(R u49 Z2590 49),Z6513,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3879,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1195,Z5217,Z1195,Z1195⟩,⟨Z1968,Z5800,Z1968,Z1968⟩,⟨Z2782,Z6767,Z2782,Z2782⟩⟩,⟨⟨Z512,(R Z4340 u103 103),Z512,Z512⟩,⟨Z1353,Z5444,Z1353,Z1353⟩,⟨(R u108 Z2220 108),Z6054,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 Z2973 124),Z6973,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4539,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1492 93),(R Z5561 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6246,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3333,Z7254,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,Z7703,(R u65 Z64 65)⟩,⟨Z1108,Z5111,Z1108,Z1108⟩,⟨Z1789,(R Z5709 u103 103),Z1789,Z1789⟩,⟨(R Z2651 u20 20),Z6552,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z300,Z4151,Z300,Z300⟩,⟨(R u84 Z1228 84),Z5248,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2003,Z5838,Z2003,Z2003⟩,⟨(R Z2835 u127 127),Z6830,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u12 Z567 12),Z4403,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1380,Z5471,Z1380,Z1380⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6102,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R Z3023 u60 60),Z7057,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u84 Z922 84),Z4574,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1509 29),Z5593,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2499 49),Z6353,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3455,Z7314,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,Z7794,(R u1 Z101 1)⟩,⟨Z1138,Z5139,Z1138,Z1138⟩,⟨Z1828,Z5733,Z1828,Z1828⟩,⟨(R u113 Z2708 113),Z6653,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4183,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u29 Z1267 29),Z5273,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u40 Z2051 40),Z5964,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨(R u40 Z2856 40),Z6870,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z671,Z4452,Z671,Z671⟩,⟨Z1411,Z5501,Z1411,Z1411⟩,⟨(R u109 Z2320 109),Z6136,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7123,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u84 Z969 84),(R Z4623 u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5618,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2518 113),Z6426,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3500,Z7383,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3843,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1160,(R Z5166 u103 103),Z1160,Z1160⟩,⟨Z1871,Z5769,Z1871,Z1871⟩,⟨Z2762,Z6722,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z447 65),Z4227,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,Z5301,Z1322,Z1322⟩,⟨(R Z2162 u44 44),Z5996,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2916 u61 61),Z6912,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z750,Z4516,Z750,Z750⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5534 u103 103),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2337 45),Z6189,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z7206,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨(R u84 Z1025 84),Z4675,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1627 u16 16),Z5643,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2551 113),Z6470,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3566,Z7513,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31738 ok31738)
