import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s26719 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195253) (lf 57349) (lf 57349)) (node (lf 3825606693) (lf 9371756723147742019612) (lf 3825606693) (lf 3825606693)) (node (lf 614467) (lf 1130531059885998102) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 8707691955289546227748) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 1008892084880957468) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 8855337962174994251806) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906513037) (lf 1130534360165761072) (lf 15906513037) (lf 15906513037)) (node (lf 16175177961) (lf 7674737355146901635140) (lf 16175177961) (lf 16175177961))) (node (node (lf 84023517438318590189256710) (lf 954868679756505152) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002839869819446395028) (lf 7896071254737473241142) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775720983) (lf 1130533264412213352) (lf 52232775720983) (lf 52232775720983)) (lf 14093884494345342271550)) (node (node (lf 846763051944411276) (lf 9371657641756916432920) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548459) (lf 1130537656016338952) (lf 1548459) (lf 1548459)) (node (lf 1843423) (lf 747674509863337996) (lf 1843423) (lf 1843423)) (lf 3277113))) (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 9371846795140289593372) (lf 15772000427) (lf 15772000427)) (node (lf 12027736542807803314182) (lf 936838887815544859) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1126030764565946538) (lf 9003074047650059616292) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 122889) (lf 963857187447791646) (lf 122889) (lf 122889)) (node (lf 401453) (lf 7822230229749414133804) (lf 401453) (lf 401453)) (node (lf 130856783577286) (lf 1130533261190987832) (lf 130856783577286) (lf 130856783577286)) (lf 9224480056519836713138)) (node (node (lf 118208171532423) (lf 1008916274136809539) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107957927) (lf 8855446067257749012544) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348821) (lf 8707502788712033533960) (lf 53332287348821) (lf 53332287348821)) (lf 3318163)) (node (node (lf 4362330137) (lf 8855256894083166552088) (lf 4362330137) (lf 4362330137)) (node (lf 4362575917) (lf 1044920335097200652) (lf 4362575917) (lf 4362575917)) (node (lf 942181) (lf 6051198666989325418510) (lf 942181) (lf 942181)) (lf 3162439))) (node (node (node (lf 9597689991) (lf 774702703288090648) (lf 9597689991) (lf 9597689991)) (node (lf 97318390292645) (lf 8855211861385427648542) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874311) (lf 1130504672680280102) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507192090799) (lf 8781478932684030279718) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1204243) (lf 963864889196724268) (lf 1204243) (lf 1204243)) (node (lf 131954281685164) (lf 8264961095818015064110) (lf 131954281685164) (lf 131954281685164)) (node (lf 16175079633) (lf 1130534361507938372) (lf 16175079633) (lf 16175079633)) (lf 16577880279)) (node (node (lf 48932092846103) (lf 1080981571400237142) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653868811560468630) (lf 16845045787) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778323) (lf 9002758780282980319240) (lf 778323) (lf 778323)) (lf 3391773)) (node (node (lf 1368227) (lf 9371909843336049639448) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 1130534357884059662) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 9076861011850404134926) (lf 7315726437) (lf 7315726437)) (lf 3539287))) (node (node (node (lf 109961364447366) (lf 1143997876692082712) (lf 109961364447366) (lf 109961364447366)) (node (lf 61026184060967) (lf 9371756724247253647390) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147973) (lf 1130538757541249062) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129856913457) (lf 7305793455477668479024) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516339626131) (lf 900818886352986164) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987297813) (lf 7379562419573154644020) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 1044949473161969744) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2007225)) (node (node (lf 828746454143238280) (lf 7379400274593406222360) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 882790748243132424) (lf 12416639129) (lf 12416639129)) (node (lf 794717) (lf 891787498916200456) (lf 794717) (lf 794717)) (lf 3440941)) (node (node (lf 127005875364007) (lf 6641602571436743295004) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325175) (lf 1130531059751780372) (lf 17114325175) (lf 17114325175)) (node (lf 15369543845) (lf 6789149506826970382372) (lf 15369543845) (lf 15369543845)) (lf 3195235)))) (node (node (node (node (lf 286739) (lf 3211639) (lf 286739) (lf 286739)) (node (lf 7046897701) (lf 8264961085922410414108) (lf 7046897701) (lf 7046897701)) (node (lf 1728707) (lf 1130537656955863062) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 7674737337554715590692) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938911371) (lf 1144003926019784732) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 8855392005370522796062) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120960239304844) (lf 1130538758212337712) (lf 120960239304844) (lf 120960239304844)) (node (lf 132507057660081) (lf 1044942872669519940) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 87421443301523) (lf 1008911880586788928) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424767508519) (lf 8265042165009354391606) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 1130534364192292972) (lf 65426780905495) (lf 65426780905495)) (lf 2089185)) (node (node (lf 8117414155484147122316) (lf 9371720692151699734552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564843) (lf 1130484879725854732) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 7305703363693911605260) (lf 17114587351) (lf 17114587351)) (lf 3506491))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 9371900838335818137628) (lf 1417261) (lf 1417261)) (node (lf 15503794375) (lf 137999715860516) (lf 15503794375) (lf 15503794375)) (node (lf 7584194605) (lf 7305703377987562766374) (lf 7584194605) (lf 7584194605))) (node (node (lf 663567) (lf 1008893184392585246) (lf 663567) (lf 663567)) (node (lf 7583703085) (lf 8855301941074556616748) (lf 7583703085) (lf 7583703085)) (node (lf 130856783495310) (lf 1130538758749208632) (lf 130856783495310) (lf 130856783495310)) (lf 16443662517)) (node (node (lf 7895918115861830975622) (lf 1144024269602144328) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669463) (lf 8855392028460266979400) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348761) (lf 6125057697579801018376) (lf 53332287348761) (lf 53332287348761)) (lf 3449251)) (node (node (lf 6510092319) (lf 8265006119719660945432) (lf 6510092319) (lf 6510092319)) (node (lf 4094074909) (lf 1130485979371716622) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 6493992582353198022670) (lf 1892581) (lf 1892581)) (lf 3293511))) (node (node (node (lf 10134610055) (lf 864780748853870616) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577765) (lf 7379481342685233922078) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259986953) (lf 1130512369261789222) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194287) (lf 891803991590617126) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 1080971124496269356) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 8265042160611307880494) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 108857557303323) (lf 14430150867) (lf 14430150867)) (lf 17114783927)) (node (node (lf 48929945329673) (lf 1080987068958376032) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772813337) (lf 698139315229851656) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827037) (lf 8560081958509419560968) (lf 1827037) (lf 1827037)) (lf 3359007)) (node (node (lf 3557138469) (lf 6346391615862070296604) (lf 3557138469) (lf 3557138469)) (node (lf 4228309039) (lf 747682760227078164) (lf 4228309039) (lf 4228309039)) (node (lf 7315693637) (lf 7674593213570546450452) (lf 7315693637) (lf 7315693637)) (lf 3293529))) (node (node (node (lf 1006739467) (lf 774708756574732316) (lf 1006739467) (lf 1006739467)) (node (lf 91276186993368266130636814) (lf 7896026205547059920926) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595147913) (lf 1130511270421233712) (lf 128106595147913) (lf 128106595147913)) (node (lf 13577312605488510992432) (lf 8560181059691454447664) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 117110136316053) (lf 1008905279020490804) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025196665124454420) (lf 8855301945472603127860) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 117112149942421) (lf 1098992668690514000) (lf 117112149942421) (lf 117112149942421)) (lf 2089211)) (node (node (lf 253979) (lf 8855139800492854706200) (lf 253979) (lf 253979)) (node (lf 12953526425) (lf 936833943771676680) (lf 12953526425) (lf 12953526425)) (node (lf 1843421) (lf 8707908112678497615880) (lf 1843421) (lf 1843421)) (lf 3457327)) (node (node (lf 1035927981061849222) (lf 8264916049926136627228) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1581121) (lf 1130537656821645332) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 6789194542823244169252) (lf 7047274567) (lf 7047274567)) (lf 3228009)))) (node (node (node (node (lf 1335431) (lf 3342711) (lf 1335431) (lf 1335431)) (node (lf 7046832137) (lf 7822284264148849655836) (lf 7046832137) (lf 7046832137)) (node (lf 11953940559313576148996) (lf 792723704772952100) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175145191) (lf 936838888352776228) (lf 16175145191) (lf 16175145191))) (node (node (lf 10671480967) (lf 783715955963707422) (lf 10671480967) (lf 10671480967)) (node (lf 3288719405) (lf 9371909846634584522782) (lf 3288719405) (lf 3288719405)) (node (lf 14966988999) (lf 1130512370469748792) (lf 14966988999) (lf 14966988999)) (node (lf 16174948529) (lf 1044943972181147718) (lf 16174948529) (lf 16174948529))) (node (node (lf 100615985504407) (lf 1080969471201927232) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307581975) (lf 8855446061760190873654) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038389123694614) (lf 1130538762238869612) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1974465)) (node (node (lf 855771350710796430) (lf 6715425574329711493144) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1466523) (lf 792718755963994124) (lf 1466523) (lf 1466523)) (node (lf 17114587295) (lf 9002803818478277361676) (lf 17114587295) (lf 17114587295)) (lf 3408193))) (node (node (node (lf 2617319431) (lf 3506559) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416805) (lf 9371954881531346681884) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503777927) (lf 1130533259848810532) (lf 15503777927) (lf 15503777927)) (node (lf 16175177957) (lf 8707655927592038826022) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435924489) (lf 1144001175226966046) (lf 5435924489) (lf 5435924489)) (node (lf 106114751783085) (lf 8265105209906579554348) (lf 106114751783085) (lf 106114751783085)) (node (lf 7583965257) (lf 1130517868833275972) (lf 7583965257) (lf 7583965257)) (lf 1103514964915290292)) (node (node (lf 7896026205551422750854) (lf 1008922871206674499) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642742935) (lf 8265105231896812109908) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287234073) (lf 8560027915313891016712) (lf 53332287234073) (lf 53332287234073)) (lf 3162383)) (node (node (lf 794653) (lf 7896107267041817853976) (lf 794653) (lf 794653)) (node (lf 499741) (lf 828747553117241358) (lf 499741) (lf 499741)) (node (lf 1925351) (lf 7674584203072756809742) (lf 1925351) (lf 1925351)) (lf 3375445))) (node (node (node (lf 13355901063) (lf 954846689523949592) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 8855220868584682405918) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745221) (lf 137999850078246) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911023) (lf 7231952435987167510576) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004497941) (lf 900827139535339566) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 8265105211006091182126) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1130531063107223622) (lf 14430134419) (lf 14430134419)) (lf 9372058511608756486326)) (node (node (lf 5973155865) (lf 1144046255204073539) (lf 5973155865) (lf 5973155865)) (node (lf 3825639449) (lf 738675560167014408) (lf 3825639449) (lf 3825639449)) (node (lf 1827027) (lf 828737104132898824) (lf 1827027) (lf 1827027)) (lf 3490079)) (node (node (lf 1026919682631049378) (lf 7084261378811794538524) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8523341871) (lf 1130500273425743892) (lf 8523341871) (lf 8523341871)) (node (lf 15906709733) (lf 828743701202665492) (lf 15906709733) (lf 15906709733)) (lf 3490139))) (node (node (node (lf 765696608578928779) (lf 864780749122306076) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 91277957943850287122137102) (lf 7822284265248361283614) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107132035209) (lf 1130517867491098672) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507192107241) (lf 1107982273275953200) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954862087250813074) (lf 864791194952532022) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101716973625493) (lf 7896161325630509187124) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653364932) (lf 138004279394392) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 208914994790460)) (node (node (lf 1269899) (lf 6641539518842936737816) (lf 1269899) (lf 1269899)) (node (lf 516147) (lf 137997836812296) (lf 516147) (lf 516147)) (node (lf 1810589) (lf 8707502790911056789516) (lf 1810589) (lf 1810589)) (lf 3473717)) (node (node (lf 2617548809) (lf 7895990175650529263644) (lf 2617548809) (lf 2617548809)) (node (lf 12953575609) (lf 1130494776001740822) (lf 12953575609) (lf 12953575609)) (node (lf 7986798663) (lf 792723700276658212) (lf 7986798663) (lf 7986798663)) (lf 3260781)))) (node (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 9371810766343270563868) (lf 1400875) (lf 1400875)) (node (lf 15369674949) (lf 882795697320525860) (lf 15369674949) (lf 15369674949)) (node (lf 16175145161) (lf 9002947946860493013028) (lf 16175145161) (lf 16175145161))) (node (node (lf 1006739465) (lf 878307491057238046) (lf 1006739465) (lf 1006739465)) (node (lf 7583703087) (lf 7084333445201925619756) (lf 7583703087) (lf 7583703087)) (node (lf 14966988943) (lf 138001058037816) (lf 14966988943) (lf 14966988943)) (node (lf 16577896691) (lf 9076861061328427384936) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782161559) (lf 954873077803057219) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855638) (lf 7896161332227578953792) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 6493884492663606050824) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3187075)) (node (node (lf 8191210140077751713934) (lf 7084369463003828371480) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056347) (lf 1130512367516958732) (lf 2056347) (lf 2056347)) (node (lf 12986944728738600517712) (lf 8707800028486463782924) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178821))) (node (node (node (lf 4764852231) (lf 878287699444989976) (lf 4764852231) (lf 4764852231)) (node (lf 90673421238059478307651620) (lf 7379472335485979164702) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166964805) (lf 1130538757407031332) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 7674674288259443916838) (lf 1957999) (lf 1957999))) (node (node (lf 401417) (lf 819749701120606252) (lf 401417) (lf 401417)) (node (lf 105564995961004) (lf 7084360467899201519662) (lf 105564995961004) (lf 105564995961004)) (node (lf 1843409) (lf 1044942876092203076) (lf 1843409) (lf 1843409)) (lf 69826975162423)) (node (node (lf 48929945346069) (lf 1008923975214694486) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651925158) (lf 9371954912317672259668) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438467608) (lf 7674593206973476683784) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3277077)) (node (node (lf 794689) (lf 8855392002071987912728) (lf 794689) (lf 794689)) (node (lf 12685058221) (lf 1044920335231418382) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 6789149494732342476814) (lf 1925283) (lf 1925283)) (lf 3359063))) (node (node (node (lf 598025) (lf 1008889885857701912) (lf 598025) (lf 598025)) (node (lf 8707709976289488486540) (lf 7822230222052832739358) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933703852041) (lf 1130533259983028262) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856946281) (lf 8560118009296671146032) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 83418980840614172431630340) (lf 1080959579020197934) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987412517) (lf 7379517383576880857140) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972254741) (lf 1130537660177088582) (lf 48933972254741) (lf 48933972254741)) (lf 2023657)) (node (node (lf 101715094462601) (lf 6420169582758764707864) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974297) (lf 792718755695558664) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728667) (lf 7674728314962298044424) (lf 1728667) (lf 1728667)) (lf 3424553)) (node (node (lf 1368103) (lf 8264852999531353325596) (lf 1368103) (lf 1368103)) (node (lf 12953575583) (lf 936833944576983060) (lf 12953575583) (lf 12953575583)) (node (lf 15906676933) (lf 9076536757075279380502) (lf 15906676933) (lf 15906676933)) (lf 3440993))) (node (node (node (lf 10537246859) (lf 954870333855924252) (lf 10537246859) (lf 10537246859)) (node (lf 97318524477583) (lf 9371810767442782191646) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044949476249731208) (lf 1130531061630828592) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507192074417) (lf 9003074054247129382960) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 47830836387863) (lf 1008913531129298998) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322458773) (lf 8265105214304626065460) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 138005084799064) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2089087)) (node (node (lf 6241361941) (lf 7822131139562495524888) (lf 6241361941) (lf 6241361941)) (node (lf 417819) (lf 1130533257969762312) (lf 417819) (lf 417819)) (node (lf 6510338079) (lf 7674584201973245181964) (lf 6510338079) (lf 6510338079)) (lf 3424567)) (node (node (lf 7046832167) (lf 7084360458003596869660) (lf 7046832167) (lf 7046832167)) (node (lf 12953526449) (lf 1130511268676403222) (lf 12953526449) (lf 12953526449)) (node (lf 15638257863) (lf 9002803831672416895012) (lf 15638257863) (lf 15638257863)) (lf 3375473))))) (node (node (node (node (node (lf 155655) (lf 3277173) (lf 155655) (lf 155655)) (node (lf 3288637449) (lf 7084369465202851627036) (lf 3288637449) (lf 3288637449)) (node (lf 680003) (lf 1062934734277804054) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 7305793448880598712356) (lf 16577781959) (lf 16577781959))) (node (node (lf 3154239495) (lf 1008913529384468508) (lf 3154239495) (lf 3154239495)) (node (lf 7010555477762724118670) (lf 9371846796239801221150) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15906414733) (lf 1098975076504469552) (lf 15906414733) (lf 15906414733)) (node (lf 132507057856721) (lf 891820484265033796) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84023517546408279848181778) (lf 954870336271843392) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 9002857885867424645268) (lf 8265006136212335362102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254343) (lf 1130534363923857512) (lf 65426915254343) (lf 65426915254343)) (lf 17114718399)) (node (node (lf 990878240020267148) (lf 7084324427007554584600) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548443) (lf 1107970729612066824) (lf 1548443) (lf 1548443)) (node (lf 17114603743) (lf 8707610877302113878028) (lf 17114603743) (lf 17114603743)) (lf 3359035))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 11745452171) (lf 7896161312436369653788) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821732469624815622) (lf 936838892849070116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 9076861023945032040484) (lf 1941613) (lf 1941613))) (node (node (lf 3288457225) (lf 963877533244899358) (lf 3288457225) (lf 3288457225)) (node (lf 7583703085) (lf 8264952087519248678956) (lf 7583703085) (lf 7583703085)) (node (lf 122059750949006) (lf 1071957876786708536) (lf 122059750949006) (lf 122059750949006)) (lf 2007157)) (node (node (lf 118209782210711) (lf 1008916280780783688) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091751) (lf 9371954901322555981888) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106603593) (lf 6124985639985762959368) (lf 48934106603593) (lf 48934106603593)) (lf 3326211)) (node (node (lf 6509813785) (lf 7379562404179991855128) (lf 6509813785) (lf 6509813785)) (node (lf 4362575901) (lf 1130531059214909452) (lf 4362575901) (lf 4362575901)) (node (lf 942183) (lf 6789068429939049660430) (lf 942183) (lf 942183)) (lf 3211591))) (node (node (node (lf 10134560903) (lf 810731500307120152) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125925) (lf 9371720695450234617886) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453641) (lf 882796796832153638) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194343) (lf 9076626837863919976486) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 1008900885470511148) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 8265006131814288850990) (lf 1466419) (lf 1466419)) (node (lf 16174948553) (lf 1130537660042870852) (lf 16174948553) (lf 16174948553)) (lf 16577880247)) (node (node (lf 1677893641) (lf 1144031961552699459) (lf 1677893641) (lf 1677893641)) (node (lf 1515577) (lf 698134917183275016) (lf 1515577) (lf 1515577)) (node (lf 778267) (lf 6789194527430081380360) (lf 778267) (lf 778267)) (lf 3440925)) (node (node (lf 1400995) (lf 8855446045267516456984) (lf 1400995) (lf 1400995)) (node (lf 4362592303) (lf 1130485979774369812) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 6493992585651732906004) (lf 7852597349) (lf 7852597349)) (lf 3178841))) (node (node (node (lf 109961364447366) (lf 734173611149213724) (lf 109961364447366) (lf 109961364447366)) (node (lf 61026184060943) (lf 7084369466302363254814) (lf 61026184060943) (lf 61026184060943)) (node (lf 110514274869385) (lf 828759098861748272) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856716849) (lf 882802289893998640) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108525670547) (lf 954862087988478004) (lf 117108525670547) (lf 117108525670547)) (node (lf 93089501971846011145191444) (lf 7822284277342989189172) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632852) (lf 1130531063778312272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443580601)) (node (node (lf 101165338640520) (lf 7822122132363240767512) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115288703129) (lf 1130511267736879112) (lf 106115288703129) (lf 106115288703129)) (node (lf 761941) (lf 8560181037701221892104) (lf 761941) (lf 761941)) (lf 3457325)) (node (node (lf 819750800901554310) (lf 6715389547731715719196) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12819226783) (lf 1062934734143586324) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 7674593222366639472676) (lf 1892455) (lf 1892455)) (lf 3228003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046733833) (lf 8855256896282189807644) (lf 7046733833) (lf 7046733833)) (node (lf 1613893) (lf 1130538756467507222) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 891802892078989348) (lf 1908841) (lf 1908841))) (node (node (lf 10671480971) (lf 1144000075715338268) (lf 10671480971) (lf 10671480971)) (node (lf 1450033) (lf 9371900839435329765406) (lf 1450033) (lf 1450033)) (node (lf 129756332327052) (lf 882806692436803640) (lf 129756332327052) (lf 129756332327052)) (node (lf 16175145169) (lf 9076861041537218084932) (lf 16175145169) (lf 16175145169))) (node (node (lf 100615582834835) (lf 1008911876090257472) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508503) (lf 7896161326730020814902) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151174) (lf 1099008061853302892) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2089153)) (node (node (lf 1302559) (lf 7084333434206809341976) (lf 1302559) (lf 1302559)) (node (lf 1564827) (lf 738675560435449868) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 7674638245168773726220) (lf 14967038111) (lf 14967038111)) (lf 3522875))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 8265105201110486532124) (lf 24741897609229) (lf 24741897609229)) (node (lf 118210990497927) (lf 1044925283906158628) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429734148749317144620) (lf 7674638259462424887334) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5436219407) (lf 1008913529518686238) (lf 5436219407) (lf 5436219407)) (node (lf 532529) (lf 7822320301741961707564) (lf 532529) (lf 532529)) (node (lf 1712209) (lf 891820488761327684) (lf 1712209) (lf 1712209)) (lf 16443547861)) (node (node (lf 7896026205551489900690) (lf 963886874261880867) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 100617327796375) (lf 8265105225299742343240) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332425) (lf 6493992579054663139336) (lf 53332287332425) (lf 53332287332425)) (lf 3482023)) (node (node (lf 237593) (lf 8855301930079440338968) (lf 237593) (lf 237593)) (node (lf 499765) (lf 738675560569667598) (lf 499765) (lf 499765)) (node (lf 1925349) (lf 6789140487533087719438) (lf 1925349) (lf 1925349)) (lf 3342663))) (node (node (node (lf 11208351879) (lf 864774695835664408) (lf 11208351879) (lf 11208351879)) (node (lf 130304812916909) (lf 7822203200455068467230) (lf 130304812916909) (lf 130304812916909)) (node (lf 48933703852101) (lf 936839992360697894) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203773485231) (lf 9002947947960004640806) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161436819) (lf 1144008874291871788) (lf 14161436819) (lf 14161436819)) (node (lf 16308936883) (lf 8855337970971087274030) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 108862053744710) (lf 16309199059) (lf 16309199059)) (lf 16577781975)) (node (node (lf 48932092846101) (lf 1144037461594194016) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362543159) (lf 1130484879457419272) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 8707655911099364409352) (lf 1810643) (lf 1810643)) (lf 3408159)) (node (node (lf 88255274414894044026257412) (lf 6420178592157042720796) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309023) (lf 1130494775867523092) (lf 4228309023) (lf 4228309023)) (node (lf 7852564549) (lf 8560036929110215540756) (lf 7852564549) (lf 7852564549)) (lf 3359067))) (node (node (node (lf 2885804043) (lf 783715955829489692) (lf 2885804043) (lf 2885804043)) (node (lf 91277957943850287122169894) (lf 8264961087021922041886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107132035269) (lf 891809493645049904) (lf 128107132035269) (lf 128107132035269)) (node (lf 13577312605488510795824) (lf 8560226095687728234544) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117110136348821) (lf 1008913530995081268) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973740197) (lf 7822320306140008218676) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206597) (lf 1130537660848177232) (lf 134705007206597) (lf 134705007206597)) (lf 2056435)) (node (node (lf 1286299) (lf 9371648634557661675544) (lf 1286299) (lf 1286299)) (node (lf 499763) (lf 1130517864806744072) (lf 499763) (lf 499763)) (node (lf 15101304989) (lf 9076861008551869251592) (lf 15101304989) (lf 15101304989)) (lf 3375413)) (node (node (lf 8486322024707295297670) (lf 6715398554930970476572) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362543153) (lf 738675561106538518) (lf 4362543153) (lf 4362543153)) (node (lf 7047274535) (lf 7231916400593078714404) (lf 7047274535) (lf 7047274535)) (lf 3309929)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 7046897673) (lf 7896071240443822080028) (lf 7046897673) (lf 7046897673)) (node (lf 97926681115941660810297348) (lf 1130500274499485732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404873) (lf 8560226089090658467876) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11745222791) (lf 810734798842003486) (lf 11745222791) (lf 11745222791)) (node (lf 62125695688749) (lf 8855446048566051340318) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040730823) (lf 936849887965347896) (lf 16040730823) (lf 16040730823)) (node (lf 8892402629997261095088) (lf 9076861042636729712710) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 118208171548823) (lf 1144019866924638272) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424633159703) (lf 9371954895824997842998) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 1130537662861443182) (lf 135804116066455) (lf 135804116066455)) (lf 1843393)) (node (node (lf 999886538786652302) (lf 7084360455804573614104) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2056371) (lf 1130500272888872972) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 9076590794773249785868) (lf 1843297) (lf 1843297)) (lf 3473729))) (node (node (node (lf 4764803079) (lf 3539327) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416781) (lf 9372026939125384740892) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466154191170060422) (lf 1071946881670430756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057823917) (lf 9002803832771928522790) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 401421) (lf 783720904101576748) (lf 401421) (lf 401421)) (node (lf 132503030849709) (lf 8855401020266358947884) (lf 132503030849709) (lf 132503030849709)) (node (lf 7584096337) (lf 107758045659163) (lf 7584096337) (lf 7584096337)) (lf 2023543)) (node (node (lf 1253401) (lf 1008922877850550356) (lf 1253401) (lf 1253401)) (node (lf 135802505322663) (lf 8855401042256591503444) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691792317210438565960) (lf 9002749773083725561864) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3244303)) (node (node (lf 532505) (lf 8265042148516679974936) (lf 532505) (lf 532505)) (node (lf 12953559221) (lf 1130512367651176462) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 738668410120208398) (lf 1892547) (lf 1892547)) (lf 3391829))) (node (node (node (lf 13356032135) (lf 954870333587488792) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884109) (lf 9371729702649489375262) (lf 130304812884109) (lf 130304812884109)) (node (lf 48933166948361) (lf 1044926383417786406) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114718383) (lf 7305739412282139934768) (lf 17114718383) (lf 17114718383))) (node (node (lf 46732801155093) (lf 1008901984982138926) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579237) (lf 8855446057362144362542) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929188018558074372242) (lf 1062958374113345606) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2023669)) (node (node (lf 48932092846089) (lf 1144046259834699888) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543129) (lf 1130493675550572552) (lf 4362543129) (lf 4362543129)) (node (lf 2056415) (lf 8560117987306438590472) (lf 2056415) (lf 2056415)) (lf 3326245)) (node (node (lf 125355869642914) (lf 7379409283991684235292) (lf 125355869642914) (lf 125355869642914)) (node (lf 8523341855) (lf 1130504671472320532) (lf 8523341855) (lf 8523341855)) (node (lf 15638241477) (lf 9076861015148939018260) (lf 15638241477) (lf 15638241477)) (lf 3318163))) (node (node (node (lf 1155085) (lf 864776894858919964) (lf 1155085) (lf 1155085)) (node (lf 97318524510375) (lf 7896071241543333707806) (lf 97318524510375) (lf 97318524510375)) (node (lf 1044949476249747652) (lf 96767425839152) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507192107217) (lf 8707908134668730171440) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 954862087519248530) (lf 878307492667850806) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 134702591025317) (lf 8265096207105371308084) (lf 134702591025317) (lf 134702591025317)) (node (lf 990909030104334484) (lf 129752774836312) (lf 990909030104334484) (lf 990909030104334484)) (lf 208914994659388)) (node (node (lf 1286173) (lf 6715326495137909162008) (lf 1286173) (lf 1286173)) (node (lf 516139) (lf 1044920334828765192) (lf 516139) (lf 516139)) (node (lf 1826911) (lf 6493920523659648335884) (lf 1826911) (lf 1826911)) (lf 3506485)) (node (node (lf 7046750245) (lf 8264925057125391384604) (lf 7046750245) (lf 7046750245)) (node (lf 12953575601) (lf 792718756635082774) (lf 12953575601) (lf 12953575601)) (node (lf 6912794663) (lf 8560081973902582349860) (lf 6912794663) (lf 6912794663)) (lf 3162479)))) (node (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 7822320292945868685340) (lf 3154485291) (lf 3154485291)) (node (lf 1026937276696404162) (lf 1130511269615927332) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1080992019110461640) (lf 9076734923155465437220) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 122893) (lf 900806791725080606) (lf 122893) (lf 122893)) (node (lf 4362477615) (lf 8264925065921484406828) (lf 4362477615) (lf 4362477615)) (node (lf 16040730767) (lf 1044936279022436408) (lf 16040730767) (lf 16040730767)) (node (lf 16443662547) (lf 9076870070726705397868) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488019) (lf 954873085252239432) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104703966975552176150) (lf 8265096213702441074752) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108003719927611542) (lf 6789032397843495747592) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195139)) (node (node (lf 253981) (lf 7379517368183718068248) (lf 253981) (lf 253981)) (node (lf 9224227824150015983770) (lf 936833944040112140) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709958095056) (lf 8781587004781436207116) (lf 123709958095056) (lf 123709958095056)) (lf 3195205))) (node (node (node (lf 2617434119) (lf 734173610880778264) (lf 2617434119) (lf 2617434119)) (node (lf 90673421184014633310388236) (lf 7822194193255813709854) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259987013) (lf 792724804284579878) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826572574767) (lf 828753596807315494) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 663561) (lf 864785697394393132) (lf 663561) (lf 663561)) (node (lf 131953275027628) (lf 7822230230848925761582) (lf 131953275027628) (lf 131953275027628)) (node (lf 1974481) (lf 1130531062973005892) (lf 1974481) (lf 1974481)) (lf 69826975031351)) (node (node (lf 1677910025) (lf 1008923970718318659) (lf 1677910025) (lf 1677910025)) (node (lf 9076653869361651925142) (lf 8855446079352376918102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691792317210304249880) (lf 747672310840082440) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3162391)) (node (node (lf 303139) (lf 9371900836136794882072) (lf 303139) (lf 303139)) (node (lf 12685058205) (lf 1130531059349127182) (lf 12685058205) (lf 12685058205)) (node (lf 1990851) (lf 7674638246268285353998) (lf 1990851) (lf 1990851)) (lf 3408215))) (node (node (node (lf 110511187370119) (lf 1008913529116033048) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707709974640019669132) (lf 7896017198347805163550) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874249) (lf 1071947981182058534) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856946257) (lf 8707691961886615994416) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 86321931657363) (lf 819754099167117364) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638464533) (lf 7822239241346715402292) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610133) (lf 1130538759688732742) (lf 64327403610133) (lf 64327403610133)) (lf 2023609)) (node (node (lf 101715094446217) (lf 6641530511643681980440) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639157) (lf 1130500272620437512) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967398977690) (lf 882780299661443080) (lf 1126021967398977690) (lf 1126021967398977690)) (lf 3457321)) (node (node (lf 3691372583) (lf 8855148809891132719132) (lf 3691372583) (lf 3691372583)) (node (lf 17114341567) (lf 1130517865612050452) (lf 17114341567) (lf 17114341567)) (node (lf 15906676901) (lf 792716003695263766) (lf 15906676901) (lf 15906676901)) (lf 3490145))) (node (node (node (lf 11610988683) (lf 963856087936163868) (lf 11610988683) (lf 11610988683)) (node (lf 131403519221927) (lf 7822320294045380313118) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906513093) (lf 1062946279485440048) (lf 15906513093) (lf 15906513093)) (node (lf 16175194321) (lf 9076861030542101807152) (lf 16175194321) (lf 16175194321))) (node (node (lf 47832447000599) (lf 1080963977066709046) (lf 47832447000599) (lf 47832447000599)) (node (lf 6936804533563976614036) (lf 8855446060660679245876) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653250196) (lf 135247849783323) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1720444884563640382)) (node (node (lf 85837127663780156267462668) (lf 7895918115857467949080) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11584834534455200006170) (lf 1071941932593037320) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8523604055) (lf 6494001588452941152268) (lf 8523604055) (lf 8523604055)) (lf 3473719)) (node (node (lf 3825524745) (lf 7822230220953321111580) (lf 3825524745) (lf 3825524745)) (node (lf 869299194305118384) (lf 1130512368188047382) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638257831) (lf 9076590807967389319204) (lf 15638257831) (lf 15638257831)) (lf 3408241))))) (node (node (node (node (node (lf 548871) (lf 3309941) (lf 548871) (lf 548871)) (node (lf 7046832165) (lf 7379517370382741323804) (lf 7046832165) (lf 7046832165)) (node (lf 1614019) (lf 1130533258909286422) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 7674728330355460833316) (lf 16577781927) (lf 16577781927))) (node (node (lf 3154370575) (lf 1080953531236483100) (lf 3154370575) (lf 3154370575)) (node (lf 8781505959783715651750) (lf 7896161313535881281566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15906611341) (lf 1130537658700693552) (lf 15906611341) (lf 15906611341)) (node (lf 132507057856689) (lf 8560181070686570725444) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 84023517546404981246148614) (lf 963875879145463872) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 8855301946572114755638) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 1130537662458789992) (lf 48934106488855) (lf 48934106488855)) (lf 9408965512754617893054)) (node (node (lf 990895282651873428) (lf 7895981166252251250712) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056381) (lf 1130538755527983112) (lf 2056381) (lf 2056381)) (node (lf 15101321375) (lf 6789194529629104635916) (lf 15101321375) (lf 15101321375)) (lf 3391803))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 15772016811) (lf 8265096193911231774748) (lf 15772016811) (lf 15772016811)) (node (lf 12027736550504384708614) (lf 1130517866685792292) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584194667) (lf 6789194543922755797030) (lf 7584194667) (lf 7584194667))) (node (node (lf 5435940873) (lf 1008893184392323102) (lf 5435940873) (lf 5435940873)) (node (lf 4362477613) (lf 8264961094718503436332) (lf 4362477613) (lf 4362477613)) (node (lf 130855843971214) (lf 1130534360702631992) (lf 130855843971214) (lf 130855843971214)) (lf 7852433461)) (node (node (lf 118209782145159) (lf 1080973874818842696) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107859607) (lf 7896161336625625464904) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603545) (lf 6789068426640514777096) (lf 48934106603545) (lf 48934106603545)) (lf 3350935)) (node (node (lf 532511) (lf 7822284261949826400280) (lf 532511) (lf 532511)) (node (lf 532541) (lf 1062934733606715404) (lf 532541) (lf 532541)) (node (lf 942147) (lf 6051207674188580175886) (lf 942147) (lf 942147)) (lf 3227975))) (node (node (node (lf 11208302727) (lf 819744752580083736) (lf 11208302727) (lf 11208302727)) (node (lf 103915728511141) (lf 6641611579735509680158) (lf 103915728511141) (lf 103915728511141)) (node (lf 57730333745223) (lf 1130511269750145062) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507192058031) (lf 7305793449980110340134) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10134659219) (lf 1008913530458210348) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 8855301942174068244526) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1130538759554515012) (lf 1728595) (lf 1728595)) (lf 17114783975)) (node (node (lf 3825410069) (lf 1144031966183538774) (lf 3825410069) (lf 3825410069)) (node (lf 35737953558581) (lf 1130480481410842632) (lf 35737953558581) (lf 35737953558581)) (node (lf 679963) (lf 7674638242969750470664) (lf 679963) (lf 679963)) (lf 3473693)) (node (node (lf 1466531) (lf 9371954879332323426328) (lf 1466531) (lf 1466531)) (node (lf 4362592287) (lf 738675560972320788) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 7674584206371291693076) (lf 7047258181) (lf 7047258181)) (lf 3211609))) (node (node (node (lf 13423018121) (lf 711654507528044572) (lf 13423018121) (lf 13423018121)) (node (lf 61026049810471) (lf 7379517371482252951582) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035271) (lf 1130504673351368752) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129722695729) (lf 8560172052492199690288) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 99516339658901) (lf 963869282075697204) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593337380) (lf 7896071253637961613364) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726246480931749908) (lf 1062963871671484496) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1908921)) (node (node (lf 101165338624136) (lf 7895909108658213191704) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953526453) (lf 891797947497889800) (lf 12953526453) (lf 12953526453)) (node (lf 6241820701) (lf 936823495189987336) (lf 6241820701) (lf 6241820701)) (lf 3359023)) (node (node (lf 1035927981531652258) (lf 7084324429206577840156) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 17114325167) (lf 1130533258775068692) (lf 17114325167) (lf 17114325167)) (node (lf 7449944167) (lf 8560036937906308562980) (lf 7449944167) (lf 7449944167)) (lf 3178857)))) (node (node (node (node (lf 1138823) (lf 3277175) (lf 1138823) (lf 1138823)) (node (lf 3825606665) (lf 9371765730346996776988) (lf 3825606665) (lf 3825606665)) (node (lf 11953940565910847266882) (lf 747687708499165220) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7584161865) (lf 8560181053094384680996) (lf 7584161865) (lf 7584161865))) (node (node (lf 11745222795) (lf 1144021518205829148) (lf 11745222795) (lf 11745222795)) (node (lf 3288719405) (lf 8265105202209998159902) (lf 3288719405) (lf 3288719405)) (node (lf 129757137731724) (lf 1130511270958104632) (lf 129757137731724) (lf 129757137731724)) (node (lf 16175145137) (lf 9076897070334237114436) (lf 16175145137) (lf 16175145137))) (node (node (lf 118207768879251) (lf 1008913531800387648) (lf 118207768879251) (lf 118207768879251)) (node (lf 30239992635415) (lf 8265096208204882935862) (lf 30239992635415) (lf 30239992635415)) (node (lf 103366625961301253300994070) (lf 1130537662727225452) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 17114603713)) (node (node (lf 2080563215) (lf 7895990173451506008088) (lf 2080563215) (lf 2080563215)) (node (lf 2056383) (lf 747682759690207244) (lf 2056383) (lf 2056383)) (node (lf 2089183) (lf 8560081960708442816524) (lf 2089183) (lf 2089183)) (lf 3350935))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 59926403964965) (lf 8855401011470265925660) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503909063) (lf 1130531060825522212) (lf 15503909063) (lf 15503909063)) (node (lf 16175177963) (lf 792724799788285990) (lf 16175177963) (lf 16175177963))) (node (node (lf 106505) (lf 1080953531370700830) (lf 106505) (lf 106505)) (node (lf 925745) (lf 8265042159511796252716) (lf 925745) (lf 925745)) (node (lf 62128917192777) (lf 1130512371275055172) (lf 62128917192777) (lf 62128917192777)) (lf 16443547829)) (node (node (lf 7896026202252887867526) (lf 963886874261880899) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968418983) (lf 8855446071655795523656) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287332377) (lf 6789140484234552836104) (lf 53332287332377) (lf 53332287332377)) (lf 3514795)) (node (node (lf 6509797401) (lf 9371810764144247308312) (lf 6509797401) (lf 6509797401)) (node (lf 4094009373) (lf 747682759824424974) (lf 4094009373) (lf 4094009373)) (node (lf 1876163) (lf 7231862345302922264590) (lf 1876163) (lf 1876163)) (lf 3178833))) (node (node (node (lf 13355835527) (lf 878307490654584856) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577741) (lf 7895990176750040891422) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874309) (lf 1130517866820010022) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943791) (lf 8707908129171172032550) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 1144008871808360492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 8265096203806836424750) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 138001997561926) (lf 14295916691) (lf 14295916691)) (lf 16577781943)) (node (node (lf 3825410057) (lf 1144037459110920259) (lf 3825410057) (lf 3825410057)) (node (lf 3825655833) (lf 698140414741495816) (lf 3825655833) (lf 3825655833)) (node (lf 2056413) (lf 9002803816279254106120) (lf 2056413) (lf 2056413)) (lf 3440927)) (node (node (lf 125906229502117) (lf 6641539521041959993372) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341879) (lf 792714901499109396) (lf 8523341879) (lf 8523341879)) (node (lf 7852564517) (lf 8560081965106489327636) (lf 7852564517) (lf 7852564517)) (lf 3391835))) (node (node (node (lf 5033287691) (lf 878297595318222876) (lf 5033287691) (lf 5033287691)) (node (lf 91277957880799342247591950) (lf 8855256897381701435422) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912455598217) (lf 1130512369932877872) (lf 114912455598217) (lf 114912455598217)) (node (lf 13577312605488242360368) (lf 8707800048277673082928) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 810733705035423890) (lf 1080962877555081268) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 99517816152213) (lf 8265042163909842763828) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330671253) (lf 1130538760359821392) (lf 121510330671253) (lf 121510330671253)) (lf 2056427)) (node (node (lf 1302683) (lf 6346391613663047041048) (lf 1302683) (lf 1302683)) (node (lf 499755) (lf 74772696489992) (lf 499755) (lf 499755)) (node (lf 1810645) (lf 6493893502061884063756) (lf 1810645) (lf 1810645)) (lf 3391797)) (node (node (lf 3288653861) (lf 7084333436405832597532) (lf 3288653861) (lf 3288653861)) (node (lf 11806208975238779568176) (lf 1130493676490096662) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986864231) (lf 7305703376888051138596) (lf 7986864231) (lf 7986864231)) (lf 3195245)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 10920940896786848202760) (lf 8265006121918684200988) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 14295834821) (lf 828752501791981604) (lf 14295834821) (lf 14295834821)) (node (lf 15638257865) (lf 8707800041680603316260) (lf 15638257865) (lf 15638257865))) (node (node (lf 11745353871) (lf 864780749256523806) (lf 11745353871) (lf 11745353871)) (node (lf 4362477615) (lf 9371954882630858309662) (lf 4362477615) (lf 4362477615)) (node (lf 14027382927) (lf 1130517868027969592) (lf 14027382927) (lf 14027382927)) (node (lf 1990771) (lf 9076861048134287851600) (lf 1990771) (lf 1990771))) (node (node (lf 100615582834823) (lf 1144021520621748288) (lf 100615582834823) (lf 100615582834823)) (node (lf 93694038668630720082395158) (lf 7822320312737077985344) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951430) (lf 1130538762373087342) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 139654084690112)) (node (node (lf 999903581552459926) (lf 8264952076524132401176) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1400987) (lf 828747552983023628) (lf 1400987) (lf 1400987)) (node (lf 6510338137) (lf 7674674273965792755724) (lf 6510338137) (lf 6510338137)) (lf 3522881))) (node (node (node (lf 1543626759) (lf 131954482479139) (lf 1543626759) (lf 1543626759)) (node (lf 59926403915789) (lf 6641602572536254922782) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 1130534359360454692) (lf 1646665) (lf 1646665)) (node (lf 16175177901) (lf 7231952430489609371686) (lf 16175177901) (lf 16175177901))) (node (node (lf 663565) (lf 878297596391964716) (lf 663565) (lf 663565)) (node (lf 132504104607919) (lf 8855446056262632734764) (lf 132504104607919) (lf 132504104607919)) (node (lf 1513271053890756680) (lf 107762542116932) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 69826975260759)) (node (node (lf 1677910037) (lf 1080980469741125716) (lf 1677910037) (lf 1677910037)) (node (lf 135801968320663) (lf 9371909876321398472788) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210438565912) (lf 6494001586253917896712) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3260687)) (node (node (lf 794649) (lf 7896161310237346398232) (lf 794649) (lf 794649)) (node (lf 12953559213) (lf 936833944174329870) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 8560027918612425900046) (lf 1892515) (lf 1892515)) (lf 3424597))) (node (node (node (lf 1122313) (lf 963853888912908312) (lf 1122313) (lf 1122313)) (node (lf 6936768500368374268044) (lf 7084360459103108497438) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259970569) (lf 1130531060959739942) (lf 57729259970569) (lf 57729259970569)) (node (lf 9372026984762366017710) (lf 7674674293757002055728) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 46732801187861) (lf 1008901980485607470) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864371) (lf 9371954891426951331886) (lf 64325255864371) (lf 64325255864371)) (node (lf 1744981) (lf 1130533262130511942) (lf 1744981) (lf 1744981)) (lf 16577896681)) (node (node (lf 84122774184073) (lf 5829873772398985314328) (lf 84122774184073) (lf 84122774184073)) (node (lf 11511056563710617616408) (lf 747682759421771784) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1826971) (lf 8707691939896383438856) (lf 1826971) (lf 1826971)) (lf 3260711)) (node (node (lf 125356406513826) (lf 7822131141761518780444) (lf 125356406513826) (lf 125356406513826)) (node (lf 12953575607) (lf 1130511268542185492) (lf 12953575607) (lf 12953575607)) (node (lf 15638241445) (lf 6493992586751244533782) (lf 15638241445) (lf 15638241445)) (lf 3375457))) (node (node (node (lf 3020136461) (lf 878307490923020316) (lf 3020136461) (lf 3020136461)) (node (lf 97318524510351) (lf 8265006123018195828766) (lf 97318524510351) (lf 97318524510351)) (node (lf 1044945627757707400) (lf 138000521166896) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194345) (lf 9003056039848619868208) (lf 16175194345) (lf 16175194345))) (node (node (lf 1237015) (lf 1008906383028650038) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 8855392017465150701620) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269653364884) (lf 138004547862616) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 208914457788476)) (node (node (lf 1946329101) (lf 7084261376612771282968) (lf 1946329101) (lf 1946329101)) (node (lf 516123) (lf 1130531058946473992) (lf 516123) (lf 516123)) (node (lf 6510338135) (lf 6493929530858903093260) (lf 6510338135) (lf 6510338135)) (lf 3522869)) (node (node (lf 3825606695) (lf 8855220867485170778140) (lf 3825606695) (lf 3825606695)) (node (lf 12953559225) (lf 1130500273559961622) (lf 12953559225) (lf 12953559225)) (node (lf 16040927463) (lf 8707655926492527198244) (lf 16040927463) (lf 16040927463)) (lf 3211631)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 7896107269240841109532) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 891802896575283236) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 1044925280483475492) (lf 7449976939) (lf 7449976939))) (node (node (lf 3288457229) (lf 954849988058832926) (lf 3288457229) (lf 3288457229)) (node (lf 7583703087) (lf 8855220876281263800364) (lf 7583703087) (lf 7583703087)) (node (lf 14966907023) (lf 1130531062167699512) (lf 14966907023) (lf 14966907023)) (node (lf 16577880275) (lf 9076897092324469669996) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532435) (lf 963880282359513160) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407757334) (lf 8265105220901695832128) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553853078) (lf 7674476113383164837896) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3219847)) (node (node (lf 6509813789) (lf 7896026202248525037592) (lf 6509813789) (lf 6509813789)) (node (lf 1548349) (lf 85221547114508) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 8781713105571002810380) (lf 843877) (lf 843877)) (lf 3260741))) (node (node (node (lf 4764917767) (lf 711652308504789016) (lf 4764917767) (lf 4764917767)) (node (lf 90673421238059478307651596) (lf 7895981169550786134046) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 40136939708425) (lf 1130500274633703462) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503521126143666995246) (lf 8560118003799113007142) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5436219401) (lf 864785690951942188) (lf 5436219401) (lf 5436219401)) (node (lf 1080969475564880044) (lf 8264952088618760306734) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15101206729) (lf 1062957274601717828) (lf 15101206729) (lf 15101206729)) (lf 13798700558169410289718)) (node (node (lf 5972893719) (lf 1008923977362178134) (lf 5972893719) (lf 5972893719)) (node (lf 9076626847213796245654) (lf 9371954913417183887446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778333) (lf 8560036922513145774088) (lf 778333) (lf 778333)) (lf 3277079)) (node (node (lf 319523) (lf 8265105198911463276568) (lf 319523) (lf 319523)) (node (lf 12684992669) (lf 1062934733740933134) (lf 12684992669) (lf 12684992669)) (node (lf 1990819) (lf 8707655914397899292686) (lf 1990819) (lf 1990819)) (lf 3424599))) (node (node (node (lf 10201669766) (lf 1080953530968047640) (lf 10201669766) (lf 10201669766)) (node (lf 1433647) (lf 8264952079822667284510) (lf 1433647) (lf 1433647)) (node (lf 57730333745161) (lf 1130534359494672422) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856946225) (lf 9002839867066505691184) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 99516071190675) (lf 864790095440904244) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864357) (lf 7896026217641687826484) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 114359611883600) (lf 64327135043605) (lf 64327135043605)) (lf 16577798329)) (node (node (lf 84122707067016) (lf 6715317487938654404632) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115288719513) (lf 828747552714588168) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810525) (lf 8560172030501967134728) (lf 1810525) (lf 1810525)) (lf 3375405)) (node (node (lf 88859811120685952352403462) (lf 9371657643955939688476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 137998642118676) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 9076861016248450646038) (lf 16443547845) (lf 16443547845)) (lf 3514795))) (node (node (node (lf 11611119757) (lf 963877533110681628) (lf 11611119757) (lf 11611119757)) (node (lf 105015240155279) (lf 7896107270340352737310) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027366541) (lf 1130533260654116912) (lf 14027366541) (lf 14027366541)) (node (lf 16175194289) (lf 8707908139066776682552) (lf 16175194289) (lf 16175194289))) (node (node (lf 47832447049751) (lf 900825483422752832) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759972) (lf 9371954894725486215220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 138005219033176) (lf 1761367) (lf 1761367)) (lf 1720444884563509310)) (node (node (lf 103914386137229) (lf 8264852997332330070040) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564861) (lf 1130534357481406472) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 6789149493632830849036) (lf 6376054815) (lf 6376054815)) (lf 3506487)) (node (node (lf 7046897703) (lf 8264952078723155656732) (lf 7046897703) (lf 7046897703)) (node (lf 565315) (lf 137998776336406) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 7674674287159932289060) (lf 16577847527) (lf 16577847527)) (lf 3457393))))) (node (node (node (node (node (lf 155659) (lf 3342709) (lf 155659) (lf 155659)) (node (lf 3825508361) (lf 7822239228152575868956) (lf 3825508361) (lf 3825508361)) (node (lf 1630403) (lf 1130534358420930582) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 882795692824231972) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961448981879698046982) (lf 1080971123422527516) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8781505959783715651726) (lf 8265096195010743402526) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 129757137731780) (lf 1107982275759226928) (lf 129757137731780) (lf 129757137731780)) (node (lf 16175177905) (lf 936856480538820676) (lf 16175177905) (lf 16175177905))) (node (node (lf 84023517546408279848181766) (lf 963877535526600768) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 31339772698647) (lf 7896107283534492270646) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 1130538761970434152) (lf 65426915254295) (lf 65426915254295)) (lf 2089201)) (node (node (lf 990895282651873420) (lf 8264916047727113371672) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564851) (lf 698136016963354636) (lf 1564851) (lf 1564851)) (node (lf 1827031) (lf 7231916387398939181068) (lf 1827031) (lf 1827031)) (lf 3440955))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 8855392004271011168284) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430052551) (lf 90170356072484) (lf 14430052551) (lf 14430052551)) (node (lf 7584194661) (lf 7231916401692590342182) (lf 7584194661) (lf 7584194661))) (node (node (lf 401423) (lf 1008895937332641822) (lf 401423) (lf 401423)) (node (lf 62126769446957) (lf 8265006130714777223212) (lf 62126769446957) (lf 62126769446957)) (node (lf 130856783577230) (lf 1130537659237564472) (lf 130856783577230) (lf 130856783577230)) (lf 13724904574675183108148)) (node (node (lf 6715326495144419672198) (lf 1144024264971190339) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669479) (lf 8265096218100487585864) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348809) (lf 666607517547266056) (lf 53332287348809) (lf 53332287348809)) (lf 3416479)) (node (node (lf 794655) (lf 7896071238244798824472) (lf 794655) (lf 794655)) (node (lf 4094074925) (lf 1071941932861472780) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 6125057700878335901710) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260743))) (node (node (node (lf 13355786375) (lf 819738699561877528) (lf 13355786375) (lf 13355786375)) (node (lf 97318390243469) (lf 7084333437505344225310) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166964745) (lf 891803996086911014) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114734831) (lf 882796792335859750) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161191059) (lf 1080958479508570156) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 7822320302841473335342) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 1130517868967493702) (lf 5839167571) (lf 5839167571)) (lf 17114783959)) (node (node (lf 5972893717) (lf 1080987066810892384) (lf 5972893717) (lf 5972893717)) (node (lf 3825655861) (lf 698136016694919176) (lf 3825655861) (lf 3825655861)) (node (lf 12765570287955020955674) (lf 792708307113869320) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3490077)) (node (node (lf 1351717) (lf 9372026936926361485336) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 1130493676355878932) (lf 8523358271) (lf 8523358271)) (node (lf 7852630117) (lf 6494001592850987663380) (lf 7852630117) (lf 7852630117)) (lf 3277145))) (node (node (node (lf 1138699) (lf 878288799225069596) (lf 1138699) (lf 1138699)) (node (lf 61026049777679) (lf 7822239229252087496734) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614601) (lf 882802294390292528) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129454063665) (lf 891809489148756016) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117108525703317) (lf 1008905283517022260) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025198314593337364) (lf 8265006135112823734324) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319301) (lf 1130534362313244752) (lf 134704470319301) (lf 134704470319301)) (lf 135256306679992)) (node (node (lf 237595) (lf 8264843990133075312664) (lf 237595) (lf 237595)) (node (lf 12416622745) (lf 1130512367248523272) (lf 12416622745) (lf 12416622745)) (node (lf 761885) (lf 1044909887320686600) (lf 761885) (lf 761885)) (lf 3408175)) (node (node (lf 1035923583015338118) (lf 7822194192156302082076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 17114325151) (lf 1130534358286712852) (lf 17114325151) (lf 17114325151)) (node (lf 7986815079) (lf 9002758795676143108132) (lf 7986815079) (lf 7986815079)) (lf 3211625)))) (node (node (node (node (lf 1204359) (lf 3309943) (lf 1204359) (lf 1204359)) (node (lf 7046897713) (lf 7379562406379015110684) (lf 7046897713) (lf 7046897713)) (node (lf 11953868501719538221060) (lf 1130494776941264932) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13282160193960349040712) (lf 9076689887159191650340) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96217938911367) (lf 774708756708950046) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622125) (lf 8855401012569777553438) (lf 35737416622125) (lf 35737416622125)) (node (lf 129757137633420) (lf 891813891691561016) (lf 129757137633420) (lf 129757137633420)) (node (lf 132506789224625) (lf 936857580050448454) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 87421443301511) (lf 1080969474624847936) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424633258023) (lf 8855401025763917086774) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151126) (lf 1108015261108060268) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1974497)) (node (node (lf 86441664369572064459407374) (lf 8264925054926368129048) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1466539) (lf 1130494775330652172) (lf 1466539) (lf 1466539)) (node (lf 1826975) (lf 8707655913298387664908) (lf 1826975) (lf 1826975)) (lf 3375425))) (node (node (node (lf 1543577607) (lf 3473791) (lf 1543577607) (lf 1543577607)) (node (lf 26941055082509) (lf 8855446047466539712540) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430036103) (lf 1062939682415673380) (lf 14430036103) (lf 14430036103)) (node (lf 132507057873069) (lf 8560081975002093977638) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3288440841) (lf 1144003926154002462) (lf 3288440841) (lf 3288440841)) (node (lf 7583834161) (lf 8265096202707324796972) (lf 7583834161) (lf 7583834161)) (node (lf 6510223433) (lf 936856485035114564) (lf 6510223433) (lf 6510223433)) (lf 16443416757)) (node (node (lf 7896026205551489900678) (lf 963886881576763476) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968418967) (lf 9371954905720602493000) (lf 135801968418967) (lf 135801968418967)) (node (lf 48933972287513) (lf 7674584199774221926408) (lf 48933972287513) (lf 48933972287513)) (lf 3547567)) (node (node (lf 532509) (lf 7822320290746845429784) (lf 532509) (lf 532509)) (node (lf 499757) (lf 792718756098211854) (lf 499757) (lf 499757)) (node (lf 1876131) (lf 7305649321597894688782) (lf 1876131) (lf 1876131)) (lf 3244369))) (node (node (node (lf 11208417415) (lf 954852741401444376) (lf 11208417415) (lf 11208417415)) (node (lf 103915460010125) (lf 8264925058224903012382) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535120437257) (lf 91269867700262) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773452463) (lf 9076861025044543668262) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1220629) (lf 864786796906020910) (lf 1220629) (lf 1220629)) (node (lf 8929043885775664726162) (lf 8855392014166615818286) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 1044943975603830854) (lf 16309215443) (lf 16309215443)) (lf 16577650871)) (node (node (lf 5972893705) (lf 1144037463741677664) (lf 5972893705) (lf 5972893705)) (node (lf 4362543157) (lf 1130485978969063432) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 7674674271766769500168) (lf 1810587) (lf 1810587)) (lf 3473695)) (node (node (lf 98967590576290) (lf 6715326497336932417564) (lf 98967590576290) (lf 98967590576290)) (node (lf 4228243487) (lf 792718756500865044) (lf 4228243487) (lf 4228243487)) (node (lf 6778560549) (lf 7674674278363839266836) (lf 6778560549) (lf 6778560549)) (lf 3440987))) (node (node (node (lf 9597722763) (lf 819740898585133084) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 7379562407478526738462) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595131529) (lf 936845489918836784) (lf 128106595131529) (lf 128106595131529)) (node (lf 13577312604388730732592) (lf 1044931877553242160) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 954848893111279762) (lf 1144013269854871604) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 103916265447589) (lf 8855337974269622157364) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470204565) (lf 127553751547992) (lf 134704470204565) (lf 134704470204565)) (lf 7852630109)) (node (node (lf 1269907) (lf 6420178589958019465240) (lf 1269907) (lf 1269907)) (node (lf 499739) (lf 85221278679048) (lf 499739) (lf 499739)) (node (lf 14832803997) (lf 7674485122781442850828) (lf 14832803997) (lf 14832803997)) (lf 3424565)) (node (node (lf 3825524773) (lf 7822203199355556839452) (lf 3825524773) (lf 3825524773)) (node (lf 106115691389105) (lf 747682760361295894) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449927751) (lf 7674638258362913259556) (lf 7449927751) (lf 7449927751)) (lf 3244397)))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 10920940896786848186376) (lf 8855301932278463594524) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 15369576645) (lf 1130504672546062372) (lf 15369576645) (lf 15369576645)) (node (lf 16175145189) (lf 8781587017975575740452) (lf 16175145189) (lf 16175145189))) (node (node (lf 783713206178758790) (lf 864777994370547742) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 401455) (lf 9372026940224896368670) (lf 401455) (lf 401455)) (node (lf 16040845521) (lf 101165472350264) (lf 16040845521) (lf 16040845521)) (node (lf 7986913395) (lf 1108015258624950360) (lf 7986913395) (lf 7986913395))) (node (node (lf 118207768879239) (lf 954873077803057187) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730989123407855654) (lf 8265042170506912530496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999917328870719638) (lf 1130538762775740532) (lf 999917328870719638) (lf 999917328870719638)) (lf 3162371)) (node (node (lf 999903581552459918) (lf 8855247886883911794712) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 2056363) (lf 882790748511567884) (lf 2056363) (lf 2056363)) (node (lf 6510288977) (lf 8560226075896518934540) (lf 6510288977) (lf 6510288977)) (lf 3547567))) (node (node (node (lf 2617368583) (lf 702645109250031640) (lf 2617368583) (lf 2617368583)) (node (lf 90671650296583557193433100) (lf 7084324430306089467934) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535120453701) (lf 1130537657895387172) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080994218402152620) (lf 7305739406784581795878) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5436219405) (lf 810742501865848876) (lf 5436219405) (lf 5436219405)) (node (lf 132504104607917) (lf 9371954890327439704108) (lf 132504104607917) (lf 132504104607917)) (node (lf 1712329) (lf 138001863344196) (lf 1712329) (lf 1712329)) (lf 69826975260727)) (node (node (lf 13745439023113) (lf 1144030862041055299) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 8855446078252865290324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691760790363645214744) (lf 6789149491433807593480) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3195157)) (node (node (lf 6510092313) (lf 8265096191712208519192) (lf 6510092313) (lf 6510092313)) (node (lf 12953559197) (lf 137998239465486) (lf 12953559197) (lf 12953559197)) (node (lf 1925315) (lf 8781388847497343172622) (lf 1925315) (lf 1925315)) (lf 3539285))) (node (node (node (lf 204809) (lf 1008895936929988632) (lf 204809) (lf 204809)) (node (lf 8707709976289488486564) (lf 7379508364282998194206) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333810761) (lf 1062940781927301158) (lf 57730333810761) (lf 57730333810761)) (node (lf 1974385) (lf 828759094365454384) (lf 1974385) (lf 1974385))) (node (node (lf 83418980732527781374738436) (lf 1008913530592428078) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 29140480991253) (lf 7084369478396991160372) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610181) (lf 1130534361642156102) (lf 64327403610181) (lf 64327403610181)) (lf 16577896633)) (node (node (lf 101715094462613) (lf 6346382606463792283672) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719541) (lf 1130494775062216712) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056403) (lf 7305793433487435923464) (lf 2056403) (lf 2056403)) (lf 3309863)) (node (node (lf 1026919682631049378) (lf 7895918118056491204636) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575599) (lf 1130512368053829652) (lf 12953575599) (lf 12953575599)) (node (lf 16443613413) (lf 7674584207470803320854) (lf 16443613413) (lf 16443613413)) (lf 3408225))) (node (node (node (lf 95118293049483) (lf 900827138327379996) (lf 95118293049483) (lf 95118293049483)) (node (lf 105015240155303) (lf 8855301933377975222302) (lf 105015240155303) (lf 105015240155303)) (node (lf 1044949476249747592) (lf 1044931880975925296) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132507192074449) (lf 8781713125362212110384) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 30238650343447) (lf 1008906378532118582) (lf 30238650343447) (lf 30238650343447)) (node (lf 103915996881045) (lf 9371900851529957670964) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098995421161226388) (lf 138004682096728) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1711431637323710524)) (node (node (lf 4093878293) (lf 7379409281792660979736) (lf 4093878293) (lf 4093878293)) (node (lf 417835) (lf 1062934733338279944) (lf 417835) (lf 417835)) (node (lf 8523620447) (lf 6493992581253686394892) (lf 8523620447) (lf 8523620447)) (lf 3359031)) (node (node (lf 3288653833) (lf 9371729701549977747484) (lf 3288653833) (lf 3288653833)) (node (lf 12953559217) (lf 1130504671606538262) (lf 12953559217) (lf 12953559217)) (node (lf 16577798375) (lf 8781442902787499622436) (lf 16577798375) (lf 16577798375)) (lf 3285391)))) (node (node (node (node (lf 873787397950750854) (lf 3441021) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 11611234443) (lf 8265042150715703230492) (lf 11611234443) (lf 11611234443)) (node (lf 12027736550504451858498) (lf 1130512369127571492) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040960235) (lf 8781695104366632828964) (lf 16040960235) (lf 16040960235))) (node (node (lf 5435940877) (lf 963859941058854942) (lf 5435940877) (lf 5435940877)) (node (lf 4362477613) (lf 7379508371979579588652) (lf 4362477613) (lf 4362477613)) (node (lf 16040648847) (lf 1062950677531951160) (lf 16040648847) (lf 16040648847)) (lf 16309182643)) (node (node (lf 100615985488007) (lf 963880284506996808) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730988573316399126) (lf 8855401031261475225664) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 8707493781512778776584) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3285391)) (node (node (lf 253977) (lf 8264961083723387158552) (lf 253977) (lf 253977)) (node (lf 4362575925) (lf 137998105247756) (lf 4362575925) (lf 4362575925)) (node (lf 876645) (lf 9076861010750892507148) (lf 876645) (lf 876645)) (lf 3293509))) (node (node (node (lf 4765048839) (lf 774708756306296856) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238059478307602444) (lf 8264916051025648255006) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933703852103) (lf 828753601303609382) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175194347) (lf 8707691956389057855526) (lf 16175194347) (lf 16175194347))) (node (node (lf 663601) (lf 900827139401121836) (lf 663601) (lf 663601)) (node (lf 131954281685166) (lf 7896026214343152943150) (lf 131954281685166) (lf 131954281685166)) (node (lf 16174948553) (lf 1130533261996294212) (lf 16174948553) (lf 16174948553)) (lf 17114783987)) (node (node (lf 48929945346057) (lf 1080981569252753494) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651826838) (lf 9372026976508780085344) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761883) (lf 8707610875103090622472) (lf 761883) (lf 761883)) (lf 3326231)) (node (node (lf 1351843) (lf 8855401009271242670104) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 1071941932995690510) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 8560117990604973473806) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490135))) (node (node (node (lf 13422895238) (lf 1080947480969371672) (lf 13422895238) (lf 13422895238)) (node (lf 26941189316623) (lf 8855247890182446678046) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614661) (lf 1130537658029604902) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856913489) (lf 9076626843361478115376) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108257235091) (lf 864790088998453300) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864341) (lf 8264961099116549947444) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632900) (lf 138002668650576) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2007273)) (node (node (lf 101165338640532) (lf 7084252369413516525592) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953526455) (lf 1130504670667014152) (lf 12953526455) (lf 12953526455)) (node (lf 6510321749) (lf 7674737322161552801800) (lf 6510321749) (lf 6510321749)) (lf 3391789)) (node (node (lf 100617059360903) (lf 6420241642551826022428) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292319) (lf 1044920335634071572) (lf 12819292319) (lf 12819292319)) (node (lf 16443547813) (lf 6494001601647080685604) (lf 16443547813) (lf 16443547813)) (lf 3162467))) (node (node (node (lf 94568470126730) (lf 1008895937198424092) (lf 94568470126730) (lf 94568470126730)) (node (lf 131403519221903) (lf 8265042151815214858270) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906611409) (lf 1071953478740197424) (lf 15906611409) (lf 15906611409)) (node (lf 132507191877809) (lf 9076861034940148318264) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84022336846697872777953286) (lf 900827140743299136) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424759956) (lf 7379562420672666271798) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587159) (lf 1062977065811017832) (lf 48934106587159) (lf 48934106587159)) (lf 1720444884026638398)) (node (node (lf 121506572181645) (lf 8855148807692109463576) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548467) (lf 1098963530357309448) (lf 1548467) (lf 1548467)) (node (lf 8523603999) (lf 7674593209172499939340) (lf 8523603999) (lf 8523603999)) (lf 3522871)) (node (node (lf 7046750217) (lf 8855247889082935050268) (lf 7046750217) (lf 7046750217)) (node (lf 581699) (lf 1044920335768289302) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 8560118002699601379364) (lf 16040911047) (lf 16040911047)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p26719 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x308c6d88191031a29f27f3c6cf0a353f9601380c309b205d406b441b880a106a7f1c56f03053f8601484d90186104c08287991fbf205439d4fd19fa2384a7eec1fb1bc53f6e12e863c9fa31b946fe81fb041a378c7e88dee9fb31e6c26c88170f8a14ea7ebc61d0c5506560ca8f869fab030c0824f2784f23c9a7e9c5b30b6a007a7e8cf271f9f09e47d64fcd8bde10827e5c11902c51afe35f85be9f930c140f4433380663ee2196c32d06660e6a7e3c4610c353f1640b87e10b4d3f0e0e081e8900b20143cf4f21864e07a20abc1571e413f06112839a9f7f00847d44fbd831a36c27ddc5fb09d53ee61ff85f10a06108a7dbc27b1e4d3ec630783f91f613ed60508db1009607fc6f14fb387ce164479d4fb1837a195c15f825d03ba0c4c36d8e1a9f5f3bdc3d147198e321e627d6c0a11b613eae7a487e49f530ff42e584d708253e9e26b8e188a3b101c231841a8a37146c2a8851c9f4b118c02f4fa3899214627d0c4d908253e7e19f8f9f02093ae62028eb882030ffc21181011f3f0c0c3d349b1827e14144d8433f8be21424211433d867a0e1c19f4f9d806a0634080473390161cca181c7f70e790c06181837f06013e6e2c384270a293bd60298ef49f33044c2c58518825f039c2b784f4825704bc007812a839f06fc0e7499986a20d1c1a789989d83005403c8ec09f2f20843b1c7ff0ec53e5610d826e83af17840eb44e989d2156a7c9c06f00fd3e46045801e83d70f7c1f181ea9f1b3e344d581a512fd3e3e3148eaa9f1b067c0d98a769f170f7419b4f89818a04a27c1c5a90b56195275bceb7033e06d45274eb7931e36ee0d3896e9b173adc137475f9f061d7a6b7c0c501e135b66b68d8b1ade02cc6dd4f8780de025a7c2c5870ab53d361bd8f4d10313e0e40e882a819305b4064855a9f03038c7b74f7f9efe270c0d3897e9eff067c0da8a929efb07047bdc60503d53de60da8848832b163c0ca4f739e6e3dca419c8330f170dec3cb878a9eef0c647bac82d0ef3204c3bc4f739ee2259c0cd897c9ee3067c0d589d89edf15bc74f49759ede3dc40dc81a712e93dc67b7897d034a26a27b7c19f036a06cc53a4ef987c63be20c3c16b030d1c0e38183d70ca93cd679a8f6d837206d40d8895e9ed716142cd49559ed606cc0d281af12a93dae7b5895f033625d27b5c19f035627426c5c0a70136362a7b4c7a31003205c4004d6d815202d405f8d6c9ecf070c10f801e9ecb0f5c1fd47198e321e842104f63802216fa7b0c5f308430ffc21048038fee200a7afc2c707353d760e086010b7d1c863ab87210f5210927adc601008a079a7accca705b62fa27abc04109453d5626f8f53903e1ed640987b49ea316fc375869d0ab53d3e517819b15253d3641487829e970f0c1f6441187fa104220fc3ff083d3d2640a87a09e8f06bc0d589aa9e8b02b405d80b91b153d0e020804709453d061d586f08d371bac34d444d87fa171422684109e7f16042cd469b8d36156a75dc3df1d753cf62b6841509113cee0b681949e73157c29585989e6f06d40d881a712a93cd679a8967035e26a279ac1ab0366285238ec1bf0bbe0bcc0ea40638086018a38dc00b0e3a1c6a799cea50fa93b861588ee09e1700140008f0a9e630f943824f2f8baa186a796c1c103cd13ae0e084ea9e57070430381e689d70c940f444e789ce13ac2ad4f298bf607a2793c1c10bf6079a792c6af0dcd3c8e20384650bf210ca3e3c2c706711c7e38f87c70a6d3c86062812c8e0b1ba438247818fee1e0278fc2791e3b07040f14f15880a3c5278dc4051e3306fc00f4f178992156a78ac4b708353c4e2b6855a8e6f000c00087368fe720543f948058e422012788cbc1177e156a4d7c68f057d1cde06c87370a6d1d4e26c89ae8e4b1c943a94f0f82e201c2786c27704e60e6a785c5371dda104a784c7f70f8d3c1e24a8493050d3c1637481eb0c0218143824f038c0a07a2780c3bd03093bfe071801e9dfb037c00f41858ade061277dc56d09e53be62c7816d012a065a779c16b1de53bc60e0860703d53bae0b58ef08fdf1fdc39c477590161fba39bceeb0e6d1cbe39787749def205c3cd4ef58c0e07a23dcc8290f711efe40e875e8f7b1f743df47298e521ef23bec7bf0fba1df2779c5711de30edc0c34eef8a6e3bb63cd8eeb902e1f123a3c5710e8d3ba63b788130e853b9e3cd88170fcd3b9630f86368ffb1ff43354ed18ede204c40f481b843a0a12393c81b0c521c9c3fd866e904f19b43fec82710521fe2395c72b0ff90eb61d68ed09dc73a9440c4ee1876a0fea76fc3631d453b760e181c507353b6e10e82588e8320743a04ed99d920fb2064c0c903291db640e876c9daf10242ad4ed5898e143a769c62904793b462b38ecf8c521bd2766c2c71d9708741dc839a9d933aa43c84ec793a625dc52b8ec58776039474f4ec3836606bc4b04ec1830e060c1dd80f09d7f159c3794ebd81d2059275dc16d0222065275cc5dd08351e5641983ed0e5e1e523efc7190fbe169a75bceb30dfd3ad608a81629d6720bc3b4c7ff0ed11d9641487649d63031400f4eaf82da065a756c4c909e93aae33586f50ff63aa640e881a8e9320a43a44ea790621d463ee87509d4b20a44134ea387660fea750c82710521e3a3a3c16b00fa0ef40c3472d8e5a1d1a0c2c16b01ce061274fc16b0309) (q (ReplayFast.packedGroup 6 0x97477a83051c22375c6fe8141080e118c702832d1c360cec28382cd003e019c0c681070e7a1fdc39a8086865b13ec2e281c100e2181c4d8804703ce09ec70b85e504f236c4139825d1dea0c147088dd702823094611832d0496183c3f28815031a1cc2125c4fb0cae196470a824b07ee0b02398c7310e763eb40434fa1808e01723abc7571bf9203e0148fa080e301c46eb89b10086203a766c549094501c6708813d00e138661ee8ecc8f131f743c4480f80e21e86099805c8e7f198430741e9808a3c82038c07109f626c439f815b1bfa3f444d880710e7e056c6fe81e90eaf1d5c6f741e9936201140e084fb1c1217a41ff8e11088a01c439f81551bae141421187a70fee1cf43d0860503d2079c18282791f7a041a3d0c9b11c2213ec704844500e21cfc0aa8dd70a0a17a41ff84230f4220543e185390f4e1fdc39e815b1bfa386c18581a7020d1d5e10784fa8e7f1cfc27d8e091c2211144d880710bd20ffc7f48fc91bae141421187a90f421f4c40a87570fd61f0c29b84d5101e37bc02e800f01e20bd470c85c31f61203e0fc84fa8e7f3f3c6f140719c22203c6f180711b8a38244d8873f1bae05647e4473f89f611142f483ff0a0a108c3d087a7102a1fdc3e1873d0a6e1cfc26d83131ff13f264d88d2f80860172407c0711b8a13ec70489b1008a3c8470d8e11088a140c7dc87a1102a1f0c29b84db0d2b1b8470c407180e217766f184fb0b4307f46fe40719c1213ec6fe8e11088a37142f483ff1362070402280711bae030c2828d2f0846386c3d386051f9101c64d88045038238247f484fb1bfa38442228dc50bd23094611820f1e0637bc70d85031f721ea43d087d3102a1fac40787c30a6e136c26c8e191c0a17742028fed060a0cc4195810b0d7a007c2d086950c1e195c03882bf05760fdc7b3839a80e310140e081e104f609cc13c85bf00e2120c3104fed936213ec1078def008a07047ff4fe989f637f47e78fd183fa378a7e4c7f70e7a3f2439f4fcf93623ed6022805c9f3f011402f4f0383820cd47814d2f87fe3e7a38dc71b0f4526c627d8d2f03fe378c0e082131bfa3fdc6f78c2313623f7402986071dea375c0f3832304f236c4708845d027e3ed47e78191031a109c4bb4fcf9f6a34bc27d82131bfa07fc6f189b100a63c8470d8e111fba375c09f85071fee37bc0e0860703ce09e46d88ef50646308c7f64fb59a5e13ec1098dfd03fe378c4d881c106c23bd24d8c9b11f6a13ec69781ff1bc607041098dfd1fee37bc790851b064a40027dac4fb1f6a34ba4d8c9b11fee37bc27d8d2f03fe378c02781c1042637f41928fcf03c526c627d8d2f03fe378c7e88dd709f634bc704844903fe378c0e082131bfa3fdc6f7860b1e42386c2848e1108ee26c41b081e304ee09e47f450058b1e1282801c1c103d2079c1908f0c9d8315c47604fff9ffe07a2790c1c11e411ece40e87b29f430ff42e28fa08bdb17b46f14ff99c361b5c70c44ed87fe3fe2274c4ed09d1104e1fe8412a00313ac7ffc1e30c0209e42524f7b809e070419a8f7a9ffb17a42104fdd83823f727fdc08d003d3fe628284229fef02e46974ff583820c9c77a4fdd864a3bd2790c6051e41384e3298f3089f7384c37284fa8e7f030c09c81048e43056c030449d893a156a289c40700a2144c21944fb8e4213ec21a873f1023011c02f48098ada13d23f0ce191bfa371418084f705be2b6a39fc73f1bc637f40fd8d2e8e7f1c8427d84350e7e014c02f473f8e42384c0298d2f0e7e37f469787211c2617e427d8435080e014c2198587094e384c39080531e4e08346f7473f9f6e127c6f780a31b6117b61828ff2801317b430e86bd1012204440b878d0fc21cfc2d3800902091c867098e0907fe3fd40168ff91a5e010c0228dd71bc617cc3908dfd0dba1b8c7088e1b1c3214141898fdc8cf319e430d47219c123fd47fc8d2f008a378c2f981bd008236c40218dd7005a0ffc70983071fee17d42fb8e171c36099c28487209fef3fd47fc8d2f008a378c0218dd7060e38242f981bd008236c401683ff09f610d47098e11087214147fb8e051bde174c30d86791c2e099c3904fdd8d2e1af47ee880c9ff3382427d84471c213fde7fa804503ea378a3f6c8170fd93fd67fa8e088e431c840ee4ff589f6384421a844700be34ba7f7c5cb09ba1a9a7eec7f70f4e10927d6c00701fd1e0e414878306f513ee27d8fdd008e34bc0268fac81b3136401480d89fbb384c27d86e51c120ffc0168dfd1fba010c02280411bae378c6d883070be638440a0850508461e9c3fb873d031a041a7eecdfd1a5e3f746978fd180963eb22cec59d08413e7e284830b1f3d13ee7098fd11a5e3e9c27d4feb87fa052c3e44fa788d2017a27dcfd11a5e384c372805d1bfa3824099805f08de384470284fb02aa37147f783ff038217ec0f48305066a386c2f885030f9113ee704805f08de381470881331bfa375c01e850509f63e9c2f886d91c353e9e1ff84230f423fac40a8e1b0f861b547d3853689f70c1418384fa9fdf378c36c8fee9fe7070477a4ff18d9e0cf2794c15500c113ee6f181c11e5113de27b854b09f51f2626c80290a6e1f143e488170fa61e6c40784130b421af27f7ce1b0be600fc28183091f723fae3d487d3101e1af434b8fea9fdb06440c6897a9fd71b7c70c4fe99bae) (ReplayFast.packedGroup 6 0x1e1421a8177008a205c7078daf08d2181c6d98db51e5a09743c485970f5e36dc32f859f0969383e0bb8005083a1294289878889db00f42764e0d8d2e3ea435e87170f3938261ae83fa9c0b199c32f8df69bfb0b1c17d4de38c0a3cb26d6c551094d1f263f3860e8f5b1554251463d808a1f222cfc5e50f5a1a843f987e90c7a167c3074da78eb23696773860e90531abc278459d8ae230820bbc785105211a440b8da71b5e05dc2f9859c9b43136409c85368b3b1e142348daf1b6610d4002859d1b4a14146f18def0845167600287851b66165c2378dad08d236bc21a804300ba04cc0aa8da10052136429d87c50f863bdc7a4859d0825378e2cb813d0a7120a641488171b65375e12e86570575308e1fc82c09053375c40b8da71b6a36bc61181770f0a10d400285971bc6369409e8505105137be78487a69bc7010c02e815903fa36aa40ecfb90a0620726ecc5c30c1d375e0028dd70152369a6ebc78508c6011c21a8005102e36d46d98dad03fa36ac02e815b1bae368217ac2f509e1375e2cb81471b8b3f643ac4db18b261c526bcc5911d5d11367d78027089934be2e58412984b37c42838dfa984717ac2f98e0c98430edc74f47db87b206423c2c811102e36bc3e68da51b6614143ed8784936300a47d44829884620763d38f090a71202e16480cc8fb7001440b880b008e1e1c3ed48178152001240ac2cd01991f2e3e58dff1bc207e46f448138ae2060a38cc5e90e31203e28285071c1d144e13d85128f0b00142cb8785165520363f2860e8bb3176424644ef89de3ae2405cdaf087e36ca3ffc0470f0d1fde2c881988fc7307460f855a8fc3163c0c947dd860e0c246ec47db9b66115c6da47d38cce198c70f47d18aa2128a3e7c5851d5d1e5e3cb8e0b088238723e6c04300bd1f2e3e58df303ea37923e5c1fd041e377a3e4c4a50f5f09ec3d4c6011e591e7e2c783e71d5d1e6e0cd8a1e8f2f115c21f8e0c8f1b181c19a4789815202fc6d447878bf20cd23c2c58109451dfe09c8fe0820300f40804777828e3f923b7c1c11e091d6e1d78ed28cf317d433c433f87fe0cfa0e5c1b51ee106ee0dd81ca82f7059c0bd440d87fa1032207c3fd081d063e0b4818e83bb06f40ee442387fe108a212c3ff08491d66228880e8eaf1e5c3bf46958fba1a5239ec7dd0fb5002e3c6800a8e771f4c3d447398ffe1d6a39ac8130edd1cc640987588c43207431045ed903a17b234cc8290d311c8e41487768e2f1fdc40646a190161eba2d3c7e30b4d151e3e785468d331f2c2a346958fa2151a310c7cd0a8d0dee3c3837a8bdb1e141bd400b8e46002a2eec16b1fc500e601c8fcc8b4315ac7b54333888e0cca0ebc1bf03ad144e0e08f5a8a0300fc7b044ff87ae3b82275c04f09d513ee2fd8f2e819b05bc06644d38dd61a82113c1c3044d07960e081e4830305ac0c0418382d6060a0c4c16b031107560df81d483a306fc0e841d3837e074a219c6ed0c410cd62038432859f071416743118812134a0c9c16d032506660b68198832305b40c8430d87623afa13bc04f1e05092e2c68e1283d7180c28941e7809e3eea0f1c04b1e4d065e0298ef082ef00e401f8da680e30e3c1c4833880cf007c2d981e6800b05dc0338e0900e200fc6f181c1007236c44d880050086308c27d815502b238446e28dfd041e3c0c6f78e1b01fe09e4281860103c6046408884a11f0e15242c08d79030605d44eb81a7145505e6084801e80cf019c099817680cf001403389b10086101c0bc86070866070477a811900c105e66f180671362001427d85a101af05640314067880e26c400280431846019c6f181c10c0e035c0628155003e109c7c481eb0b1e022c0cb40d7936238440338de30c0e035c27d84631c0a10d46e284d9101e1e6c40b87c50a6e13f40bc8e111c0a371426c8005136213ec2f385e51c36385c0f48f7b066a194c3f086990da105e627d880f0f3e1f4c3f58607038217144d880050086308c612860f1dea079c7ee832b1bfa083c6f7827b1e1a092c70b4177936234bc00240d78bda019e4d880050086017427d8005136205642d0400589f600146fe89b11bae035c01e8e0900ce00d46d8860701fe083c6f740ff808a070413c81e681af26c4002827700ce10d47cf40059c22375c09e84fb1bae035c03389b1007a38240f48e1b0a0e0014032843508c638142e28f0b09ae1a52002c067136207046eb80d7007a382477a8305008a00140f48e1b0a0e056c6e2805f09f6179c4d8843508c61f2470240d79bae04f44d88067008a017403389b1038201c477a8305008a07a470d8dd70a0e13ec0ad8dc50e623e9470240679bae384409e89b11bae378c03385dc80d73ea4776853a80cf019c01d8fa100e1019e27d803b00e226c439a84631c0a0ff421a8e11037a30840ad8dc50186136440780290f3e1e643ce87d3102a1fdc3f587170e761ce40058fe501ae019c6bc817302f205dc03f806b1b6203fc70a824d03f237ba07fc03b00e213ec2f584fb1362118c70285c5086a127c70b806d8cb2183a035c03b031a3e74036806b01fe140427f830d0622151c1bd87890fa11cd64d8803b102201c2398c3fd0b8a11447f0427789f637f47e889b100e2011c20381c10c0e1d5c0f3827b04f209dc219832d8b0e129a13bc757038201c430389b1008e079c13c8db104ee))) (q (ReplayFast.packedGroup 6 0xfea75fc7131d7d1e6e0d3879a9da30a641354ebf8336069c3a38a1e9d73132428b4b2d8e262cb218bc1db062d2cb60d3871116593ac607482fe9d4718ec3fe4e9d809e058a74dc19f0e26069c4d94e9990461cf42cc47fd8ffa1bfa74bc76904d53a561e883d314913a4e76882e69d1703ac74f4e7f8d2a20c273dc7b509bd393e35d86fc9c4703540bd47bd8f7a20c270ec3d506ae3a8a70cc56b1dd5385e2b581869c2b136429d8f0900521e7438d4ddd829613640148eef08251ffe23487fe9bb303cc0b5817f0ab5374e3b4826e9b8301247584db3818e007a697c4dd1a5d0a0602582809b4f1e0c3ae823c9b3f19dc30d4d6b8f0620643784d118bea186a53ec5d31f8d26c62f0841a935f162c75742f98bbe0be40ea48a38f76142a44fc2f303a916ae7738410893312642ad43ef8baa0c8e17881d486431a3c177c46b0c3509f62fc861a844f0b1c19d4007844e367c0038d6b1a22343c0588e950132370413e8e9903fe084c108820b1c9e39fc73d8e23009609e478e8f2d06420c8c2d481d503a60bbc120839a84fb001c6b58d111a1e16ac73d81e31c9e07c40fd8e231cfe17540ea81d3048a0904175839b04fa0fbc4d745ab800e35ac6888d0f03ee080c7278e230096197a113c0071ad6089c71181f11c9e080c73d820b1d32078c6e08007014235aa113c0071ad6227c73f82271c9e07fc0fb85aa913f001c6b5820d042616ae73d8e99049f091c3bb4227800e35ac6888d0f044e39ec1088e990cbe012c0518dc0844f093c12381d3039e16a42d582eb20063c3400681e5044e0c8c1cd424f85de093a3e6c5df03a91eae16383dd06751ea62a485188f4b0ee476d4787821a03323bbc5d503a51c7e2648f84807715b42464007800e00ea38dc4d90825001e02180071cf63444687871f1c460cb473f820f03ea1c6a38fc20503da080474c8e4f03ce39fa127c24f039d00ee01d871f1b8100ee6ee8e97000e39ec020805f00ba10d43c38e4f00761e9474985050be6108c3d1873b1dee1fac0fa8e7f02b6374c0f687771c463a6438e846f1d3a26c474547a5800e39ec23481f91d311e1e020805f000e39ec3c38e9308ce02fc74a478780820a0474d805f086a377474b8d111a1e00f428285ef08461e8c39d8ef70fd61ddc74c846f0cbe3a2c71185cf005610423bbc041000e39ec10781f9040a39fc7278e2305021c7474d8e9d0cc2376238fc007014e39ea38dce991c9e197e2fd85d50c7b3f0c79681d51c32074a226c5e103a9002e1da83fb07120962003c00b1c9e0114003840f886a017a043c46d00bd001e2268dc10016393c2898e9b010e3a4c01c87a31dee01140038dd300be103c238846d1d323a5c3ac8e8a8a0317840e9440f810e1134005863d1c9d021e0058e4f0a263a6c02280071ba6017c231846908ce3a2c74b8e991d2a179432f85c51b4d002e74b800b000e374c0438e990e36010c70d8e8b0052136438f84691d2614043d18ef7081d1cce12381d28e3f1f3438dc0871d32377438d877f1d251c6e0038dd31d2e04e4061800b089a37042f984258a0a063408040879d2e002c0038dd3089a17ac0fe81f31cfe388c38e8e9d09b6021c749832d1bba04e4034c4ed0a0a00de38f87a68047030c0348023006d0cb6021815900b9021e023805f08ce1ea201bc3ff0e3613b2005c4351d2e002c74c8445006d002e74b843500163a2c21c803790223a4a005c0871d2a1a3c21a844d1b8200dc0de80071ba6174c70d847d0c36011c0218d9f0bc63a4c6ee806900460ffc061850500161eac2124087886a11342558e9708ae10fc2258e991d263a2c02387870ba619e419640079d2e001c6ee80358086055402e400781ea11346e0818d0eee3a546d98e930a3614140038e9908e23e7c0328e4f02b639fc19e83070fc229a2003cdb31d26141407a851b0eee3a542268dc1031a04f401a84450bd213b408087a50f4e1cec06080070e663c243f58a7d08da3a2c2e28e151c2e1f84043889f12f6228c546825d00b60aec00f809b1b3e06c403b89d69c2f164c29c4e158cae183a53ec7e114f936ce3bb8e951b5f011c708477f808e3e9a3bbc44d01523702226c041089a3a2c70d8e991b5e385c6cf444d8082387c21a844d1cfe1dfc727805d02b605646e98e971bba38543d18db30f3a1fbc3bb8d9f1b5e3a642348e930be613b26d9c44d1cfe010402e815b1ba63a5c26c80291c3e10d43ac84131d32173c6d98e229c2b113473f804100ba3a5c0ad8dd31c3e10d477b8e148eff113473f8e1f086a01040f180ff04f23a643038f1d0b8a3a4c18283251bba1dfc02e4e138b1e3cea3bfc03d07fa056c6e98e970a0a1dfa226ce1f086a01046888d0f1c3a388c6d98e991b5e384c0fe8d9f1c9e03fc13c85a90c0e3c740e981d51d260b1c122824107360cc41ea8ddd057e00f425f8421089a3a526d9ce1f08e2175474a81d3048e36ca70fc04100bd387610481ef1d32078c7274e1b88de017a70bc05f08da02d474a4e15805213642074e138bc617ac07f8e4e9c23119c02f4daf80de01046d7805d1c46091c0e7807f1c1f03946dbc3bb1b6b15c474f4daf80820174687820903e639fc727815904f236ba6d9c0b51b3d1ea66e080a91d291a4e31a869285030a043d44daf9e3a3e1c1ef81948f0b007c08d80968b3f0f7c19d4177800a) (q (ReplayFast.packedGroup 6 0xbe40748bf31fd2320c28284d7125d04c6639802518ee2e44117816f02d605c44278c7f0262321c4298bf3123e401c0f4815b18762f3c0ba8fed003e101c43e850518d53fb60df8feca00f231c5c85003880a101c23a491f9722009463b884f045e31cc63f88530aaa156428b816d123b109c068413198ee05bc2aa855902e205b4359891d06c204c428a8407200524763598c7702de15542ac817117e61464283891d123e400e00f81bf0382400660881f31875247e0998405080e319c6358475007a00dc0ad84d9179d24760b78171123a247c00f485382b2231a427cc73004a31dc117816f02da213c0948127065215640b68c7f1f360342427cc7302de05c45f9884f080a400400f81c11875213e0b7854f0ab205c463382f5179e13cc26c813910a6213c00f42f582de05ac2a7855901de0bd40765001804a31dc0b781711e363fb60f98c1098ff114422b8c6708f631ba390c20b182100960b7854f02e2009400f840509122e447e9822f0ba21a0c30d8471118d00966398fd3045e17447f68b59004a31ac23486810c3500967e9822f0ba2009421a843f18fd00967f68b59172206fc6088025038230ec11785d120021e640f78c630e42319c7d486e319051c862a7855908de1b8c20d872109e940060e08c3b007e17cc0df8c1102de05b47a484ed1f72108c5f98c8709fa04c419481ef18c53fb60df8c11038207c461d4fd382de05c47e94fd5896e186a63fcc6f0d06186a463c0ad16b122d621c8cf2916705b4068467788a633ca177c09d168d098e05b8b6884bf02f45cd42338d520bfa09bc02f026e3f52117c383072a09647ff822e80cf0704033422f8cee0bbc1c1839504b205bc1c5854f02e2123c202801f03820a143bb825f116608bc45a8ba4845f08bc1198c2e84bf231c131825f18b5231e2aa854f0ab22eb41308f108eef05c40b680968cef0bbc1c1839504b205bc1c5854f02e205b463d8b9118fe304411a848f080a007c0e08285187622cc1338097175d0bbe0b7854f02e21ddc4638c11091a123c202801f038230ec2da85af03e631dc33b82ee919307c45ac48c787060e5412c8ffe916b2e345c38b8b04be08c4459477787060e5412c8fed20020e2c45a8283116a05bc2a781710eee08cc45982991ffe3fdc464801f118e19dc24648c98aaa101c464867709453ffe0b781711ffd40062a7849b09191dde5c681ed03f22e2c3bb8ba09fff074c0df85ad003d3fe67fc81ed04062d527fccc0d03ee2d427fbcff7040a07e46064ff7985607b46294fed916a05bc0b88c571fda007c0df8ff69fdb0e0c1ca8259116a315c7f68ff783da30ba45ac16f0a9e05c40e0801f080a123a459c16f02e222d4459801e9fdb16b40e940378a0600dc7dc49d183722742316c62d0c6216fa7f4c409080e145a7f2c1c303820a0a7f1c56f00de156c1c281869fc30474090801e82470f7c2c581231e753f661ef811103213f462c5811303253bc62c581131e7508fe1ef811f032108ee11f836d04752cb625d84a693a306c40d389d08f3706c443840d18f36034459681a51de10ba61bb82e89f9f161c21784a89f9b161c08685188bbb039c2ee4da78776369a7ddc6c704952cb63cd80d11f762cb27e4c0f51f7b02040c74f9d81ce13ca7b7c11702c53d8641686fc965b066c0d28a0e8ed71c8c3b5479b81a21e6c5964f038c0a079275fc6a505cd2c9e06d8a4989a203323cdca4901a23afc389879b076e06140d38aad164e18a41d782a90ac63eb437a88210ec608fc0e48aed01ca36d252bc57f07a61aec52b4ec780963c72753cf9d103d3a6e31d8e9587a615fc37f4da781ca0602541c5db03a52a0610d8da68d3b1a741884a6f85263a8a532cf750e01295e07e87011d4e063a524ce9b01a1274e3c1875d047125de3df875a8ee3013c78e4761874e0b141a381c905c61d8411f40d181a22a047de871114dd034675f8a391f7a29bc5248a57068618a41d7835f06d229944bb82c50546072406882e30ee21cd43b1881f150608fa068c0cf01a2034c4e98a7b076e3dba70cc37705c9295e1b28a5695071bd41d680730ac2274c70c8a7e94933afc51c8fbd14de3b1c74a8fc907f60f5c1ed8a4915053a567de8a6f1d7e28e41d98a5705463a52763cfbd14de3b1c4e981b11e053b1e7de8a6f1d7e28e41458e9502e615c47b08ec69d2b18a41d781c91ba6274c74a88210ec608fc7d6c0731de53a5637a85611e05374e31483af075a01d47d64a499d7e28e4524821b0c520ebc31d8e951ba614f437a8eab103202a43b2826e9ba718ec37f87fd105e02a46e94fc985160a4c1fd83d714913f1e10d829304793ef60d781b913a629fc7ddc56b1f6312e479f44c18ad613023b0c7350ec13eb67cb823e9f4b0b147d0c6a51d253e763da84e29ef7077c7c5462f8c6618bc2df4f71869e3d2a75fcebf1ee21d1c4e94f71835e3afc3a389d31ee206c453f4e0987aa38227b8cebf0e2629ba7b5c3ab0d4a1bca7b0c1b51e071c4c53f47bd8f7a143a75fcebf034a1d1c7814f5b8c761bfa797c2c705fd3c9e34a88228f6f3b64379472f8e5e1eda786c3ed1d921bd23bec77d06313c167ba86fc9e07066c5074ef581d213d2778c1a7162d3bbe1628e9387563a4c37945818c020792260c5810982166a773c64905093b8626680cc9db707c47174ed386d2) (ReplayFast.packedGroup 6 0x342c27884d7192603bc02d8155003e300c7f48b489927027c672822f116a2ddc6798ba5113e32f42338cd30bd217140df843502de0e0c1c8817102da2f8c014871b0f323d242768c030086007c2d681d505fe05641ad8126974b08bc04f8ce5116a2ddc2338cd319e6227c65e85c5086a1c7464f82f917c637740fe85030a0a315c6878b8384ee300a45ac60b116a334c2038cab170522d644f80550c1608bc20e84749167012c3bbc2790eed227e04f8ce51926027c672822f08be334c2368b77006611ac67f85e919e610d40b785550a9e15640b888b3185e3c6c2f088b517c62e0c109804b009e327c5de8c030a2e227c28280231a1613d426d892a916b22cc61785e1013e3394117846d16ee11ac67f821303aa0bc464f48b3813e3394117846d16ee11ac33bc20b19fd08be11788b30cee2ef40268041116919de33b8cbd013e339423e809b1749324e23e8ba4916b32bc669467782da034445a867716ed22d61178047116a334a1cac679095108be1178cff072a32f4459845119e50e561178cff02e205bc78d8c2f080a007c0e081f318ad08be117805f16ed08be117839518ae07dc0f88c7b185e091c7ff4395872a10862038caa872b027c672822f08fa32f40b6839519a50c8621e8420845f324c669809f19ca1254190822e992705b40688c93195f2ddc2238cf29927386c45a8cbc990f15540f18fb709510e5621e80d086431a3c1ca816f07060e2c2a78171091e3c6c2e9832104b617d42fd8b7f85120aea04fc5550956027c2518c93080a2dfc6178cab18ae321c0f68c7a990f32bc6498c8708c605c40b78405008e007c2d784ab013e1554253867919fe115c6794caf9926321c23188b2995705bc0b881c100a6007a649c4ab0a9e121a04fc4ab0a9e324c04f8486992712ac6498c7b19060104643c0bb16ed320e2aa817102da025c13f84a0813f027c5d28c9318f6321c5bf8c2f02e205b402680971fa609e41598c5714fa320a649cb7f013e2e941ca83830516095c643c16b02e201fa5bfc4ab02de153c0b88b7f1e36121a5bfcb7f09561554251809f174a05ac0b88c8718f6091c03f4c87808202f45bb4b7f809a2ef40238b77013e2e942558b7f048e028c63d4b7f8a9e1404243409f813e02c45bb409f813e2ef425580730aaa01045bf822f04fe09e462b84a1080e2f6461781f31f4e33fa641c1f319fd2f660b781711e312ed60278b9b864a3c725c6c89f03aa2e1e17884f49707315c0ff8cfe96ff05c40b68041012d2dee0f9800496df159c1d886f496cb11ec02380aa96c3014c7954abf8ec61e4a534ca69187608446294a6983ee07fc63b44d38022004c2fa84d285df187c300838b072217441778f5d0d860cea429c5d10c3516c65348085157d097e012825f172202b404d8b5900822eba12fc0b90166029c5a18041170d02ae12f80ab08761144665425f995632e42228cb4815716c466740258156009412f81bf03823fda12fc0ab04be00940b7816b02e205b400f85ad00ba0aac4298875033622625a4c505125d214e7e9838307163b7c70481d51f863fda2d8c43919dd02ae055825f045e0e542aa838b0ba21a0c238861b0bea17ec2fc82850eee12a2055c5b101562e6c4298025050202745da40ab804a02dc01285b110a60a04055491f840a0012429c5b1038205bc2aa8171003e101c250467382de05c4202801e815702ac5c345b18ce616c401280b7171a07b45c546738b62097c012822f016e2e342ed81f500ba07541b38b948b63312c5cd802502de05ac2a7855902e207e40f681f519c2001464981bf1e360fbc38e801f195e2f6467484f909ba05d443c42ef8382134a131c6dd0a31097e177802504be098a269c5d10722156430f85bf0dc61b74269425f85de097c01242ef85de247c3398025045e0e541c185d10d0616c412a885316863f4c6418b6516f617bc0b8816f1e362d840138395071602745b78b470eee0a147e1830516921b645c14b498c3610d42818e0d16fe1b8c17c8b5d1fd62d22641c4650c3531fe2aa84a8972f080c1068c148b6308bc2e886830c6e16c47ea484f86b60bfa339c22f0c3e19cc4278b970ba218da633cc67088e10f465a4c679956114c6654b9785de247e0128ba1015e2dca427c22f05de0e541c18255123e19cc2ed884f02e205bc78d816d09262da623a80d0923f17d4117867307060e5412a85db1fa9213e0b8816f1e3610d4249884f1a222dca427c435109e10f46888cce909f10d46888cb885df0bbc4278025123e098e1318b42923f117422d8cdc85df009410882ef118e0092177c84f004a05bc0b88f1b123e2d0c5b0843b16ca1254177491f82e205bc78d802508aa02bc5cb485381720092427c853109e02b45ce485396de213e012816f02e2213c4298b611e36231e1028b5090a70844012425f815a097a427c0250422213a077c16f02d603ba427c20f0b8a2d0c5ae8027040a07e45a88b55109e1d647d48b4905f22dfa427cf211706179c3cc8ef71e921f9c30786610cce2dec5b4860109d62d34276849316c904c630f8f5c804b2e44463802518ee04c4631884f037e0824608484f804a31dc63981311722318c1c1838b07f605ac0b6895502de05ac2a7855902e2007c20285ad18ce082460881d5109e2f3c279817509b221e2427c40718d61014633855502aa)))) (q (q (ReplayFast.packedGroup 6 0x28e05180238272008c12f8b5916e604a446340a38272079410880a31771079609c8c7704160794608413982720796094825e8273008c09c8b5916a2008c10086e516b904e609c8c110dca2e5a09cc20704061b9463141279ff230ec4648c108157027c05581270716079409c88b30a9e15542ac8f110722098a0f2c5fb0f5e09ec009804f05de07921c8c099174d0e2e2aa8639018622cc1c58465094d0e2e4598555070718e425442638dca049c0618023116615641318b4d009e09dc7cd8fb7190e155479184a684c7049c2fd88b30aaa098c7f981e504f612a2131c0f507160e4436c833a824f008c11786e509a502ae04f822f015503be40186a6815702ac011812701de008c13188b3168d098e0118383049a098a1c1c09b168503be011812701de0e0c0258673013204e45d043838046049c07787770ce602640528ba109023382077c20b0046049c0778405038205bc0b8801f009619cc04c8139171503be1058c2708ba049c210816d16d102ae011822f01de02ac1c140ef96ba03bc5b944d389a62d445aa81ef16b9098e3438c22827305ac0b88138824f098c0938b728cef20147f746739772082c5d544d389a6081c0fd8c0c89a730fc0f88c148707326c1058c148157084c055426384c6314c0f88c2a84c707fc1058c0c824f2d540f98b5081df08241098b5081572dcc1038c2a804703bc011838302da034406181c1008a19cc21080aa81871a142fd8852804705b41c180d104c603bc11780230186049c13e84d3188e313c21f8439189611ec62144d38aaa03bc11782630046030c093838304fa05b4068828b0a9e15640f787e30cee10fc21c800508f630621c1c26301de08bc01185550a9e0e0c061812708e211a42cd84d303de00145c1805b190602a45d544d38a9e15542cd8c4b1706016c64180a917590e0e21080ef0a2601143bb8c7e84c703bc011826308421a1c2898555070609e42544383808a05c40b6809705760e0c5d8426381de08bc011855502e205b40618c9b04c62ec4020809704fe386c64584d308e211a425044d382da09f464780d10872325a1c1c24d01362e52131c02301de05ac0b8809b172a04e6126807e81df008c07780410272318c0538bb0827303bc02280410272097c05480a7090231ba09ccbad03ea2eba094c5db04a2074a077c02502520e2c011838307f605bc0b88263003e070409c80ee84c70e2c011838307f605ac0b684d28273017c0b7816b0aaa153c0b8816d08e2166c09c8425003e098c455467798e608bc6134127985607bc62940c3818608240fe8c0c818730540f98c3e8047008c09380c3038205bc0b5817102da3f4c00f8fc306ba134e1318899035e219a131c19b034a21d209cc16b02da2742061c02302b215542ac80c30272098c3ff4139824e030c2038e1117b204e40b785550a9e05c42cd801f084a165c5bb442582d605b417ac87f0336229a061c12702de05c406186e505ea11ec78d8c8301dd0bd609386e500be12dc239413985ea309a061c1270aaa030c251810188e2017a061c127004605640ad8133027210d43d6847b018608bc0948024818715542a78559084a2fac5d58c2b0fc62f146138c0d0186063428285eb020110962ac854f09e6155428b89b505ea134c6298bef188e2f242f480c30849134e0b688b50cee07cc44f8bff09b206342828a848273008c0ac85550ab2145c093816f02e205b426980d1015611ec78d8177116a0bd421f8138824f008c0b6805b01a20104023812716ca1eb2269c16d18a6311c627844501a1049e2aa84d280471554011812700ba0104022804700862fbc5f981f9172104a61288ffe824f008c0b7816d045e2e945f580430252049c19486e518562ef40028bcf184e115c48e4bcf8aaa156428a4bbd8aaa156403284670a292e9602e80230aaa0104022804700862fbc0f98b9197fe134e26984a884fb1a142e8827c970705b40b58f7296ef04e40024b4982de05c42db85b9003d26d65dc81f317590bd667781f3189d04e662581f319c1008e011805d0aaa3d0a077cff7200231da011c47b01ea15542a7855900ca017421a847108ce00b402080450a2e0bd42798139136a176c11781d304a2008c65c8bdf199e03bc6774023837a17ac0fc8baf172231cc6358023179d26d62ac854f09e6155407a85170cee227c45a80ef184e07cc67748b5999e07cc60e489f983207cc65c467797be07cc5e2422f84922a0a09cc5590a9e13cc2aa80f50a2e313c6238c43179203be28284d9027226d204fc09f19ca08bc21a889f197a03bc617802b0b9e19dc5bb847108ce33cc67f8cd30bd2082464f832d180613b43d18ef70e362f8c0ad82f48cef19dc02a889f01de30bc117847503e2080c62b8c7b03c602845de467781de30bc117809f19ca119433b40ef81de0be41178435116a33fc04f8ce519e61194669847116ee00cc0778be30292227c65e84d90daa00dc00340ef813e339411788b519fe11c45bb846519a6227c65e8cf30baa10d41c183911a163efc3cc8f490666343c07781d50dba0bfa077c22f013e3394679846519a611c45bb8435113e32f46858fbf0f323d241998d0f0f3a3c2426b85590a9e13c41f780ef193e04cc0fd853718ae14145c148b5837e227c65e822f013e33940b785550a9e15640b888b516ee119c6798cd3174a) (q (ReplayFast.packedGroup 6 0x18a41d78ea9203214fc37a501984360ebc3df85ed05a6309a63bc58f02d63b742b880c918ed3d0e00b8011012d0b0e1bb82c31e8609a280bc6c90e090dee1d4816706f53f9616282e494cb0f34532831e812b0f8c04a8fe49f7f1a942b180d31d25041e2bd8fbe8207041c00181029da70f64769501581f63dda809c2cd06753cae13d84a91e56129a808c639051117e62fc85be86f71cd41bd42d785ae08da807c1d901020a0a806c37705a608da7bbc3cd0d763ddc34242718baa0752038c27300e109b6138837304d930fe3678119187d3afe06a8ebe9f43159c06a8fa0a017402c56f834f1605402e1a3834b15cd4026007805c8c9f102420284f08c97192c3275007803201fa800c17107353ffe2b6848e9ff70eec7fcc0e51e41321e6438b03069a26a27fbc64916593fbe11180791e1d08b611686f09fdb1834258866e9927161c6494feb882a3bea7bdc11f1ef5175e2eb86369fd3088c7874fe3838607041424fd58e5619a27e9c3af055218a43ad8fcd9f2e1bc27e0c5db0c6d3efe35d870083c30b1c35686a903c13ede3768fc09f4f13242b6841509e13e4608f811b003d371604a86731b8a013c1414b958dd62e526e2cdc5050d3c5e2b68f169ed7076c6e34f6389a2156a63bc58f1dae31da7adc26901ea3d0e0ec83369e5712dc3c64f238fee05ac2b88e0f1d822e84537405180a2128a3dec57b0d761a1429284c701f61ef2750cea10d093c8678881d305f5318e3518c629e230bec2ef82fe98f7163c63d412d80a204b25a6c2c716992e765ce8f1115853c6617e839b038e086411c4f1185360a44553430f87a21d94187403b897600ea77fc21b046d3bd635986fa84df18ec1374edb87b23aba76ac56d090d3b3e2c78b2c9d970f241e88b129d17163c75d4e4f87b23b7a717c2091c5d34a669b8d29041234f270cc711057538462ab854d09e535e62c88ed6821f043c3f04d499af237cc76d8d489af335e40ff820b1bbd37163288fc305050bae08a8f7a84a30aac14b8ac2831309440c4424387720bac1214d799a5607cc69a4d2f8c021952688c6af1e2918be60a87e0886718bc21985be9a1f127c28d4d0b852e076c69a424384860e6a67fc58f19e73cec0248eae99df2064752868499d30334672c5511e7506560b681950321338660a819099bb334c5af820f16e9334e5ad8c65042631e2667cc65187a07ec5ad4ccb884e32f62c384a085db0bb41cd4cb9822232e42694c6f8b1e3cec6378eae99730cec3028f2d0096064265ac04302590bbe3bc82ee995f0f641fd4cab808a3f0a322c57b118d18ce3198644993f1adc35c880d8fbe203264dc07d0ae2123264bc58b0c3212fc213847700ba010c0488c938fa2145a647cf03032e3c74027851a991709a41bb8314990f0d4c1a5899e99070e9437946478c8e1c1263fc6b30d7d31ee1c382c918ef30547574c738d5e03a41804c6f82123052635c2250865318e0e382fc8edf0f9c2c8876e98af0104024815c9897163c3248c4a98a7152c2474c4f81d20b2460c4c4b812a2cb2623c1c51759310e0898672987f0cf45b08fe698771bb4110839a985f0ee40e686ad05f930ae2c38b2c861f0c3c1354179821e05e2613c629043608e2611c07d030130760e686ad060130660848ee0982b02447c84c0d899204ba601cea90de92ffe0498ffa97e705bc1648eca97df09a41bb831e979f023c5e74beb8b223aea5f1c3c3078a293a5efcfe11e751dbe3b7804b1af12f6614d82af15a52f3e044801e979316bc2d6838f0702088c17f80dd003d2f1679d80c902592ef62b186f48cef19dc4024bb983a60bf25d8c8c3118a16fa5d7c947129216fa5d6c2c9003d2eae1a588f8974f15b45b44ba581d22d0a5d0c0e1003d2e5e1428b97050d2e7e1e283c114d52e7614d82a515352e5e0258fc2972b0b2c1cd4b91880a101c2394b8b87363b7411085be97071f947a4803896ef00540964b73808a3c725b4c415090d2d962c883e70e092d762b18ece8c9f193c2df47218ade1c825acc6c904952d561de807d04b12d463258432969b0f7c1cd47f787761fda5a3c0e909ed2d0e20a84f683c316fc53e81e1067129f636186cd0b7d18fe31f86430b7d167e163859e94df0eec74f464587720acc0e6821d04ad190632086450b7d29a61e88a6e84c7117413149b588e23e7a051c453014524760b58fe2919311446e246c58d5e1b12463c3d11eb515662ba855880db1794036432180660c8245ac4d11f9922ce2648f9c8e3700a438d46bf8afe1afa342c3cd0d09227e2b18f6a90a717e453e484f88a63efa402c0291a5d1fde2b78e8a867f00f419f47e387b21f3a3d6c3b7030919ce2c786728f1b014c3c6477787b23bc23a9ce19046d1c8674f818700de3bfa362c2c701d6213a35fc3d30df91a162bd8e4e8ce70f8c04a81988bb31abc27a45cf8bb212222a1cb9f173a156a187cea50dfe1bec2a1830f0f0515662908ed48aab15242a8854f8d5e3bd2269c11107be0cda210ceaf01a10e2e1c584a6882718d41c8c4bb09190e2e7c3804d09410c7636286be86370f9c3fb42ef863a0dc418d42638b8a36947df406d8b8201b212fc02b0b9e104a0f2c56d0e3d04e625b84a28157004c7b140a382921d4a011c09f015604e401181e502520094534804b014507960f2872118ed079610882031855) (ReplayFast.packedGroup 6 0x1a243f8c5f509511a261c683970506154c0cc8bbb18f230043448363031a4162344cc5503ea32720e6c38d072e103c02080450506004c37686eb037e16fc2ea81cd18f23b7c82d45a588ae10fc66840ef886a03bc40885a48b4f42fc34444558a9a08bc842848c81df03bc85f8455197606fc2f08fab18aa10d44d8844d0b4e1fc468245a785e6169a3f8c5570d46202417885a783f63272077c455086a116c22e85a70c1a084c0ff8cb7080e1bb41cc85530a9a06fc28085e1089a426c4d882291f563d4416885ff09aa42bc6208c6118ba1c747eb8c5f0fe21a5c0774775849231a22d3c455086a32dc22689b10d5e42ca2d2c455217e10d45ba8b63089a26c42d285c30d5e2e022d2d0bf16ea42dc2d385a508aa2d8c0df85e11f562d5c21a89b109aa113416890bf16ea42f43f8880303fa1a9c5af82f31701169e0df845516c617847d58b57037a426c2ff8b7d0aa6101c2a686ed07323d445c285e3217e2dd485a8b6b08f642f45bc87750c3a169c34b8b810e3a07f45af50bda13617fc5be8501045242fc5ba8397070a11ec23e825916f23f047eb4455a17a114422a843510222dc285ed0bf086a42f4860c81116e942fe0df85d50bf142f62298cf0a11f341465d8d0717c21a5c8474fab8dda1bac2038faaa177140c20f50b98876201285bcb6b216b115c5b850b38b82170c686847b19d51a2663c8689174611f405e8ce28d1302bc63c45f98dda1bac20385f884931a2412450b1892a2eea857cc4d188a11ec62c42498dda0922658c5ff213632c27e0c6ed0cae19645bc824984923f02856c49316f942ae678844916e142a61898bf6a14f429c5b88ccd087a32da853d0a716c6111c65650a78872114c5b350a599321114648502d93a240b2658c4931961428e3658514a143428421d8445196d428666684511959427e626803f198d42760aa8d6ea1371bb437581bf080a17842df50998bd217ac62450978b8a170c6615095876e0602849c4d70b961a9a35ec5030be21af2848c5f50cea186a847c2df0ced423617881cea1173cec06850898b0a0f6479d41038a0a040a400c0690a0a168c29b86a710021f12843c0431e5142161238500a10704fc28285369b9f0b846e741bb805606ea840ce5d09ae3942703c43d1c0d41fe0d3907d8362276a826d04d00bd41ee836805ea0f3387c2545077834e28ea035c4d700d52f7e1ec8bdea0970f541af83faa02b0b1480a4f3f897a3cfa7f4c3e30b221e7c79d8109179d3e7677c89d09d830d141f64ea7839e07240024833843620cc4634db3913e1a94753424387a6063a0c4c16b048615340c44c6b8ade3e7260cc16b1d812d461e5904a962b037c60c4225844a2d42362c3bb0d891e160468fe88c9b19346354753874e1d4a024c0490f0920a64148b150a5a268a414c5310a562692327c6af0c9e20a46d984f6a0eb0ebc379483b836e20ea82bc1a920ad3f9e08c8fe698e70d9c639478781ba1e1a548c5770af215d454850738aa6129a838c5870a2d41be2a884a8a0db003403f4fab8c0e16fa5c1cb8300d910ce0368fab064108862df8221086506261dc82f1031141566ad90551acd41ae2d48334a0d33be415c45818b0208fc7965067837e419a426c1b9109933760ff8c3c99a733746694f658aa612827a2c3b31ec92d360b68b4c99bb3374106821119393a465d08e9e9d133d14744843d1d21419e0e18256a0cb3d146ad9055887635827a2c44908aa3a0a782c2ab20a9353e31180228f0f13443c349df9a9e279414d89de9a9f0a9414889ec863f0f34782831e9a3b34744d28529163134762968521134d346e68d8d43016e353a68ccd1d1e8a02d405f8d18988f0eec62382ff05fa06fc5d050638ae2121a3c3c2c90f0d37fe074805c9bcb06e40d88a0e9aa716345b283e703d63cea5c5c3b9171534c60d88a029a5334c46f28d5303e6082c6944de59a62084c0fe8d289aa734b40ff8de09a6334c46a981ef040e34a26a9ce3d03e2354a698cdff1bca07ec698506181ba305282fc2c901ba033282ec1130a2d416e155905a975b3b745d6839aa0b70a5c1508a98993718d425d8c9aa0b30aac14b8a46a0af068c4245055854228da829ce2d060e376a18bc3c9062d41462c98974a09f15d42854b77801a2dda426c1b51099413600780f2a09715f407e818e8ebf3f1c3af88c6a0930f1c1e28a949fab3f5441750479dc61bd2822c2c5203d410e5739041834a297281fc11503be0cf2459c56f116536fe7a18dbf0b7d40f60eb81d10bb6121a81dc8ab034a24326a2c56f09e534767a28d1d0166351281cc87f035e242281bc883035e243281ac1591e7532d68048cb49b7f02ac00c80969b7336e46d581f31b7d40ce4fe81af15cd3dd659081af145d041e1e686bb020e3dd418b4e2387521594711503182ce05a44ec502f8a963e6a816d02d035e06944ec502d942a066c53a47958f2a1a12764c3a5068a227c7648f4aa0573acc1364eb18d5e3ac2814cf970475409e527819b13e52f7e2c58bde98470ef461150259df20afa7d1c3d91c2535ae2c58fa284570e9c11582dd05a635aa811c4d304f23f62173c39f05cd4086267855a8d831b042678514821f3054087801e9ea3180c7a8501f84360e9c2f64b558c6a2d5237bc3ab0ded407600a80f0a0373aa437882d98f7e17b416c8238a033))) (q (q (ReplayFast.packedGroup 6 0x9ee6208c4509ae0afa034c0ff0052155c2a684f1070a0e4c13d8069067e010c1a08c41041e30f402e815505fe3a7c5e581cf05be091c4fd8175171d0d0602183850a9a0e4c0fe81f918ca092402e815505fe055c0e7433f97e207f45fb4069805200b41a0832d17e200fc2078bc30e321d62000c0ff0052155c2a684f100d2000413dc4d709b62fe45ea827b067d000607f8069005202ac373853700020d061968bf88003140c01683410f8a1f0c77b8f491f5200047dc4341805a0d042244537865a302a299c50318c1112601687a10a6d0d06374804318162fc40fc850317ea14cc2c983f90d221c52034c553083a00a42ab85150bd21534278802d071a0e4c0df80f50a0a13b41a087a70e2e112426b8069125e16c458580f7001e18bc5424449998a311434b83130d7903fe01490970bd200b402280ff089213b43d387170b62135c26d8cc517aa1a5c35e8305061632ac64685a9064516c601687a100d11126014909701fe01140168449065a302c5fc84d70f42140c78580368893425c07f80ab0dcd00e684b802d070a0e4c0368659007218743f387ed0892055417f81cf045218aa224c38d07260cec5d4827916e503fe2f48029005a07a43028277089213b45fb820f17ea144c07f8c0700722ea2224c02903d217a4016873b0fd6183c22485c90bb2135c2d845d9991a32fc10787748b9317a432c86650b62135c660851318d1112613b81e917ee083c2248bf50cb2144c60345b1827a01a2224cbf50492301215fc14100d100a6016802908920afc64c8cfd042607f41078b7118a231d430282490a2603fc67a8cf717062eda2a1c67f020513ee30284a983f63152224c0290db633f2207c2f102b6402407843ef805a183a1cac5c50c1e1f9c77b840c864b154c1c6908a805332dc0148657015633c41ca832516e200842e2802d042231d420882490cfe3bdc67a8cf70fce01b21cac029015633c464c81fd18a2130c1098f9f16e100a625b80290aa60e340168421093633da19fcc4503fa3232192ccb70b8a17c4016854d0aae1c742788cf90c1e1f9c3f28ef71e9242e419f8bdd17fa09ee178909c82af091c24741038dda1ba413d8d2e81df2de41248b5a80530afc35986390156107407786090be200b42a98557196e14542e28029020633d432c860f0fce1f9477b8f49067e2ff4027832502ae2f7440286e119f1040e2e2802d0aa615342ab810280530afc64c80290492083c63a40298d6602ac373802d057e33d403687e71dee32dc2e282f917ba00a420843219942084c5bc42bf815633c2138c1ff18bd03be2f886b3015610741ff802d0aa6155c6788cb70a2a171407785db0bbe33d467c86590c3a1a5c30787e70fca3f147a481bd067e314437384eb17f903be2e2802d0dda1bac2a9854d0dd2155c0df85bf01de33d4081c1290492150c63a80270cc2369420840ef8cb2187441a895312821ad440640ab820603bc15f83210aa610742ab86b30a2a175437686eb0a9a06fc30c86150b7e02ac00c82710c9e0e546348c750a0624bc26c84d717a20be464243958aa610742ab86b30a2a0e54281850917fa07dc1068c5103ce32621cac2ad12810c8615f810301de175401686ed0dd618540558271064231a466286dd041a3232190c2d100aa0c8436a86dd072a09dc667820d03ee31021cac395041a31d46428bf502a6172c26b8800872b329c64c8bf70b96135c09f8800864332241908fc306b608346544321991207dc6304199909e1e647a48320831b00b46608cf71a12345401085c906661e8c77b8fa90e36344c17c8be6820703bc15f85d5060601540168397071a1a2c27d8285031a2b2c1568102831b015414b81038dca333a077c10301de1a0c12484b716b613ec5ab81f50dca2d7a077c10301de2de2081c5d5083a154c238830320f103be5b185c901de040c36c8b8482072e045b185d5083a00b437686eb0aa615342ab81bf0d6613c45b8851509ae140c592892f0c2a16fa077cb63005a0be45a58b710dc61b545af8b850a063772016c18d0206426c2fb85fb089a10d44d8802d01de154c1c683930aae06641f780e9067214541ca840f170a111c67e440f881e2dc45af8b570a060544184899c881f111c64c81fb18a10e565b38c4903f63242181c5f51b3d0afe0e6854d0492093c24741cd8a9a12240948486833315342ab85d8831b063401680ef16ea334422390aa831b03bc016818d16ce11145b8418d889211746664103805a03bc853402d81de00b4138844d020642846684103805a1134138840f008a06340cc81031975066621d843919e10636077802d089a09c40e7840f0082091c0c6843b1776026c5d1418da14232ea016c40f0082154c07784a3086a00b40324103988a07e4634402d881e01042a9801301de1bb437581bf005a040c66885d50fe216fa081c40f01de011462481fd020500b62078045005a111408181fd18a1040e07784350a9a155c85090a513621c745c3402d881e01040218045005a03bc0e6839517763154600819904ba040c1b38c9c820717cc099830703ba1d54181818d020633c20cccc0118aa2eec1c6855303321bb437483930aae12a433f8655057e17f41b183411a0e147c64e8509061216c2254c55309510e56207804101de10d42a985d50729073620780410aa6010c02280ef039a) (ReplayFast.packedGroup 6 0x1704000802d16ce027477b87e70c1e179c84c81e919b5009e004860b039a00040168055004e335c036813101b205020a4cc6d0a8631220a0ccd90a9a155c666847509e2135c33d8b28826300040a0406d80d200043328c6d0a8607fc6244027804200240e68069005a1ba401380d90926344c03686570cca32041fc8cf70e2a053c2c9806a80db04c462e85eb00d904c67f983271a2a179c036c26319ed009e00481cd0926084c6524009839a182c004806d02ae334c0e6800902ae052403685e500d2196401381311dee06341098c8d1932329c3ac82f917a506360e68069001205240ab86590bca01b401381311dee084c646884f193104c62f286590c3a1fd40ff821304e23102013c0690b8200b43e48b6300d217040168ef7004e2d1439985df16e204c45c04157829201b42f280690cb218742e0802d02ae1f9c3f28ef70fe6063406c827104922d8c5c08027100a2d140cc8b4a84e33f6c5b0424981b23bdc03485c1005a07fc6228c5f004e20145c78bcb0333091c84640d98dd603620c6cb5b015633720abc0690b820fba0a4c06d0bca01a432c85c1000200b46568c6d16ce05046d2802d004e2e64123871d039e3364178880517ad05061098c9080db01a42e08001005a36bc6568ccd00da1f9c77b875917ae0be466c813189ae1032051c6390aa641e2004c1cd001236bc051821116c5028e0e680690cb2028c05c871d170217940168b7109ae0e52051c28b0c16334a04ec001195a00b42a685570e3a33644028bd709e2103a004c00100d200b42e08cad07fa196430e85530a9a1ba42ab820f03f208446488c4916ce07a438e832d008a336c66c8bfb0a3e3334278805d0d2e141c26b8133166a3c2c4958c9f001101a6000802d014632b466a85db049231b40988cd103aa0b4404e8cd70cc2083c648871d05e233640348bd6813b04a45cc813119a20924636809d17660a040fc8c48826309246368129173204c40578b66826331b44da8c4903ea1b9464840a3a17e028c680812904922e8c63c80af01ff36bc5ba40a38926028c1248cbf1a1217941248daf16f20084016832103fe31643038ff309d61c741828327180a34340038cf50a0e3832077c60709d60c92051c397071a028c07f8c3d03fe36bc07740ff83f208446d78b5681570e5c1c680a39e0e2d82034c5c5100a19dc77b85a30f91000600081cc807317d47b240299eba3d92013c0270821000e30c8b90800300a4055841d005a1bac0008475000632ec5ba80330072177c17c8e1117c21ac4051814909b20bcc0b08037193a341c0fd827718a900e60558003197600045ba8029005a341426b884f0f321e747a48f090666420c6838c0104ee31540fd86db1939000e2f48001005200b40018b6303fe08446228c690a8609246608cbf00da1f947a4833309da331413b8bf88007000c2f480ab00520004375803900d203662ef82f905e638443584069815600a4000841d08ea17a400180390b8a00b4375854d0aae13c403486230bb6092419180d9170203bc5a584d703f2201448d8b571dee04c43f3873f16f903663748211190a2f4413180a30292195c1b48db1119101a601485570a9a13c40558001083a11d42f4800300720ffc016806901b22e041088c8481b3036426b891701fe2d6c332839481ff17141088263109e18943cc86db0fbe1a5c64440d996f2084463e4069805217a400080691a1a06645bc40698052155c2a684f10156000420e84750bd2000c01c806901b209c45c040d9805a153426b80d90c52055c55540698052155c2a684f10156107423a802d0a8601a45be8b811f82036626b8691165101a62f4802d00d210cc68940698bd2098c32b865902061b6c0c6403999a62d7c12481ff0642310401c8ca704c6195c32c8103194900e62a68038800717a40558029000200b42a68343042607f46698b570492000c01cc5df0e66123a001cb6306862e0426b82bf169e09dc3734001805202ac01680010bbe0be438e87cd03a60b4401c80690b8a000c5e981fd041e2f2c5e882490a26091c5f28be7171201b401385aa80d300b4055802900020be438e87cd05a200e42f48c8d0bb207f41078c4518d2144c660806d0fca3d242768bf904ee42ec6624003805a02ac014800105f21c743e682d1007217a43ac87991e92000c36990bb1951000e01680ab0052000417c871d0f9a0b4401c87590f323d243ce87ef029603640018ffc807332ec5f08c9d09b200e43698d068073052c2818737006d000601480ab005a1bac1c2854d0dd20e4c2ab84f1000232ec68285cb007232740348c01006a0bfc5f0908f03aa1c6c0a58ddd05be16a43ce8e1509fa1b443c0830503720d52034cc9d09ae172c20e83850aa60e342ab80f50a0a0afc0a085170be617bc4008c551a060d3c28983fb163100e62e5802d081e2f8438d879d1e120cb460085051b41000601485570a9a13c401685e9212e0004661806909da30241968001005200b42f485570a9a13c484b8cc300d213b46048ca703fa083c62f8c8504ee09242898d0d1f6a00e46894069805a1e8c39d8ef70fd61c6c5f4840f194e07f41078c5f190a09242898d0d00da344a000c0ff000201a436d8029005a17a4276873b0fd6155c20e855301ea145c375838d0dd20e4c19b86d10bfa09ec0fe81f9194a319403682491941)) (q (ReplayFast.packedGroup 6 0x24342b880d88007015400188fe829315a47d840ad829202b405c8d8e8293352c0598d1e8283026c0508d1e827b34840568d7080d305ac2b5806882631d1c31b412980aa0342078c3d9135d03660d88874816f0d8c7a240a38a923a7a02ac055086a004c02f4055886a16cc2d68407080a015405180b70c361a3c07880d9040604a206cc055080a101c05180b7086a16b42d9861b0d1e03c406c8c67214e004c31e8131087a07dc7244131880a07dc723412981b2028c20384051c0e382a078c0d90146101c2028e63087a399a04ec01d080a102404e80f081b3101420380a3016e10d42d985ad0c36028c2298447080a101c05b8c6700aa429c009868f1cc207dc1018e450cbe380a05bce89088e11742298e8481470154051868b01b2101c20280b7087211146ae409d89e215bc076405580aa027206cc407080a4152051c0a3080a101c8328d67086a16b42d9861a814716b42d98435080e036421c80a281b3101420384350b6616b46ab8d5b088a186c6ae40b79aae11446b140a388a2186c6b1409d880e101404e8d5b1ac210dc6b2409d880e101404e8443089e3a0a04ec407080a3a1c21e8e8e812f32bc455405580aa101c20280971aae10fc6ac4097889610e46af405588a60152036c2b30f4901a637485831dad0156203840508b2111c7404039a00a36fa01bc61900bd00b63488df080530ebc31485610de9009e23785d30cf1001e14c8ea2800300040038027005a325422a8c710052083c671402d800e009c66f8001089a0b4484d85e10a0200b42a6855705e60c8c67584f517b6136c22a8c710052338c2e1803719ce19843498367028e26e201bc5ff0c0217f4663909f013a33b2014c02700720002013c001089a009c2f08d10804f000401385e1064615342ab84f51e29009e00080270bc23c52013c00121361134168802d09aa009c236846b08be00a45af8c9d1932329c64885c30066027402a8ca880530004013846b08da426c0148605006e084c03640378002426c30284a916e900a6000802708d600a2013c001089a0e141c982ff01d2426c0328037004e01a479280650426000484d860500db07f45ab4069870a0e4c17f80e900ca009c5af8f2500ab18140ff8c40806f0004226838507260bfc074847b00ca135484d85e3005a42fc2fa85f70bf600dc5af8c91194232646528ca918820ffc30e8333037a1e8c65385c70d2e3f1201bc393071a17dc2fd8339006e154c2ab851516ae2e145b38b710612140c58340378bf617dc03481fb006631446308153006d009e64e8b7509f63c92003c0012136001c30184ab01b1001e013800700da182c00080299e4a1132013c0a3000f015425580010bc2101437686eb0a3a00a425580010bc2015428e8f650956000422a806d000e31d40fc8c50800f00042f0909b0bfa12ac22a806d0c16001c05b812905f20c8c37340078aa600042f080550a3a155c84d85fd0a2a12ac22a806d004e178c22682d10a02101401686eb037e001c38e813d0c7e025a05bc0010956115403684db016e1c74098813d98ca07f461e413183f2083c620412997a207e45e540b7990a07e462f4007800e34346428635012d001e2e180b70cce025c30786350fca335462c80071e9200fc7dc40b798da30f4644803f013b1a5c7dc8f690d4d025e3338b3303f214cc624406d80aa009c000909b089a178428084050aa60e342a68557027a01b42378d0119a233c4094822f1746025c38e83230312341427a8be109b618d404e80b70bfa341c28a850302ea288a05bcc5518f20e5c1c682851a06198c1308ace813b12ac37686eb0051025e02a800100da11bc0138d01045e31e409e84ab0bc2101437686eb193a07d40148c5480db015409e8001089a26c404b84ab0aa60274074806c813b0e141c986af05fd025e000809d136101b67ab806080ab12ac000845500aa009c5bc8129045e2d1405b8b5a80ab009c05e80b118fa04a45c940278956000484d85e10aa606fc02a8141026201b45ba8b5b012e12843008026812f2d6c5ba8fab004d01b600085010c460e5c1c2814104b212ac036813d0002426c22684050aa60e4c2ab81bf09461944020806f012e017478d906102f20332036c06d027b00042318810826300042558039a13642fc01c40d98bfa3d9202ac0550956000484d80d90282169c09e84770261050600084ab08a904f62fa806c81b30154255860b01b204c600085e10aae26c422a8cd30e3a0c8c40440d98c1601542558001213610a423b40a3800202762f0854d0aae2e32036c4ab1ec9000600084ab0399009e0fc8b56801309e4839400180020734004802700da03fc668406d8baa42fc5b384710606028c66b4027801200040138cd10dca000464885d5000208340fd8c6d1892078c3998bb301322e62034cc910bf607ec6244027801242fc0138069193a07ec62a90bf16c209e40508bba80d3009c0e690bf001232ec01680d91a0a33c442784d70f3a3c24374869107f21c542c9814f0a75009e00481cd217e31e40fb80ab18a900260008009004e32b46588cc0804f00240e68027013a01a403686650cae1704000802d0a9a1ba42ab8b6719ae31b46668131192203641fc832d09e21c545fd840f0b2604f470a8bd680db0004036809d19ae3244098c20f03fa0522036c06d013b36bc856406d80d2) (ReplayFast.packedGroup 6 0x45ab8b5316fa2de4130865d04622a720ddc1bb0aae15342788001181e0cb41308ac6837b155c2a684f115560cb40ddc1ed04062d5a0c4c001187a304c0f88b5a8253000461a82311a1103663c68fdd0a31025e34b85cd2126201c30b872515ea18a40dd4069818e03241be8e9e80ab072411d40139a3a2c6c58e85251351000e0a48097037204a40098055080a102403489150292025c635857701b2000c48181bd0abe241c29085990faa3a940c440038006101c25590048253004c43a81b1025106263428e8b11e5015602a8128813b0abc3374055909a004e00980550292025c3a3832680330a741e88ea2802701540a480970006101c009840508120d5c11783d90eee006419f809d06f6103425981b10666223443e829d0c8a0f4431d882f106215843fe872b0e7a188c33685990c161834290887710f211d40c48efb02aa0652206c7110292025c0d88886845f0d5c0a4822e86af1d1c02a41d187aa0742033c3570f8d00762bb88c68033015400185b300320f5c158821d064a2e5a00cc01d00260064033433f87ae0ac440d41d186ae089a02ac71103a2052404b809d012e015419f42f38f960bcc100820503da38f2179c2f303de38ba1f7c52102ad0e561e8883286f715dc2ba894486bf3a6401441d18e2207421aac3d7056a0fea1a0c3b71c110cfe25584b7117e24a449285770c5229a40688ef911a10cb60008c291836135c61b4131872e04c20fbcde11bd207dc69642f39c4a07cc72c4003800604a60a48096800706e4179832d000604a2199c1b110d90cb63888128864f06d40d88838864b0d7427f42f38cf604a215fd0471d2906262028ffe80d301a40c441d18b6e16b4202832505e504c6000825681b306e406c41298b6e16cc0e88655057e04a425b85b70b5a101409843258c6e418a094cef9025108be117809685e716dc2d68405200e18dc24542bf83a2052404b85b70b66195477c822f8362069c43341f5876e0fea0e8c1490313025c04ec09d03721c2c06cc1a71131027604e870b0372036204ec16d045d025e0fa890d012e220c04e87ad126616dc2d685bb0e222524707874711d61ac446281d10c6e1a9431481c91c4102760c482bf03ea243404b8883076e02746da42bf80261b7c02a892300ba400a0c4c1f5121a025c44187f71266158c1b2885b076e1c443858949129e067c45583d907f60a2c3a38571118a06241d7862909563aac31d82f2853f0f7c088822684931abc5a341f583ea23ac1f4829f207640dc3fb80e5049224ca14fc1b310b509be2b680e909f107d61f481f5206d08be3748d7883eb06cc42d81f501ce0afa0fac34f12661a942b1822f1d260dc40fa41bd880e10240de41d583920a7c6f4418d8c46123a04bc173045e16dc2d985ad003a004c2dd818d04de235c04b832503aa2ebc1b4835f01da3cb447c82991ed5075604b818d02e600740ea836901d9075604b818d11d60d7c47c82c506d20c9404b834304de235c0c688eb075208bc2d9801303aa0b8c1af8f2d11f2076c6e38203040a348c6e5861900c1075604b826f11ae063447585ad0ee61cb41af81d511f20c9c1e4821906f50c9e19383b5064a063447583a9045e0954039856702f50c9e192809704de06340b985ad03a2231446b88eb045e16cc00e80131e5a07241468ddf1b86076c076835d11f1025e13788d7031a0c9404b87110b5a074446288eb0b6e16cc2dd8baf0c6e0a4c31481c91be9025e1da83250336025a192c56704de235c0c688eb075208bc2db85b30b5a16ec2028325056e2ebc385894f0356066c42d88ab0eee24f4322882b0e823aa40bd86f5113e01cc3118fff12650c96462807504de235c10d828b0ace063447583a9045e05ec3a283218ec60be60e4823684df16b40c688eb0b6e16cc2dd826f0e220d7c5d784ff118a0bc60e482a31ba509be2d6818d03aa23e40c688eb068e0b140b9822f003a101438885671f423a4c49986a304de0da407684f684df16ec2d685b30b6e2ebc27f88c50c6e07243148e00831b0ecc2db85b30b5a16ec17889330aca0634388870b175e253c0cd88ab0eee24f413782f39df2235a137c19b11560ab41d8822f080a18ec1e88645105620bc3a08ea90ed205ec37a80730136188c137826d091e08640ed854d169a23e2178c2f10356216c1b18ebc85e3004c20286af1bfe13da117c013045e0174117885b05e6220c17880d3126615bc117885b019e06cc74f83b712190bc61798883045e216c02b88eb0fee0bc2179c22f03190bc6117885b1266034c47581450366051c48683651aa10afe20284091a8909c61f38ef084c737e46f381f71a6508be06782630b3a08bc81d4263910608bc0cd88aa845f033c20284091df6101c20481bd127a033c2d685bb1266158c117815f022223e413186a30d6209c44868bab05560f0413dc3a50f6d09c6385894f0d0a20ac754830d1c1e220a131c0cf045e057c08888f901ea101c20481bd127a131c2d985bb080a0924486870b129e1b442bd86850d7620b4394850f09b2136c7464249845e057c08888f907d22eac1e0903703ea383c475422f86d224341b088f907820d9c475834303eb0aac0e6c3ab1db2227a0dec58b20b90666163835707aa0cda0c6c1ab10b504c60989062831316dc2d68405090e1224126863682af3ccc2cc40d98292))))) (q (q (q (ReplayFast.packedGroup 6 0x106c27a90870db2214c28a83931f3e0ce4000838505fa11ec2cd8e1f02ee062405cc0b915be2b642938adc817302e462090a9195102e60f78c6106162fc2003c393006200ac34680970db20e3400486df1f3e0ce4000838505fa1bb42a9854d0dd2155c27880d915d62bd457b8adb079a030c31185d104fa02e428a800715e22b8c35d834b1951001e3898af3095a15dc00382b11575030e2ab854d09e200041c9838505fa030c05540d9865a03640c484d7194e07bc62f4189993207bc62840d9991a07bc62240c395ea18a4550848f00ca017c03e904d0086057a055c001194230c40f78c58812f00c4015868d001200041c2854d0726155c0558b5f16a62dc436c86df170a0bf45c082dd01b217ec061861b16f2174c2788b6309ae025a06cc00116a62d7c0f78b56815700c401580090d1a00040558c171852036422984471836214c60f40d98002154c1c6842103c607ec60740ab8d1a02ac2e9861b0bf6081c0f88c408157154c1c6820703e2036462081e3084100ae018802b0155055664a82dd19d5035e64682dd198502ae00480ab0dbe15342ab80d70ba613c40948c75190a07a45ad8c6909ae114c5754129800205545af820116a5035e00081290382062406b815516a506260e08cce8253000c37586ed212217e42df85fb0c2204a419f80ef199e0cfc1cb838d0bf60a14308822f02ab0004101820d182d04a61cb909101561b7c00086ed070a154c85381290172095424084a082530e5c1c6828500020e1412b815503d206f40dd812882ab2bbc54f82a30311036664c8c8d08a62d7a055c001070a0e4c035402b806200240008385072600ac035c6df05f900ae004803102aa010c36f854d0aae00ac2e9841b1e5213d2015c38d070a0fec36c86df01b21534374802b0e2a1a0434584868057155c2a684f1042200ac05581eb00d60fac64c41eb87d6329a055c3eb191901ae1c6838507f6135c57588e3087207ac1f58c90805715342a9859b0b2600046328c1318ea32146348151005601ac0f78439187a02ac63642118aae1534278838d070a0fec571832d042231d464284d718d108461c6838507f62b8446e85530aae07ac28a8ae50a46080464c41eb8a9a154c2cd8001072e0e141c68495092617e414385d104ae416a0aac009071a0e141fd85530a9a1ba436c81550e2a12e42cd40d98dbe03fc36c90870dbe0e342a983930aae0cec28c87ff02aa03642ab85530a320e4c1c6833b03d20e141fd8001042207ac6148bed181e203c1f587dd160108462ab85530a320e4c1c6833b19322fdc6208ca90626141c58782af160107ae2ab85530a320b7467c8c0918be345c1f583070a0e2c020f4c00118ca304c16e8c8482ab155c2a985190ffe19d434584a081ff000407f8c17186e0b7c5e340ff9eb20b741708bd281df174405c40d98bf632aa06bc20103da310205cc6810c6d00c60048031000230b464e820118f100c60008c2d00123274018820716e900c603280090062338c0008c2d193a0e142a9838d0a9a0e4c05c815505f62f84678859b05b6165c57685a503d6341c7cf8c5506720c2456f40b9801200c405c867d1c3e41ca05cc38d0aa6422c004803119c600046168c9d070a15341c980b9197633c42cd815f0b2e13bc17e8d0505ba12c457d40b9864e338a018c81119a200046168c9d070a15341c9855719e200c40aa82fb17c23a7c16d80b9197613cc21c84d915d502e65f08001185a0e5c1c2847b1a0211f45d1825b02ea08d44f0403199e233440008c2d193a0e142a9838d0726155c600851702be422c28284391f3e32ec19b8c5509de0c1c17e8d0505ba2b72004c0010aa615342ab86e5001200c461680b916ea0364668806501ae33c40ad8c010a2e1b841b38be10a0a341427a82e109b62bc206cc0310dca002407f80b98dd202e463c83f90d221c5467886db0b26341c0a7804b19a20284858404b8066111c40e403180620d5c018800901b20004102821116a500c6004804b01de30f40188b5b01b3035c118806503d20362118c045010d00c6105803081df07cc01840d98aa60e340ac908a8097002401881f300121b6c01886e50096154c2ab80ef18a208c485580d9199903be2a98557088a1174077823101b22d9a118c04500ca056404381e983d24282077cc4910222d5a025c553071a422c02580d704162d5a018c0010dd2304c1fc869118521c5436d859301de012c0188c0e81df0004222845d183e20445a94031800230e42a9838d0842422c06b8b53029e00c4077404b8aa60e34210908b009609e45cd40ef903a125460f400981de0024118800103fe082c60740ef81de08c4004800116ae07cc5a940ef81de154c1c6837a846303bc3728553071a08c45ba837b81ae422a118c6e50012000461681f118a903be37280ef19c633c422c90c10b4903be004837b00022dec220845701de20446664103982607cc61e40efa16e116c22e8cde801308c4372800901de19f408140ef98f20a046388c7508ae154c07784a280131b941188f6501de10147b2800916c1101663c8c7108ae31d2199c205066507a62a9855703d214643c6437b989a115c628435783f200041028c0e867f00041cb838504aa120c09842318dca08c4671833f017a2dd219fc001185a3e7c199c1ed18a90c9e2258cf08463000405f891e845f) (q (ReplayFast.packedGroup 6 0x80c0e081c305160254249837d076a0ef4773853684cf099c7bc890889270a2c31a9066812b0a5c101828b0e8e025424982ad11b1025629b809509cd14de1ca88ce8a67070c0e286e907b60e6a101c28b0036144a0f6c1c1037e07dc0f682031a6d13be277801a85cf0d1416282e68a3f40e40dc879a85eb0bd40d881a710c514662bb801889d713ac46e834b11b5145e0e081bf1aee35ec0f78d848a270aac15088ba8a0f141c44a81b9114d141e0d381a5121113ee43588850c762222278c361187d13767ea8e9489270ac41eb84ff020613ba245cd0f16c90fd60e081c506c2134a1cac1af029206e443f43578372239a133c1b304cd0cce1628fbe84cf06e442b42638ac2320a0a2c16d028909861338df683f315dc37f41f1843618ec18741458dd20f9c76e401b803605141be81c1038a06fc1b282fd0dbe0bca0d6c56120e9051600d83d707b60f642dc85b50b5e1c443818637028a223c45688af11220a4c2784145834e05120cec21b1e9905160a4801b07ae0f541ed83d90b7216d42d785bd1186252c45388f511a6239c0b4857f058a0eac3888395175d049e0ed83148187130c5b4401b8186006c081c6e50071030e00d838507f500e60e081bf0072040c63c4039838206fc1ab8333185900961b283fa8037006c1fa81c3038a00941cd401b80360fec1db80390e2206fc0e082f30c4616d42d780170c3611bc238807f091502b60568d2a803700e40e081c3038a06fc00d81270735006e1fa83b7076607040e281bf05e60524388870b0db20ce400d816301ea030c45b88691172230c465819d068e0b144478f770eee2302061c1c1037e18a447688fb03920d1c0fb401b803603b4061814509250536131814d1c6607c46a640c390d2230c0d6883e81671b6419c40ad83f6377a053cd4303e2389201cc0231dba0edc00b807f038206fc0538039015a363c6fa8e31016a026c7368dbd016607cc73940b388e2387a01ccedd076e005c03f85b90b5e18dc05980b50976346400b807f1ada16e42d7863700721dfc0df80050382030c7154039837e00140e08e2b0b7216d42d785bd04c207e401c4261838238ac0df800503860a140fcc671018707cc73540b3897606fc6bb8edd076e0ecc2dc85b50b5e07040e1801b0b7a35b468c80b3050a00e40618d87091215b407986b11ae6364426e82e111c502ce0e08d7b037e35dc33881f31b19029e0118edd076e052400b807f0b7216bc05980bf014e18dc25d82610ce2365c0e081f91afd098605f81c1016635fc0e1828504c2366a053c0a7017e02cc6cc8d71093607040598d8303860a146ce826184c2234c0d8886a89f318a446140258022005c0b5807f004913be0e181c5076a419c6a7839a829b080c0f68d40828b05140a3814f02a234920a2c14d1aa20514693414d829a050c6e844e789ce13bc44a44f18c7618a473b44ef835e218a0a0c141033613b6314888e828318a4434413d828204f2275c347069e23c2273c1a5033621c226cc1191fe112a600b8db500fd124e314885c89070a1c7f182048273161c213813888ef158c310444f88ee2c4422781b9160903262c883e70f3e03241034477889e2c1420281a514d90a3e1478f4a88eb13840678a6e889f113c3898b10889f113c0d38a6c889f23ec224844f162111261db856b1c2e112474f445b8b1e11567578cf30401113e1ec88fb036a08344d0444b89a2047428c4449a11210cc3f142d985b21bda221c42720e111061b3815e887b3be4816443780b6007a219c06f00051086757837d030d103e2808a830915103630f85ff01ad102634d84e70d61101e37483e70191101625c85a0872f131c2ba850c8007000c6e0437b80063fa219fc00317bd0cd60018e90865b000c623432780062e2a110c00304410c760019060860f000c5d642db80062e8213ec0031f21043e001810e82f3000c0bc4257800618ba0f0c00303c108c6001864a845f000c7914211800618fa107c00319c108360018c6e8417000c63d420980062ffa103c003182908160018bce8403000c39041eb80060c720f1c0030c8106f60018a7c8377000c7f0418980063bf20aac0030c590126001804881ff000c7b340d7800616fa00fc003003d030e0238463066a079428e40b986b61f1a04bcec3134606ac5074063898e00c62b18db28013378c19d8f1c800f00c404b80070012018c2a9838d041208141058c6516be011403280d108423aec78f40638002305c2a9838d0172304c84580d10842084c13c8b5300c63aec5b940b98002083c60b40318012001c04b8031000202e422e803100023e7c1048b5280633e7c01840b9841230a204bc0070012009a018cc9908ba2d7a013c0010062009c60b4031800208240fe8c0e805702d40024027841207cc62040078012154c1c68557006200ac34680970dbe1b647cf800701fe421c28c87ff0172030c8458189087e10e406b802702a9062664c82dd19f1030e66c82dd192102e60008553071a30a460f908b087e10e40028c1b004f11ec0134007801200c4015868d012e1b7c36c8f9f00020e4c1c282fd0aa615342ab80070ba6214c20d851509ea421c06180270172036670f8176804f009c0008397070a0e3423e8e1f04b62dfa05cc1890aa60e342ab851507260ce42a6859b0171030e2a9838d0a9a1a3436f85570ba6) (ReplayFast.packedGroup 6 0x3e428642278b163ae2110c58d0c8d0846163835b1e22027c113420f8b622732106c3c903b60a5c13442098ade05ac2648f9b000e1c7a103c40108061882102c4150ada31ac0618489099a132c024807903da184c23c42018c32130c23c41f794c6069c58140698b0a065479d40038b1e15c406b8069071a0e1479d80031d3d01a60b580690ab50046008845a83df004421941ed802210da0f5c0110819032600880c883c7004422a41e180221122001c01100050716008837a8387004419f41c180220cd20dfc011044106f6008831c8377004416d4195802209f2087c011021d05e600881788313004412b4155802207820a6c01104610516008822e8283004410841298022083a081c011041903be008820881af004410340b380220812056c011040102ae00881ea814f00440f1409f802206f204ac011037501860088188809300440aa40398022012200fc01101ad006e008801e802f0a6c0d78958802306fc00881c1013e005c00d809500ba051200dc039002e027c0e08011038a006c19c809500c2099c277805d0251006e00b8149012a018400d826707be0cc200dc09f0292005c00d83d900d71d1c7b94061813e07040df82f30dbe00e400b8011014e395c6f48e251cbe01842378469210210d472881ef04be00fc7d78fb88073027c0e081bf006f1b641794017812a027c0e081bf00720bcc008806b0dbe005c0538de91c4a39743bf8e1b00be07bc72884351cae00fc26b825f0f323d247dc86d91cbd005e01b837d002e0fa404f81c1037e00e417981c5016501ae01b80170772040a01bc09f038206fc01c82f30dbe005c0a4806b07d200441ab80ab006e027c0e081bf014e053416e8095015901ae04f81c1037e00e417981c500d5005e04f81c1037e00e417981c5002e0504077837d077a0eec45d851311ba07246f480b3816613aa077c017007207140ca8ff9013e07040df803905e6005c0a081951176144c2dc80ef03861a2c0b588dd0dbe07a40e48edd1bd2377c27581fb07ea13641ee8d2b1e8605da0e1c09f038206fc17981c5121e1b7c31482fd1cb637d473c82dd11b9065600b8141013e07040df803905e6070c833819504a9050604f87470035005e01c8017013e05041da87131da60bd20cac68104a605240554017813e005c00d88bb00fe21c415080750a2d00e61b38038820707b41ca40398206025401c4103813e040c0fb40398dca00e446e86e1032a027c0e081bf1a9213b40ac83f105c21b6c1b08ddf1baa37ec18988f087e3027c0e081bf1bf238cc0f98e7483ef027c1f884ee832b027c0e081bf02b6051201cc09f038206fc01c81458dca352201cc39502b605643728149097a1c1c04f803907d200442838357073e13ec0a284a906fa06540dc81f6828b056c1a1809f077a051474f9067077e15743118f0c89f706040c1837d09f3152479d44bd87d212f438a44ed813e07040df8dc31b8e07cc6e6426784ce13b447841ef813e07040df8ded1c5207bc72944ed869a212225ecfb30a0d10963718df886a70f446c5433186620d4c453833120ae068442b4353a0ae20ea198c89520ae2422133c34b06a621120a2c16b077a3b7204fc09f0e220512126c5611d32227a0fbc94b12120f1c28f82670a0e07b41fa83e309d623d477883ed1d4224e20a2c1450a0e147c3a39068828b1c3c04fc09f028a243c0dc8149128d051604f81450e26251a0a2c1b1036a069c442885d115a05ac1db87770f5a0f6449f89351dba1484263854d18423b14067803111d902ae38a81450a0d027e0558747013e05060a4851e81570b0404fc3f7013e0aec04f83f302823b742a98533000e15342dc85b50caa07041fc802703ee0934055865b0aa6153425b84a1090e214c671424d838206fc12684b70912128442984631a51050604f814107e60fe40b6889106621c2c457409f828216e42d782b10c6e10940b684ed013d10962d785b9056218dc0a083f303823b741fc80ab0c523be4447414187e616e42d7818b084a0ac431b871302823b740c585b90b6a16bc2de81a7033e0bd427c8bb110ae07b42d381c911cd05060b58141013d10960c583f30b7216d42d785bd1b7e12f40d384250e1a16e42da8655010a066c2d28edd02d613ec5df45a58a9a3cfc0034425810a16f42d785b9031616d46df84250a663b7432a894b0c762f0225ec4bd034e234a25ec5b90b6a1c3432a819b10d605ac76e8553000e12f425343318b7216d40e081bf0df2195431d81f71dba328c62d81ef186507de2d28ca503de31720f6c3bb01ca12a46d340a7838206fc0fb81ed014d0cae198832b0735028e0518f3a8b67132c78945b1913e27522d6c0cf02f507861ad81e083db0a2c0f640c38ada030a1cbc521072d101e2c884068b030d2480a428185021602094c129199d155e149855689b30d8426c444b8b16112a033c3d500cd090e2bf82428b57113c5054131870a04c22d3c001186116960008c348b47000460b42358002304a115c23504550dc66798bc485870dc416145a1852640622cdc3c917dd07861ee81e0866b0eec19a45818c021602110c2110441160e13c8f2a8ad30ec475f456587c637121b5c36b2019155e1d78c268a870d9c758420b838a082a29bc4c90885139e2c38ff6892708745aa424998e614041244203859a042c7c54095852e))) (q (q (ReplayFast.packedGroup 6 0x6d40dc8855120a1eb4707836f125a239406786a509c9097e779825e8853163c0018eae881310a402443759142148444e4257920a1484480411d823a05ac12b8185070a079212bc11d01f2102429583750eee044c77883bf04ae10ac21381b911f910ae2bb851b0d661bf44158ea9113e06e446f440780de315c00d43758a56383c2bb85610806100422483750856227c40c869902d2101a224c4030802238444d889f02d23c9a1bac5770ac20ff420184010856227c3528819103e3a9434c87b506ea139437e80cf0d6640bc610442b834e224a204c11d08921ddc0d3889c823b06d408e438d8dfe18e466542218b161fdc264856f02d608847568e9f09e61aac1c284088443162c26480e30386247404a801b0856089a0e1c58b099215bc0b58eaf071a156a0d4c6c108e6105c0a0413584360d4a08ec4750b1606e442583d901e23cec2b88ef303de3082001c08b000503e607c81a9026a070c0da8221023a11d60d3883c823b08842c581b9023a212a110c1a708ea1ddc778837d030a06e448082211c1e237a23ac1b9112e1eb444e82211c1e224a22dc1b71201097e0dc89048387070c0da88548387069c4508e0f11ca088419f892c826b06a407c81491276097c42c813512160694454814912163bc41f188d505360df40c28931024623dc764825711d104d60a481a9038603e449d814904be21643bb88a90afe05a43d68e0f0269097e0a481b31216097c21bc58b023b03c41ec8f3b023a035a1ffc1ef1e75070e0d480f90292070c19c83ff0e16242a1ffc3ff0e1624121ffc70b07fe1c1c48843ff8e161584201840107fe225c0b485790d322064014874711790ffe38581b504e2212a1fac08102710ce60a481b9034a06cc49d88a904e2216212bc11301ca11020e1c0f9128606a40e18149129a095c131c1b91225095e3d68861029210da0e1c571029225342b083fd080624dc0e186a511de098c4898257103e1ed423a42578e22095c4a842639c1e0ce2070c4d1023a038440541c3926e05244a6856107fa100c26f87b5103e098c48981a711621ddc60c81c284af05244a680290e8e23320d4c3ff10e603e443d81491102069c0da825710c903e60d4845b10e603e4385888a81f306a423c886501f20fd4745886e88f306a40a481a71101116e0d483ff829206e444043f58af6100c1ff83f488ab01bc00d444983722402219c70b11610dbe0bc8448826b0524498813511d106a607c81a9034e0dbc3d681a9067e101e0dc889686df06a41b78407113a06e41e68900880f06a41b78e0f0372088446f8893079b0f64081436f834e06a60a481a906de22a40b483cd126204d41f8ce0f11d10f360a483978f5a0de60d2890a86df052470788e9044224c419fc0e7030a177419ac37f00f22c540bc801b06fa0cb662b8190845f0f8c05981908443158c19f41a98ae205242bd857d129a22a43cf840701ad04d61fe84030802158c352822e81f3052407c8859106e15840a488590aea13f420183ff03521acc827822110c2100420187bb0c4205a441e83e70b220de41b783750f821d5c754843319e60cb4428813507e10cb637986a301ea1acc19f88430d92211c5bb831906860cb2110c14910b206a435983348353052442c83ff080606a482787bb0aea100467d8620835313f41cb88610352211c1e680f502560f9c11043cd829221642ba840307fe10cc28680fd079906a61cb8861029221641f0822108aa20f40d4870b1095115607a8fb310c110ce20184010f7618840b483cd9f6620f2110c14910b215d420183ff0a1a1ca43ec8599044212cc42f4397829221641fe840307fe1aec42383cd10a20cfc42183bb06b610cc07a83970f761ecc27084df019e1a8c7974433858e052442c833b03a20f7c425840d835220f21e6c3cd07e3212c0a481b910b10f360a488590d8a210c1d58575080610041ea83cd107a05a41e9869507e220c441187d50dfe1bd42cc87110cb6217a1e6c3b700210cd62ba840307fe413c19a872906ea3d8209dc13b1e2503e60da80f884fb164409a413b899a035a07cc0f90292220449881490276097e0cf88a8841b15ec1e686bb01f6094c1a482c50ef9078e1db83d90021050e10d820c8277163c0a4840d026b0edc1ec81e281f3052407c8433026a220445485710292158c0b5857b07fa100c1ff81b3121630841ec80cf09c21ec43dc83f10a1a03d43ed8f3b19922d042a8849c826b10cc1fe8135196610cc09a84d509fa0ffc0a18cc904fa04ec5b64143886604d41ff84550277157c1fe840307fe04ec0a1825f072d1156664846316d909f6023906b0a3904d62af857b07fa100c1f8827d0f6204d2224c3d909f2308221bc1b5129910ce0a481b5129a1c2c0a4840d8366242a09ac13509c10fd61e686bb0a161ca47b043f1880610042bd8698866b100c1ff833484fb100c1ff827c872b1e7c24f8d5286f71c7c0b8816f0036045c2178eb886af0f9c081433f87fa100c44f86a51ea90ce60d98860866b081c45143318afe1a6218ec0db021d0bd620184010af639fc34242f383de3a7a170c42720e2324c16dc4d101ad09f610387bb0a19099e37a8623174d097e3dd87b309c1095e3bb883681f315f40b484030802149423b80f884a7100c1ff86bb0a2103e63dd80f8846320ac63f422f9cf6151a07cc40307fe) (ReplayFast.packedGroup 6 0xc840d381b108523be44eb442987fe0fa40d38321065a0edc2148245151e0de451e80290c5220843b18ef31c1e01cc02a8a5a88530ffc1f48ef906411036117855101b620521ffc39707fe10340d28a8c881b0ffc1cb832d035e081c51543ff83720e5a1bcc36909fd0c861cb832107fe28ac0cd83791519100e1d684019f2e1d6a1ffcad106f22a343a38ab1043602143858b3d0afe1c4459d83fd8c760d4a190c1a703620c8419683cd13ad0c860d3874706410fc608e8ef286430cb43d683f1149a28f454283af04363bcc707807314b6227c190882087e30edc1968e191da50e5e1968b1d034e06c4539820714250dee03b854b021e05e40664355876e09161b48354816f0ac405b42078b1e15c400187e1040e1082108c3b902da0b1c08883df1fb230ec0de821084830904122839a86f30f64081832d854e0de419681af034a2594202897a86f306cc196401180223f1219ac21f032901a61de8068865b0cb41538713134d0cb619a832c86eb086c148823c86df1aa4356814082630f8c0b68635077208741598633172a04c40538bf309050cb619681ab14250cb619a832c86730ebc5ae43358e260a9a198cdad099a03ba196c32d033e29ca196c405054d080620a8200854f0cb44de82a703662c72196c2a7036a06e44d3431b8566124a18bc0b31fdd0bd61628316854f0bd415383d9085226f40d58a2a85eb0bd477c82a685eb1c2c0da898d138215dc38889bf096600640d8862912ca1d1c4c242e787a2411216dccff02890a9e15389bd033e2a32153c1a7036a25ea10ac739042909f60678b4284c70b1c811425f9d8e3c7402787da84af3fbc00d42538c1a0342034ce1707be01a403787ce844f0d940fa420d9d8a369c072854b00ee05e427c8387019a043a103c07902f107be35186e68387038c7f541bb856205f61b28f4481f31c8c3b283c1052a076c6454011802206c407c41678446065207cc14901f200442b381490022059c0e182070f7606ec42c81ef1276066c454814902fa25341ec858f1e763aec07a825311ed07be0a48011037621643bb819b1151070e0a4817d129a15fc454857b12761ddc42c81bb835600420bec1490e1603e648581af002103262b6837a815b109c25b8cbc80230524064888101f2100c2008011126202b445481690ac605f449d85230a4a15f449088590d3220640dd894d05ea227c47b88e906c20b1c1dd80e51b4e057c0b28f21021601dc0f641bb8292032405688a90e160de20bec149019202b4454817d10b2070c0dd894c838703240a480f9002224c40be88590a5e248405688a902d2100c200857f07a611dc41584b7071905f60a480c9002224c42b180ad115222040e1894d02fa206444f83f083870524064870b121613f419c41bb8e160684485417f8b0e10b4851851b1f9241ba0bec1690806100419840d38b1605ac09c82db0ab502b60a480c9110202b440980cf02920324069890b002224c4440856304ae23a4072825e81a703240a48881015a004449883d9212a3bac2a48eaf19e6033c2b181490192220412b88e9011606ea056c14901920044498888101f202b4067817f01a6242c2b180eb1276149442c8ec504ae23a2075c3d90b160ffc07840d38292032412f814901922204056817f019e004449883fd08063b14474858f1d7623dc2b186a509ca1cbc17340ad8292032400889311102158c2b880791d3e29bc1bf837d11d2095c069885902f233a4075401182920324440856f002202b44548c21121606cc0c18e9f066a2162075c079023a05e419640ad802203240a488810ade02b40d08149019222041cb8858815b3084485404d82fa070c0f780ad009a089a008c14901922204131817d01d623a4073885901c609f445480d700221e7c0e183df129a083449d427d8292032444080e7033e2162131c149019222042b782631dd6242a106c20d11ed098e0a480c91102039c12fc1b310b106de25b8ba6819306dc06481a710ca06e41e688728443122c18d41e3899204e47f581ef1e7906de06481b5106d068e217811d80f2006a064c0f9023a03240d181b703c614b43858936836f068c0db8861109621442908855081a16241f3812319e61c1c423885f07821d1c0a2884110860a9c1a281cc836f14b422d41a3836e068c0f1c70b10c1068e2988529034610cc13e81e2836f097c2988529036e068c47e89050442225a12fc1b91095078e4938221128503260dc85610802100c07c8595023a097c40c869902d2078c2b787ad030a098c44b83850191097e2b0825f0f5a0614073839d0de61a8c60681b9120a2d0c29388fc84bf06e40f1425787fa100c352889f1ea613920f1c1e304ae09c412f85790e16225a12fc2710ac2100c200870b1202225c3a38e0f02d222f446f8699075e1a9440c86f284af078c48989370ae23bcc2958c2100f2249c06d81ed06d23dbc00d41e384ae1c2c4a18521126d047607c811d03c50816261820483c7097c29085290372069c1b781e3112e0dd43d6883c86df3bcc409890101ce212a0f1c25f0a52149c29081b906de21440f1884a86df01e42b8817906de246412b8c2106d2036c0f6816286df1eb40c280e711fa0df46728fea84bf15dc12f81b50372215448287ad1c1e24b444f88e484bf15841fe84030802206440f86990f6a05a4450825f00f2)) (q (ReplayFast.packedGroup 6 0x6c44fc41a3803a06e40d1829f05b7163c0018eda854f0f640fa42818b1e2d84140849c853f06d428641a3836a264a00ec1a306ae007214cc4b30a420d7a106c2990b11068e00e870b003a0f9c3748f6d077631da00ec1b9003a06c41e681a281d30d8c1ec80e90d5e155475e8b4319e6017a0d6c71107b20aec76f41a380a228640d180f1142636c41088a030d0a20b439486bb0b1e10c450884c70a42156482780f5083a3cec24e836f0419068e2bb836713ca277c10d81a3140612f450986850d7620ac4168ea90e5206b43518103041b12f45098367070e0df42a18a110ab203d417f80dd0311068e1e882c71fb20a7c26980810d66076437e8eb304d1014610583bb06ce08347fc401d836206e400e81b512be26b40d180511355068e2948747130501460a2800f0b1e12ec0c4800300a103ae2c581a2803b06d407582a7003a03c44ab82db0a5318a4254401d848a007416dc71112d100762b08577095218ec00e84b3053a188c41788310e561cf433685990c1a14844b081b712c503ae1d9859312d61c443fb8561138e12cc16d80eb0aea14a42cc42db8fae3aa4014874713110a9e1ec82da81d70a9c2b88c2101d6061a0f1c1e5000e12dc0f185368a5314a429089ba8b9712ec0f284cd0b93190c27d81410092106476a45c787be0b1c1ac8cb88b8700742d586851459170631c8352843f087c78744f58ac21484293896304ce2582245c34b078d10c625d858f06ce05b40748c73189e1abc2b684f509f63074000848b02761f4421881be83d718e405641a38976035c0d18b2d094618c40f545bf87c218e47ca41a38ae2162c06b83910346128a2dec99f138a1aec4de431f8afe03f435d831e845b0b141d38791045a1db47f2422d8f1e1e443c18ea9045916be1d5901a85b320643b387830b1a3e54162863907c22c0a16ac10b20250b4e1d58ea905b108ae10d862904550636205818c84570b54169822b0b5d0b564e982d51f9a08e22ddc3f91c0116e60bb8d28819b0dfc06641ff83fe16e40fe82131a7d16e672681fb1ad107fe73e8d5503fe38fa2dbc1c9147d16d651f81c914b916ce3cb800481bf0b3406f8ee08b630d847e545af85262a021d0ce97105d0a3e1d0828e8b4f0d642d343c7878e1e5207cc0f906960a543c78f4a87c30f8480b45a7858e3fea2d2c0dd0035167e77188c68b2b0eac1d8895a8b131834336428f851e3f1a2a3c63b057d0a3e55f828e832b163c7578f3b011606522a2c34f039914ce1a5834f132114c634282448a5f01cc296c629005214967cb851e86d71514287435b851a3bfa19ac3b902da0f7c1ad82c71e5e0bf461d8c2f05da027c19a40678792019a111c2230a2d059e0b38b4c866b0cd42cf41d186ee0b8a093c36b203d019e1a68126809f0744033804f1f123c82291c3b72095147e15180548a3b06e44c145198542015228bc3dd1ebd144e0d381b512dd14462c98f7e8a1b06c44ad45078a56093227cc1a712d913ce0d8895684ab0ef412a42598cea096207cc34b01f1005e0d9801685ef13cc27c42ed85ee0bb227dc6eb0b650f16020805c87870f0c1e383c514a50ffe1ff8f38851f0e8414744f989f22b141548a9889f30a741488aa887133abc1c48f0e89e70abc14d82a5153913be36d851a89db13c46474255984601f412a44eb83622562221c10d08850b7616e8dce89c3395c73781fd1c590c8e2a4848e84b33e0c8484197832e3df428d425584aa0c8c12c85db04a904960ef81251fe1133666580068993120c07744bd82263f440de8440895312cc28c449d897612820d4c4bb0b0e109c30c81a90159124e03084f48917035c07f448382de3d8a07fc0ff00f6006a069c57101a511e6157829b14a111de2138fe687eb152c3d440ff81fe006a19bc6d30db60bfa176c00105d903fe07f8f0e841f0b3419b410d822e043203bc077003503c62c980f10e8e40b47b981b1034e1c444ed84b30e1627741b484ff13960074418873d10563aa42bb8561041e10ac4ea8f3907ea0342215c4c90ada153a1fac70b13ba1c444ed836909fe272c27889cf03b60fd4215420f841e27341d586f30d463e9c00380c98b0e0322086c10d003511d608680db02bd116e00d81ed1edd1126259824c86670d2419940f18e8e03c2214cef1070e3f44089808b021e0c7452440f19df203c2170cef1070e044c58a818881e3048c0788f6d1fa23b1c0dc81b113da06c40dc8f6d1fa202041388a190246280c0ed842b142e044c1708de5085212bc37086db06ce146c6b589f9092a28443528e4a85c312fc17044299c3e058a078c1230eee03c4385842888570a6431d902b003910a604081b1036a25744ac896b03b60a5c2bb871112d2231c31d902a87ff3ccc00e42d785ae407a196c5830511070e26681c286430d6c3d54245848a1c4c122870f085109161ff87110642091415682a1156509161ff8321065a0ed4215829715a209141568b3a88571d1c2158ef9086510ae3a38321052e10aa219c1a70362275a215c1b113e110a619082ab06420ab458f40a38212036c05142ef85de20b2187c63b04360c3c40c432182920ffc1f48321085210ac515819b1df22a32215c3ff07d20c8419683b7048a10a41ff83e906420cb43d68b310ac62cec1b484ff15620ebc31486f510421d8c7078af91f5a0152214c3ff07d2) (ReplayFast.packedGroup 6 0x297c5308577053d0cc6198833f8e2200b2198c02d01861c2c18bc0d120fe0a7c2bc853685c3069c0d889cc840b14ac06841f786d2058a0eac3a703920b820e8cff31a91031e0e88236814f0f0476040558996106405384bb066100b6061802d0372069c51b402d834e075406381b9018601545388399040a29cc0688575095e00b202ac0c30372013c0ea80c714aa15c425d903d0d4a227c40f88210e6a1d8c1d384bb0ae2164c78281c9000a02d4257835b00aa1d4c0688a470c460d1c1c884870c9a07dc03c8417013e03a2170c3471fc9018e0318244805b030c0dc804f14aa031c0ea8f05039e072400284c301a2141c53885dd08fa22cc539852700590b06409878501b6006a063c1a7037207542b8816b018629dc15484b30ac206b431c82c1148e14a4200837300e6163425685dd1026061c063837d0e0a1b1c34e42c1818606e453b802910421d8c25982a90ac206b431c8629009e29540ea82e10ae2204c0c380db06fa0e0407782c1050d0b86039851e83ab030c4e841978c1a10aa06fc10b01bd05861b0811502c105e60688623036d05561a781d481d30d8481f83dd05aa006a061c357032e030c17082448187030c19f8196818706c4061817903721c444f240c381861c440bc40c382f203a40d884af0956065c0dc816d141e163c27d85c90942102406140e9809e0c5c0aa83a70362065c0bc81b91d16158407483130a4e20ac6f28ea90986099a18bc1b10a2d05e60cb859302f21eb438a4179836205e42ba831707b2163c77c8e8b1d5e28344f185ab13d602041b5c2a905fd0c5e0bc81550b1e3be475d89eb13c614a42d54179836205e2173cf3b03221544047808900c205747f5805e82f30f342698154820f0d1c08340cd873e0b9a051c0a302120c5c0bc40a387c608bc79d80db014615440664197840e065a1afcebb02221032189ca190d0a280a173c345078d065e2b081b1032d07e6259835e832f0d5c027819713f6279c51484bd0eee288c0fc8a2705ce165c2938a1b09863a9a173c9e70eee288c1ec8577009e27ec2c78ef91d163cec4f78a0701ea1a1435d882b105a0b9c394836a83f314a477c89ee832f065c3bb82570e2207e212bc521048907e60cb8777048a3a2c2ba81970eee3be400e81f9113e206475285c30d0a27aa0fcc44907fd065e0aa8513048a065c0fc852b035237920fccef1077e044c7e8804f0a2e15dc44f86a5049a206440f84ab1d4a1ed437e86b31f32112c1fa84c509be138c20580cf080e12220cbc513048a3bc41df811318863f440918155057a0bdc048825710323a940fc8639032e02b42958de4832f10cc0cb90531c5a376c72b83130db639c2289c1551d16144a28bc1b913f1144e219868510563aa477c889f0039134e342882b1d52095e0dc825713c9018e2908062833b227c1e482c5033909fe290824c809f1584168804f04fe0dbc77c905084ff383c13f44bd836206e450840e98aea03a4219427f809e0b4413f89d0886706e46984373837229e20aac1b103722862027c2d102aa0dbc77c804e85df0bbc342404f85a205541b783d70766069c2c984d31e6e05ac1b2870b0e223d1425e8f7f05160ebc314802910322084752876306e609143428433009e0b1c36985131e3110ce0da897286e700a4410876310323a9479b8ef300e61d6c1b981f90c721fdc168836f0382024c7e7415585a209fc0aa43ff836228ca0aace0f02a906b61d78f8e82ab1c440d3870b0a6e151c168907d005220647528155035a231c1ff4155834e151c83e802910323a94314870b075e0d8c1d983d71e8a0924145802302aa145c2cb842b1d56183431c80d1015a10cc2908a8b0d0a299a28bd07d0052208c39e8537096616620aac2c705d63edc0aa8bb91792145a2a3c1b1139114de2bb83fe84ff3be400e42578052285a111c1710445013e16383b3009d07062b88c19038104e609c827f0159077e13c81df04ad13262c384c88a2f0b1c28b851380020bf2286cfb702a90dbe1b782a7003a41440d3870b036a260479b87f712f2158429081570e2225fa0abc5750966055c32244ad8dd216342ad436f86de09121ffc1b113b90dbe0d3836e871712ec2c3849d071610b4024c04907210dbe1b782a7003a0ffc286442b8e4e00a21ffc70b1c1e10ac388907d095a03440d883fe895b03c409c80ad010218e40d889dd139215dc148813487ff12b44ee89d50aee0ffa286c36f054e0074388859301e23dcc7bf84d309d73bcc039840089a706d44b6440184360a4c2008028897b06d44c043998b0e172c1cc80c8886328ec2958a3886df00741b743ef8c520ebc2a3436fa0a2383c4e842ff8c7604d2153c01d035a069c52241ad835a00747078210853f158401484ad1d310906762854d01ca05ac1b183b307aa0b1c1a082411bf908460d381b1139506b600e8512801300240cc40e982ae1a1200ec01d03720a7c07483cd157103a615381b10e221c2c3bb82450aea383c4fb89f5096615840d6821113d603a434283ef13dd0a9e70781b113d90a7e14f801d036a0b6c275429f803a06e40d1c1b5131500760d182a7037200741e68747053d0a9e15381b9003a0bfc385829e85ff081c0d142cf8d3e0b3a153c1a305fe00741b782a703622784500852913fd0a9e1b482bb054d0dbe38882ff803a06e40d18207053f)))) (q (q (ReplayFast.packedGroup 6 0x3c610380f080ef00e4081870b1d161c4403b82410b4d01de00e87ad14ba2bf45798afb0ac60fbc03b41039d1603c601c8e0f003a410a03bc7471545010e00e90408073081c07884c1003a040c0738077149e00e414d80f10e0e2a540668a6b06c2037c02185dc820701dc05f803881e301dc01c80f10292007407383e907562f8c5278a9305363c042ee8a3f057a01cc10d86291fa60a3c16f8bcd045503c603b8039017e1c241e180f1149611e42a240f1807201dc05f870904ae1e3c3c88ea51d52227c5458645151102fe00e8be3150e293c352856305360d3c13d404382ca057c021811c80ef069401cc039098201da01cc0770e2200e2027c1d50ed60c6201cc01d00ee29d456181690afa02141e7870716461d1c5538291043603c458183610072177458d84c70ae2204c0c380cf06fe0df402785630d4a1ecc169818d09c900e600e807714ea007403c857100e62b0c042870716461d1c553829101e22c0c1b0821b079e15f41d5803901b6047408a80bf10561d9c13481d918fe0cf205fc7bf05f100e610d83cf02d23a7c1bf837d0072013e3a587671eb6063a01cc0bf009e368c01c815e81e30f3c0b483ab01fa0b1435d8b5114ae1d2c3a7874d0bda1da43bc82650b3502fe10d83ab0f7e0b5a03bc149003a01dc53a8a4f15261eb43858a87152a227c2bd859e80ef007403b8ac30f5a1c2c5668ad5113e2064752868515820d043a382ba80ef00740b48085079e01dc3d68b210e2a0a747808aa7043618a42d7874b0ece16345a880be80ef00741e780850afa05a41d5874701861c2c1b48077113e20643a48ea516a203c458988c7162103c61ea8341051603c203bc01d00ee2ce2078c01d079e05a440c88250e923a943b2818f01ea0b0c3c5821b156a231c55b40c3803a0eac590871516360bdc553889f043618a42d782d8817f16fc5814077803a2cdc1b58aae809f1efc0934029810a0bfa00ec1b9036200a400e804f00ee3be479b4077836a1c44167896b0aee030c2ca89590ac225a44638529096620ac41884f31d521cf40788599048a149c27a84b712c1013e00e80291ed90076014801d00ee1c4477c81b50a22013c3a38ef30a5e040a027c04f03760a5203bc01d1df205e200ec01d00521c4416d81b51b761d1c03b401d82f200a40d1801d032206d43a381a70aee147405f80a904360d4c31c80031d9d00760bc801d032206d4014865704220c744d242118052069c2bb84d504fe09341228c971051069e16781b51359064601481a305321d1c0da80290a3a14a44d54179a0a200a60c882a70051055e198868480530f3401483790e22069c18989d504220b3c4ee802901e209142b0907f02ae12a429381788627084416781a713ba00a407882450ac214840ab871120fd06461538f9d0625023e1f181911e76022404785510a92124a189c2a70b2640b400e89ed059e286401480f1048a163c75d8a0306260cc635d882d0ef20a3214cc1a7036a0b3c4d6829914f101260b5864900910b7616e80048093161c6158093009107ae0f584a7062f06dc18b4049893a12ec2b884cd090610b42ad811d099e012218ec58f02da26ac0f581c31d9e0c5e003802c85eb12ec177c587099a40841c542cf859e1c2c1778f6c84ff15d413f42ef86ae0b3c38589d085d30a941578a40859f0b3c170c0030f3d0b3e3859051054f1d1c0144299801a00a2027c029009e0a560d38970820700a427c40778052069c4b684eb12fd003608180db063a0a5400680768207040c1c383bd03020dec74f42958b1e036c18e80d70711070e30c84c3040210540e18473008e047479e428d868e0bd2140c10d164e006a13ec28d03b6377a005cea90e820ec45b7817b0c4601cc00542638772150a12bc39f052a3dc211cc4d10885041e1628106843f1aec177420586b2098a0f5c4bb0b9107062b18fa4805b163c0164197a0fe3d3a053c39f014d05fe3fb81c08277312c14040cb854e2af2061c2d106dd02b606582ce80c701ec10f40318d9605fa016c16d027500a60148031005a030c3d681a70a8d00a60d3802d0e2200b4385802d00621eb4061907f005220843b18063074e18a40e482a304720ddc1b4881f0e6a02b40f5819701be08dc1028256846f07b475a801a840b030c01680310f5a018c10280730f0907ae1a38fe505c61a8c13e41978362273a056d07f05460c5c0688597032d018e02780c3005a00c43d682e08063030c0189077034e0cfc01880c3148212cc0168063009e28d41b4870b148615dc12684310a420a7c51e40638186151c018c1a7005a1c4401880c3009e296454484b3055210ac30681c914f6073c25b800480630cfc0d3802d03d600c406180ad0532227c4108763103e1cd440c8ea50d4a1c2c1db8a970aee08dc52883d10ae212dc74f838d019e018a11bc3a706d20edc1eb81f5051607242b88ef31d3e01cc06782e9046d0a6601881eb018600b43858369053e157c1228a9105310a7e23a81f99de601e422d40ad805a1c2c2af80c3009e297c53084b3055215dc0d681f90c7214840568a5a83d7069c0f54257a0fe06c44e5852913b907ae0f5870b005907ae06180310abe41fc29b84b3055207e40d681eb04ad0816296907e8063030c102802d0e220cc4016870b0186013c068829f095e09342a0803106b7033c2ce429f834e) (q (ReplayFast.packedGroup 6 0x1fdc1d78e0f1efe18a411d876310421bd42b182f9033e0bfa09ecef9056a0dec15881711de614040e3828b1ee6065c1bc82090c5204f40e9840f18a60c8c2ef84ab1b5e09bc0e18563070606b20b8c2b507660ac428081c707ae0a2c040827502e20bb40c08f73032e0de410482d90c520ebc7ff81c30ac61bd440c874908821c2c07a824301850de61bc819b0c5209021c4cef9032d0dfe104819b1df209021bcc19b06f209021bdc2b115050de603a902916dd031e3a287430ec61cd4063435386a60de41e680be86f306d40d5833086a70d4c3a3834086a708a470c4171812605c40b7801a85f70e4c00082fa85970a741488224850f1d1c79a40dd81ba0394388902d037a018c08742338352076c18941e185960d9c119414b913e070a0a0c46f083504be0a58352824f0a1c0938a5f028227fc0f08ae9025e06cc4cb412f850e049c52f812f13fe05060a081af15d104be0f0810c824f049c097401d803a16f2025c01d00950dce00e900a86df0074818436b803a321a128c01d04a10d7e00e8eca86ab007440e4353803a23221a7c01d12f90d1600e89868683007454d433f803a293a198c01d131d0cb600e8534864b007429c431d803a14ea18cc01d14110c5600e8b088627007458142ff803a2a1a17cc01d136d0bde00e8b1a85eb007459542eb803a28aa174c01d16750b7e00e88a485bb007453f42d9803a276216bc01d14d50b4e00e8a5c859f007453a42c3803a2a4a160c01d13510af600e8b16854f0074590429b803a2a8a14cc01d13290a5600e8af2851f00745734287803a2bea140c01d137909fe00e899e84f700744e24269803a270a132c01d12cd095e00e89b2849b00745524241803a28fa116c01d154d089600e8ab4842300745574209803a27a2103c01d1429075e00e8a3083ab007450f41cd803a27f20e1c01d144906e600e84b4836b00744f941b1803a2b4a0d4c01d1585069e00e8a2e8347007459b41a1803a2c420c8c01d1645063e00e8a94831b007459f4185803a2ada0bcc01d165d058600e8aec82ab0074564414d803a2ab2093c01d15f61c4c57481270342265a0a0c01d0e262bea097c19b13fd049e00e8afb021b15ac762803a803f1bac376801e81e3007456181af13e503a600e8a09035e2c0a073c01d2065037e00e8f7481b3007451881af1645030e00e8a95033628c205fc01d204d027600e8a8d152a191452740438dba37ea01dc00d048a010c0a4803a8087039c60681850bba03641bf8079017e0564524801b0dae011c28d403b803a1d1c01d8aa715ce15c4006824502d610a453a80430e0e037c591809d158615fc042821b0b820bd2021c01d02d2030c38a403b82920034122842900761b1c7dd82090085037e2b884e7012602342648393050100ee3a385710e2a12ec81e800d048a06a42c3816b00920bbc003803b1f0a120c26781410c2e173c08e842f0b66069402a40c39f762b0c1e78085018503660ae881300f2043205fc0e70bba11d40af8117023902ae6a18e5501623612051c01d154e0724573409d803a2e7202ac01d0b69013e00e82a1154d005600a82388087010c0d280be8077007458b81a514fd00e600e8bd8801b383c0a4801d001a00ec01c835515ce00ec0068ef9008500e600e803b001a2bec77c803915be010c57387ad06f21c2c5798aa315fa158c0bc86848073007401d800d1df2297457d83dd06c200e43d683790e162bcc5518afd0ac618a41d786f510323a9402786be807700ec388801d00aa003401d83d70f5a02741b4870b03ea0a2c05185711de6308403980cf014e0d1c3b081c10c522cda053c01d161a113c44f86290a49028e00e83ab154a2abc55b86a50ac6040a04ec00d06f200ea02ac00d00760f5c3d684fd064a0d041ae81cf0e160d7c02a81c90ae23bcc03c8c2101d2036c36c869d07e2077c11b82eb1a52001c70f80d9071e0a2424b8dd880ab00741ae832507ae1eb451f8ab7155e15f41e9889f10323a9437e804f8d6640fc16a83f08077007401d804f0756003402a80a3063602745358a3f068a0a941e38707152902760d2804e80ab007400680a3173e1d1c0d28a9305d229ac51f8345014e18a40e680550f262a1c351872b01ce2d0c53f84b10c1a027203bd00f062900ee00e8361001a0d7c02784fd00721c1c824831b034a28fc78285b7069e073454381cf02aa1a1c01d405587560fb413d853f0459013e00e800d00ee015400e80ab001a1d1c03b80a314ea007458183cb01fa0b14553870716461aec805804e8157007403b800d0156015635186a51636039c097805509ed02ae00e800d00ee0d7c53a8707164615ec055881906c20f741e98ea50dfa1acc16a903f023a0b02055c01d0e8e2a9c03b81c909fa3d0444f86231636073c01dc0df0386039c25d803b023a03640b04077803a1d1c55383ab001a1c54590862900722c0c16280a314ea01dc40c889f1e822c6c35180e7168604bc27b8b170aa2132c0eb84190962053479886db0156089423d82dc80ef0f2c0b483e509fa1d243c18b5104320204329858d065a0a1a01cc71516b200360a48039001a383c065400d803a00e403b80f10f5a1c2c0938e0f0e222b7c5798afd15f600342b18685154605e641583af0c52300a093c70b1c1e007456f8a5d15fa021452b863b0e222bea081ccef0de5) (ReplayFast.packedGroup 6 0x128a090c2970369043e087828f07460732087c39f0752081a078c0df01d203c415c81db1af63fcc78187711b12364c2848d748207070c0d782f681d7001c12240df8556013a06bc2d305b60732047c0eb011e0da406b408f811e1c2c06bc10f0586035c02880de811f023c174800d0e2a0f340cb408f811e001c081410f834a0a9a081c2c303620694153805507ae07d40cb408f8e2a001c0478e0f032d023e00382c302d2065c09383ab011e06843d6874703460674112408f811e03ae13481ab03663dfc0d382db054d023e7458197001a023c12240d78076037a069c3e305cd022e79a8ebb205901b62b8902d0a923cd475d831301d6081c06b856d05ee022c0398175016a01d411680d30c6a0a3c03681a903b612ec06e813b1b91022e1cb84c70a923aec18983b10aba152c25d8707032215ec34286bb020620ac41686a50e821ca4147817b09b6142c287841d01ea3b3482f808b021d0476105826281d715c409e902c81c73cd4138902c81af1c542b88f3506ae40b2069c2c50ada0bdc1a38fa0818f38146f94095853618a40934093874e031c0bd404d80c2025a003c04d012615c40308c970b1605b400384830ab6133c075404d812a024c16d8715072a024c16d87150d8e0884090844b009a162c28a854b023a060a04ac09305b61c5437480d2809b0184092804d0126162c04a80030325025680e8094809b024c2c580e301ae15bc02684208127048c04941398e16075a049c14300c205b40c0889f103e04e439a82c50666024c132418183c60be40d581c28287049403082990356073209ec0611e6904e618c81ab04fd049621b80e0823718a418786f481c3018479a80e1031204840bf41138fee3cd2048c05f1c3e10bc25140619fa2046c089816302be022c0878239037a024403084292099046e08986db116a0622079c6850c76209a077c6570e2a03bc16083e70b221e7c7d98cf301e6046c114865707c206ac103849b0ae204742e78ee5091903ce1f3859119e603bc16083130356081c07982f7066605fc14740f38b220f9c374816d0ade3c5c1b840ef81de036c1388245001a081c03a8beb06261e7c04082a90436050c4bb876681df3be40d440db8cae1c52064c5331332264a056c1db04fd029e38989aa804b0ecc0124093868e15a2046c149041101c66558e9d1f8501561a982b100aa00041a28071011a1eb414d82110d4a158c0068245011e09341a3835b1ddd023e26c85b108ee3e7a046c055056200041a283f9011a04f4111408d8412159c14d824d068e0b147d0821104460a6c12682c50756310c122808d038a0612046c1031eee1a8c07a808e80e30d4c158800100aa0d14707837e8003015415a83f9000204e40928071011a024c0e6819b1df20b4a049c62900460fdc1eb828b0392024c04d80b500ea001418c83470b4616ec6d5847f04ea0e6c0568498812718a428f87bf0ec61fec4108fed1e820eb411e81d50d460c6420a84f7019e1d82046c08d053209fc3148ef300e6024a046c28b0119024e1a381c905161d842dd80cf090a3082046c7ad1f5a003412282db0c52023413788210e563fb414f80d0811b029c1ad876080e3049409c805507f2023406d82db07ee0f5c14c834f0c523bcc0b480730a3e1c2c3ae876304f61d24752882100e20f4c2bf86fd1d2a227c359863905f206047c081de811b049409c8055011a09941788298811b1c2c092813907f20004158813d03fe04f406182b105160de40e6813d05b218a4011836f07ee0f5c145808d0232042c049807101de4044064407187a60a2c10c80710b5e08c2064c57f07a613743fe860b095616e2049c2730359023609e83d70516023404982d5067a0cec1c9816302be03cc7cf80c9049d024e35986cf0d7e058c41781770e5612ac25b82530cdd023613c808d0126080c00d413d9fb2408c16680b2824b04e402a82b507f209a4093813d03420e2406dc00d0ae2091461080db024a0fc209ec34707121eb42b881a31842033c0e0413980aa0ad41fc8001027209a41d78e0f034e065c03a8c43040a09140d0813d0e16063209ec5670d0a040c41586a30e8216b4180413987f2000409e813882e30b5c0cd8318827301fc3148c730e16008c0b881d3047a3be409c80c2847b0ebc37a83ad0ac6070a09cc28b10322084752872b0d0a091409c8fed01a104f602a83f9000205ac16d87f70e1605c4707827b069e0be413f83af0c5205fc2b1800f0dea0afc07788190c723a947e7853080ab3be41eb82b1056a00041fc83f70e16067c02b813305163dcc0c782c3048205ac31483af00aa05c43fb82d705fe0d342b1813d0dea20644108ea50ec61a1412285871de601cc11e821907360b2408e8139012610bc03284a30902355202ac1331ee6015c169805506a216ec696805d1de6010424088171b5509be09383390529093e25b8176847707340cd82d2844709040cd820883ff01540cd8209039207320e9c31903363be416b41ad865604642a9858283030a247e4833c82e30f5c1d982c70a1a0bf209ec3930dda32842eb82fc80ff3be47b9400187f20ac40e7837b076600040e382b505620a2c77c813d00e6093c39985a90bbe05c47b9819720da01fc1bc822304123f0c31483af03fe08ec83d8763174a20845de81c282e3071c0b88241033e383c1a2417180e6))) (q (q (ReplayFast.packedGroup 6 0x272075c1af14e103567328e69019e39ba069ce6301c6398205ec361012702f40758369025208b40498b7303520ae41b380a3039e09f2049c3690126383c21e409386d202f4094822d028205641a1803b051e028c10380750ace024c06a82f701a640b2094c369025204f415986db04961c5209ec36701d602f41b4828f035205643a3822900323ecc0c8800702ae0912094c22902820da405e815902b604a45b98233187a371c1b3803b051e081c00c80d505ee00b43f0412984520da405e815b027a0ee4094806d1d3d04f6114803b027905061b480bd04a2013c1508747027b3be400c412982b204f400c40eb817a0da418940bd87d202f407580e8817b383c05e40eb87d240b415583e902b23ecc06c8129019b03340754129835e0d9c0e64125886a183a08fc4350649046621a8410822b10d418e410b886a108a083c435083d040621a81b8803f114c00f40ff88a2007a02cc059003d03ce22c801e81cb111c00f40e3888a007a070c43f003d034621d801e819f10e400f40c788ba007a061c457003d017e16d805e817f1f4c063400f801e05fa053c0a7011d006600c902c817b0fa401d40b9870a0bea05bc5d3028102be1d7822a813f1c24003870b01c6027c38580ab807625d2050c5630ace070a04fc7090e16027c6db80e2813f1c2c384809f024a25d204fc7090e160394071409d942e066c53b409b9dbe3dca041c0ab0106346a04bc2ab055a0a5c5624083817a02bc6ca407b83ae0c6410f82ea80c7047c1ef800f0251013612083af04360a4c7d6804d0eb61c2c16b875d03e2063a02fc05f067e01541eb822680bf090402f82d705261fdc17f83af0ac6046c030c70b031d017e6eb8e1c809b0edc026821b00b70154825404d8c520aa41d78fad076e1d6c3b188210dea14f4825870b00aa1d7c0c7402780aa097470c401f803e01340a482bc803f1c4c02d8027003e06ac12b401f8e220344389805b004e1ddc02f801f011e018417a83ad10323a94342870b02f10186004814c80bf017c09180d080bf1c4c004814d06ba016c01382f50e221c2c0478179075a18a440c88211d4a1d8c322815500aa3d140b080750a31016e02d804d00be0af202dc2db01a10136068805b00c20fa404b804d00bf1014068405b81a201341f4805b080a025a02dc245001a06bc013404d87d203440d7804d004e003401d80e105e901360d98256808b0d3456b4027804e283c38981d4804f0fa4013804d01a1009e50e802714421c240ea402787d2025c0ea80d10b0a3aec00f83a506960fa404b81d501a2161475d801f05560f1a00fc01f15fe1c4c18a401f87d206cc0d7899b140a043418a401984463dcc004c3cd0011004677c80ca801708543bd40098e8e0024099823b06d21c4438584ff011e030c05f863b001605c41a3810703b609142768e411c76004406882590c1a38f2008c435084e0c9471b87c31e92107c2f486b91c7a1b64721400b8e22023c3a3836909fe02fc1da870b018618ec156800904760f5427882450af61914415882d105e1d043b68ea90e621da4395800b002219b433484b1016a188c06881b70032066c0a5401985b2388c17f4011811e02fc31d83d1055a18340fe80d104da09ac054809b010a0db400c82d9096e007a005c08f055a02fc11d800b0c1a034400880a90136021400c82d9096e0ea400fce23061a1bbc13382fe8023182c31d83fd04da08641b6837703b207cc01382e505c61a8c06786e702be0594085832f200207b2005c63b055a19b433484b1015202ec31180d107fa09b410b821903b2071c12d807b046e042c10740098e8e0f34388808f003e02dc3a38009079a02fc005817103b60a5c1b1863b008a00440b1404581ea045c122857b0d7604b41bb8a64802318ec1e4829700b6011c06884b10c1a083407987f9048a3a9477a851a801700241b18115033201140b140098e8e02dc1b183b50016004470485c70012015415b8119011e0914322801e80230f343a38011003f1c2c0614011803e1d1c05b81711e3a002c34282450f0e02dc3a380bf03b60f2414b836302661c44047863b1d3609b437d82df05b21d9c3b286b30d721adc75487f916de0c3431286270d46004437387c501fe182c7c3866d096202d41928d80803f02dc3a380bf02e23c7400f870b018618ec388808e803f1d1c05b80bf00160d8c099801f1dbe0adc047870b0e8e02dc05f80850102002c04e878701fd007e04180a10152076c1e4829707b60fcc0618e2b1a6a1bec6d7805f020238a421a835509c1002e3a380b706c60ed4415882f1d521da439587110e16023c00f8f1d00c60e1c1ec83f3017e05c4061829703b618ec04f826d0da60cdc05480851c66033c33582d90dde002a031c747016e007c78e8711011e1c2c417872b0ed20d8c1da8edf051601541af83cd02e2030c0ed863b04da09ac04080a9043219b4013806301fe05bc183409f82e2030c0ed863b04da02a4042866d05b2182c0f7830c803f1c4404787470e1620bc3958769016e0d8c1da83d51c12171c1458055018618ec00f80b903b22d843d7826d010202a404284a5041a12dc16e401f858e30bc36686c3013e007c5a4832680130b1c1ea8008827b0f8c79d822f0aa2417a096c3d107421c02093c31903b606d2001cf3512ea05fc00784bb0312001c001858f025a) (ReplayFast.packedGroup 6 0x20642ab8c630de1014e1b785af10563a6c09c40018e220024046805300020aea029c06f0e22023c004808d05460f5404d81cd0392014a037c3d503290136388824100aa023c026871100aa023c03e82d8806b0904168803480d30a4c08d405b863203dc16c4053839e001200ec01d0e2601ac1ec858f0e22016c79d401d803a15b438983450502014c2bd83af0e2201a402d86291f463dcc3fb8053068a3bac039875f00aa00da00ec713068a0be403782db069e1c4438980530df20d14034805b075e158c31486f507de206419880551d4a1afc359801d064200da037c71304ca0fa438880a700b601f419886731ee5016e389828100d201bc095834f0afa020c13285710e8e0edc775834500e60ebc31480430ebe016a041c19b069d01be389828107b23be42c783311d5e0204041804300d20b6c132807d068a0a74322863b105620bc7548769061a09b4351806e81070b6c132833101020a64041807300860a64034807d068a0ed414e857b0c8a0ff441582191d522dbc44f862305f2096c2b6844d091d020e03482db04ca0cc4021864510561d047548e2316de0be4311831680fb01d4025406f866a02b2034c08f0e26023c7c68f47080a25a2032c6f90087010c384805380a6010c1a781a50e160b02029c0430e120b843858f34808709ec02189ad00a626040d7840512d5014e02181a51359012e10d82930805010e389827a8083035406980d101fe399a01bc299068a00d60e782a303920012019c3df016608bc757855302cd005e07483a50915005601a80151df2094482d8069002e00dc0d58042802b0054145804b0066037c10e856512e900ce02080150516012c3878033043a159479f856b12a9012e128870f012d005600a803c808b132c0df4043852e262a020c04100860a1c06f404389721c3c0198097043a010c025828b008a15940208954808b095403e80828087010402283eb00860ab414b82a11356262c4c1831b02622552021c3eb00860ab41a6870f1609011615580c913320112025c04100c9010e01e836a808300f40208015821a00d4387801480831c4c01ec03d0e22008201fc09f0e2900f6156808e801b003412240399c1e00ea01bc29713d9008601a902d0556008401d4035806e1c3c01a4037806e3be404b40378e2600d677c8039006a002401b40398e223be412840378072023c14e81a8806b023c16582a9068100ce15582ad05422aa2017c1910d760c4a015c5a502be05741ac8092804301b4762401f9c463ba42b440158252027415781af13b5001600a8d2b004237a400282131be500160108de9002a34ac0198dd5005e37c409f86d91bf63094025830b1bda007c08f84650f8600147ef81fb020a377c06080b1014a014c6bb84551b51007e6f880151a5603cc072801f000a37b40208dea804300546958df10042031c3728df2804300cc6ea80151a5600d46f68df1027e00dc00a80351bda00cc6ea802102b23092010c0151a5600846e180351bda00cc6ea8df1027e047c3e18fdf007e04da010c0351bda005469580331baa37c409f803d1be6031c015845f1bd600842e28043184a047c3e28ef70231010e01e8df31be2005469580331baa04fc01a8ded018e00ac22f8deb022a1b5c6fc403f860a074201ec0351bda37c400a8d2b046a304401e80f3003e00146f585d308361244274403d806a37b400a8d2b006637546f8813f006f11846f58115084900d600a8d2b006637540178df1027e0394282804b023e37ec3e18f49021617a40ab4033802a34ac6f8803502a600cc6f44035802a34ac0378ded1be200dc6f9804b02b500ce00a8d2b00de37b40198df1007e37ac00f80371be6079c6ef85f30086042c3d380350079010e0378ded006e37cc6f88503008501be6f880151a5600fc6f5801f006e37cc2328154807f00546958df1007e03cc07280051bda010623e84951aee02646d4403f802a34ac01b8df308d6055201bc0151a5637c43058d49042609dc01a8de91bf63f740258dec806b00540a78d2a8057001400a80bb1a5500560158d77006e00d4002803f0f1201041e2824500de005400d402b806a00aa01ecf09023d00de01b8de9006a13f40bb813d078900de01a84fd02ee001401f80371bda11a4231849f1be637ac6fb80bf0b8a179409287e90d42040201bc3431be214146ea85031bf609dc01b4035807e37c4238846708da37cc6f68deb016e37a40978dc3007a141401a8dd4807b37c401f84711be602dc6f4846d1bd6119c6f685e903fa377c0978dc31f6a00d40998dd5023e00f40a640b7807e119c6f680b708e237cc2f4846d1bd637c412281070f463bdc3ac8dc3006a13ba05bc13d1be213f428280b71be2140c282814b1bf502de65a8dd4807f37c44088ded01c637cc01f86e51bd100fe6f888111bda038c6f980cf1bd6174c36c8dfb01c200144da8ddf0be600fc18480b703ba387c18182611b5102de6f888111bda038c6f980cf1bd61b646fd8503016e13543aa8f0902a20cb20adc6d91bf505667fa8d48829f053c6f841578dba37ca0aac0bb000905366f7810a822b135c4278eed0229052e1948dd482872dcc74e8f1c816b38e405a8d7c81d7050c17f814b12f2043407589d48297050c0d98a7082871c4c17f414187620ebc04640eb833603aa09ec149017904a60d2809d855a)) (q (ReplayFast.packedGroup 6 0x62c0124001801206cc0d7800300760002004c009035e0094028800080130014089801e800700241a7803100120d3c002802300ca09ec13f82c1001a0d141528003019a0a62006c00500120d3c00f863500550026032827b03160014004801d09763dcc2b8816b0afe062c002804919360cc417783450522021431c81348013062c4ba4005802e00441688013011e001400e800700120004026806b006d00260098082800b005c006801b011e00141f980550336384c00c4005801a05cc00b8009007a004416883cd039e0012006c01b002e0da401e801300020134006804f03ee11d477981f907e210bc28d80910db211f402040198012090401c804a800b0064002401b802e004416880210f5a006a010c01700220b44004803d039e009c00283cd0033005c004801105a207fa00bc017003200cc0d44019804a00641f3871480331c5412e80230ede164400b831300260b04010801105a20dcc81281db1c4a40d437086e51a1638cc6a48e2d00b2113408a8e268023005c0098011058200941ab8714802300440098029003a00d4198805507ae0064003809a806b00a40098035068a0044047807d0032000201ac01300520074003806a805300440048e0f0002066c014808f00fa09040138e4e80530d8c02a8e4f1e8a0cfa008c0170026023c147829900120a6c0148001047601f40084029802e0a3c00982990012025414d804d0f5a09bc41087630052032c1eb836903e900a6004829b075e00e41ba401780260fa438a803f0df2010c0068016802706ac000801300a6067c0d5800100260b6c01a824505ae018416d87bd0b0203ac3fb82d2802706ac00081b3011e009401483bd0026036a01ac00702663dcc0b9809f033e023c38a805700be00d202bc13300d5014e291804d8e261d1c013403581ae013401a404f8b0e003400e401b9de6167403c80c51ade006c08b800c807301cc03a8ef3000100c6003801c805705b42c784bb03d5008e0078022805303bc11640239d1601bc79a401f803e00940078f34803f00a401d80250206007c01d8022803f00ec00081af01ce03a41b982c500da007c0398075082608b2014c029000206bc018822d00ea01b479a803d0e0e0364012816d0056001c122857b005e00cc0d48233057203c410d858f027612ec0968c3d0ab618e47c98dac80570b1c1ac8fd90222171c7bd8089005500c60148f35004a0d9c01880dd0212057a019cef9004900c60148f35000200940d7800706ce0ee4036816d0b1e037405c81e10622156a014c00f004b0094055902c804b40b400cc00f1c1e1d1c4ba8027077615c40c38073001e383c4ba87470fee0064047805f033e0d1417c8629075e158c37a88210ec60dd40be8eb680331c444ba400f880a003c3a382db002a00e40d980650e2a006400180630289006616d8039068a073c14c81c90049004e16d806d0032061a007c2db0e8e00e4160804f001e0eec014400f85b61d1c027822d01de023c099805700621fdc0078003024600cc00982b91a8e01741e2823e80630b6c3a3804f0053028c0e78025a0d2001200cc2db0f3e3ecc03682f2802f06bc000c001040e3cd48168ef9036a0064087801717d63ecc3cf80290631005e00080250002008418281d70002081c003801705d5006600082071e6a40b477c80210b8e0e9418c834b006200640eb403180023cd48168ef90b8e0c6410383a5036a3ecc3cf802981ea020407c40258632008e2c7808a80330f1c04b40018e160094388808f0516008c0da81d700320004046821b000e163c1758edb0af602041fe400183ae0064011802900020c640048265024e0d34003807a8053009438883f3011e0a2c01181b500020c6407a870b03ae18ec00c87db1e7602042b9858b026a0bac04680fb0012099200cc0250e22023c1458023036a0b6400c857f0051009638580310686075c01181b500020c64388808f00a60b6474d882b1d4a016c0e6802500e200241a6826480b7000418c8023036a0f241a485a104ca0024046405380620d0c388808f03ae000418c8023036a0f241ec83fb004a0e741da81cd053a0234057853f00d100c601882d907b2009401181b500020c6412f8121024e38941b4826500ae342c80480ed1b8e051c716403183ae000418c8023036a0f2401883770e22023c74d863b105e1da40938ed0806300c40e6818b004606d402d80090e22014c046405b83163dca018c0310316075c0008319004606d43888365011e3a6c4168ea50ef201c4004826500b6019a038c37d070e02340a080928063062c7b9818b004606d40048edf011a073438880528047000418c825d07ae015403f8023103220943a48723013207341628ef906de0b641e5878b04321c2c0eb803104ca0d2402d8077048500c603f8001063202640e682c51df20dbc011882505b20f2c3c5821910323a943a4825d00aa0f5c2bf83690d0a1bfc1758639050a00c4038409984ba01540be407f875605040dd81cc8047008c046800900fd008e388808f0c521bc437a86a30a7a028412e805502fa000418c8ef905b20f2c0e682c504ba0154047862900460f5c7b982a906d21c2c1fd81e903ae0e040f282eb01fa1a1418f883103b21d447de8282812f001c1754001800201bc0e540538436023c149862905b20f3c029400180020992049c6290eba) (ReplayFast.packedGroup 3 0x5240028711000a007c0008003059e008c00a800f1e6a001c00483731df208cc00681431c4a002c15c400d8002000c1678005003e003c79a80bd0402000400182cf1df2008c0068ec7176a1f82006c00100b2000c167800f1e6a02f401180051df208cc0d480070626342c69e8d3b01861a4469c400b828638ec7128e3d0016016407f80e3018634dc71a8e371c72011c043400b988212fc05a8e39048e02a40168db8801304741244007800a000400182cf0e0e186402c860b001e3cd40118313002a01b400f80071df209140d48233005e0024147837300160a32004c6170c22153c02282488007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26719 : (runProg 6 (evenMask 217) (s26719,get4 s26719 0) p26719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h20 h62 h66 h72 h80 h84 h102 h103 h108 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u64 := (R u128 Z3264 128)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s26719 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3843,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z1000 20),Z5126,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6272,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2614 113),Z7517,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z4171,Z300,Z300⟩,⟨Z1193,Z5273,Z1193,Z1193⟩,⟨(R u102 Z1966 102),Z6480,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u128 Z2877 128),Z7733,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z534,Z4527,Z534,Z534⟩,⟨Z1357,Z5657,Z1357,Z1357⟩,⟨Z2196,Z6656,Z2196,Z2196⟩,(R Z3237 u61 61)⟩,⟨⟨(R Z718 u80 80),Z4936,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1486 93),Z6020,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6964 u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),Z5156,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1788 u39 39),Z6369,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2731 u101 101),Z7558,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4231,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u20 (R u8 Z1213 8) 20),Z5436,(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6516,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,Z2942⟩,⟨⟨Z556,Z4571,Z556,Z556⟩,⟨Z1388,Z5743,Z1388,Z1388⟩,⟨Z2243,Z6743,Z2243,Z2243⟩,Z3326⟩,⟨⟨(R u16 Z783 16),Z4998,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1502 29),Z6078,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2492 49),Z7039,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4063,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1122,Z5218,Z1122,Z1122⟩,⟨Z1824,Z6408,Z1824,Z1824⟩,⟨Z2817,Z7584,Z2817,Z2817⟩⟩,⟨⟨Z406,Z4346,Z406,Z406⟩,⟨(R (R Z1253 u72 72) u84 84),Z5527,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u103 Z2064 103),Z6556,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u124 Z3028 124)⟩,⟨⟨Z575,Z4680,Z575,Z575⟩,⟨Z1412,(R Z5926 u108 108),Z1412,Z1412⟩,⟨(R u45 Z2302 45),Z6815,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5046,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),Z6156,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),Z7165,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3724⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4119,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z1155,Z5246,Z1155,Z1155⟩,⟨Z1847,Z6444,Z1847,Z1847⟩,⟨Z2847,Z7643,Z2847,Z2847⟩⟩,⟨⟨Z491,Z4431,Z491,Z491⟩,⟨Z1327,Z5598,Z1327,Z1327⟩,⟨Z2158,Z6606,Z2158,Z2158⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R Z615 u108 108),Z4911,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u124 Z1449 124),Z5990,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6849 u108 108),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3530⟩,⟨⟨Z980,Z5089,Z980,Z980⟩,⟨(R u93 Z1592 93),Z6212,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2558 113),Z7490,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3852,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z1004 20),Z5133,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6284,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2626,Z7531,Z2626,Z2626⟩⟩,⟨⟨Z340,Z4186,Z340,Z340⟩,⟨Z1200,Z5294,Z1200,Z1200⟩,⟨(R u102 (R Z1972 u101 101) 102),Z6488,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨Z2882,(R Z7748 u108 108),Z2882,Z2882⟩⟩,⟨⟨Z539,Z4534,Z539,Z539⟩,⟨Z1369,Z5667,Z1369,Z1369⟩,⟨Z2209,Z6676,Z2209,Z2209⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z722,Z4965,Z722,Z722⟩,⟨(R u93 Z1490 93),Z6036,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),Z6973,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,Z5177,Z1095,Z1095⟩,⟨(R u103 Z1797 103),(R Z6376 u108 108),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u62 Z2749 62),Z7569,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4235,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u8 Z1217 8),Z5460,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6528,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,(R u124 Z2976 124)⟩,⟨⟨Z560,Z4588,Z560,Z560⟩,⟨Z1396,Z5770,Z1396,Z1396⟩,⟨Z2249,Z6793,Z2249,Z2249⟩,Z3333⟩,⟨⟨(R u16 Z787 16),Z5007,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1506 29),Z6108,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),Z7083,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4078,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1134,Z5225,Z1134,Z1134⟩,⟨Z1828,Z6416,Z1828,Z1828⟩,⟨(R u103 Z2823 103),(R Z7598 u108 108),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4356,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),Z5546,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),(R Z6573 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3032 124)⟩,⟨⟨Z580,Z4696,Z580,Z580⟩,⟨Z1416,Z5962,Z1416,Z1416⟩,⟨(R u109 Z2313 109),Z6823,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3460⟩,⟨⟨(R u20 Z894 20),Z5058,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1564 29),Z6182,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2528 49),Z7219,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4130,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1169,Z5252,Z1169,Z1169⟩,⟨Z1854,Z6456,Z1854,Z1854⟩,⟨(R Z2862 u64 64),Z7654,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z501,Z4451,Z501,Z501⟩,⟨Z1332,Z5604,Z1332,Z1332⟩,⟨Z2171,Z6618,Z2171,Z2171⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4917,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1458 124),Z5998,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6869,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3540⟩,⟨⟨(R Z986 u84 84),Z5097,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1606,Z6224,Z1606,Z1606⟩,⟨(R u49 Z2578 49),Z7501,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3857,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1008 20),Z5141,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1735 u38 38),Z6354,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u124 Z2659 124),(R Z7539 u108 108),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u103 Z344 103),Z4198,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u8 Z1204 8),Z5302,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u103 Z2008 103),Z6500,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u128 Z2886 128),(R Z7776 u108 108),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z544,Z4539,Z544,Z544⟩,⟨Z1377,Z5698,Z1377,Z1377⟩,⟨Z2215,Z6684,Z2215,Z2215⟩,(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨(R Z771 u80 80),Z4979,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1494 93),Z6054,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2424 109),Z6979,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1108,Z5186,Z1108,Z1108⟩,⟨(R u103 Z1810 103),Z6384,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u102 Z2772 102),Z7573,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u8 Z366 8),Z4251,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1229,Z5494,Z1229,Z1229⟩,⟨(R u8 Z2049 8),Z6540,(R u8 Z2049 8),(R u8 Z2049 8)⟩,(R Z2997 u126 126)⟩,⟨⟨Z564,Z4655,Z564,Z564⟩,⟨Z1403,Z5838,Z1403,Z1403⟩,⟨Z2260,Z6800,Z2260,Z2260⟩,Z3382⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z5015,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6126,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2511 113),Z7087,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4095,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,Z5231,Z1140,Z1140⟩,⟨Z1832,(R Z6424 u108 108),Z1832,Z1832⟩,⟨(R u103 Z2832 103),Z7633,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z471,Z4384,Z471,Z471⟩,⟨Z1307,Z5572,Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z6580,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3051⟩,⟨⟨(R u16 Z584 16),Z4719,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u20 Z1427 20),Z5974,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2318 109),(R Z6832 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3465⟩,⟨⟨(R Z931 u84 84),Z5062,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1568 29),Z6188,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2549 113),(R Z7241 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3739⟩⟩,⟨⟨⟨(R Z244 u101 101),Z4146,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1173,Z5261,Z1173,Z1173⟩,⟨Z1863,Z6464,Z1863,Z1863⟩,⟨Z2867,(R Z7671 u108 108),Z2867,Z2867⟩⟩,⟨⟨(R Z509 u66 66),Z4470,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1347,Z5632,Z1347,Z1347⟩,⟨(R Z2183 u108 108),(R Z6632 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4924,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),(R Z6004 u108 108),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6896,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3568⟩,⟨⟨(R u20 Z992 20),Z5109,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u128 Z1639 128),Z6244,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u49 Z2589 49),(R Z7505 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,Z5147,Z1042,Z1042⟩,⟨(R u102 Z1755 102),Z6362,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u124 Z2671 124),Z7543,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u8 Z354 8),Z4212,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u20 Z1208 20),Z5420,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u103 Z2012 103),(R Z6508 u108 108),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u113 Z2921 113),Z7835,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z548,Z4563,Z548,Z548⟩,⟨Z1383,Z5732,Z1383,Z1383⟩,⟨(R Z2238 u108 108),Z6719,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3318⟩,⟨⟨Z776,Z4991,Z776,Z776⟩,⟨(R u93 Z1498 93),Z6068,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2456 u64 64),Z7011,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4052,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1117,Z5212,Z1117,Z1117⟩,⟨Z1820,Z6396,Z1820,Z1820⟩,⟨Z2787,Z7580,Z2787,Z2787⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4322,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5510,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6546,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,Z3017⟩,⟨⟨Z569,Z4674,Z569,Z569⟩,⟨Z1408,Z5846,Z1408,Z1408⟩,⟨(R Z2267 u60 60),Z6810,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3417⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z5038,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1531 93),Z6146,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2517 113),Z7096,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z4103,(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨Z1145,Z5240,Z1145,Z1145⟩,⟨Z1836,Z6432,Z1836,Z1836⟩,⟨Z2841,Z7637,Z2841,Z2841⟩⟩,⟨⟨Z483,Z4406,Z483,Z483⟩,⟨Z1316,Z5588,Z1316,Z1316⟩,⟨Z2151,Z6592,Z2151,Z2151⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z599,Z4907,Z599,Z599⟩,⟨Z1442,Z5982,Z1442,Z1442⟩,⟨(R u109 Z2324 109),Z6840,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3510⟩,⟨⟨Z936,Z5068,Z936,Z936⟩,⟨(R u93 Z1582 93),Z6202,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2554 113),Z7318,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u102 Z282 102),Z4164,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1180,Z5267,Z1180,Z1180⟩,⟨(R Z1870 u108 108),Z6472,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2873,Z7679,Z2873,Z2873⟩⟩,⟨⟨Z519,Z4496,Z519,Z519⟩,⟨Z1353,Z5638,Z1353,Z1353⟩,⟨Z2187,(R Z6644 u108 108),Z2187,Z2187⟩,Z3211⟩,⟨⟨(R u16 Z684 16),Z4930,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u29 Z1478 29),Z6012,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2386 45),Z6951,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3575⟩,⟨⟨(R u20 Z996 20),Z5116,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u128 Z1650 128),Z6256,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2604 113),Z7509,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3847,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z1001 20),Z5127,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6274,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2615 113),Z7522,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z306 8),Z4172,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1195,Z5276,Z1195,Z1195⟩,⟨(R u102 Z1969 102),Z6482,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2878,(R Z7734 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z535,Z4528,Z535,Z535⟩,⟨Z1359,Z5658,Z1359,Z1359⟩,⟨Z2197,Z6660,Z2197,Z2197⟩,(R u128 Z3246 128)⟩,⟨⟨(R Z719 u80 80),Z4955,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1487 93),Z6022,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2411 109),Z6966,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),Z5172,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1789,Z6370,Z1789,Z1789⟩,⟨Z2734,Z7559,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z359 8),Z4232,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u20 Z1214 20),Z5438,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u103 (R Z2025 u101 101) 103),Z6518,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,Z2946⟩,⟨⟨Z557,Z4572,Z557,Z557⟩,⟨Z1391,Z5746,Z1391,Z1391⟩,⟨Z2244,Z6751,Z2244,Z2244⟩,Z3327⟩,⟨⟨(R u16 Z784 16),Z5002,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1503 29),Z6080,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2496 49),Z7042,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4071,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1128,Z5221,Z1128,Z1128⟩,⟨Z1825,Z6410,Z1825,Z1825⟩,⟨(R u103 Z2819 103),Z7586,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4350,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1254,Z5537,Z1254,Z1254⟩,⟨(R u102 Z2068 102),Z6560,(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u16 Z576 16),Z4691,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1413,Z5954,Z1413,Z1413⟩,⟨(R u45 Z2305 45),Z6818,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3454⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5047,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),Z6172,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),Z7203,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3725⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z4122,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1158,Z5247,Z1158,Z1158⟩,⟨Z1848,Z6450,Z1848,Z1848⟩,⟨Z2850,(R Z7645 u108 108),Z2850,Z2850⟩⟩,⟨⟨Z492,Z4442,Z492,Z492⟩,⟨Z1328,Z5601,Z1328,Z1328⟩,⟨Z2159,Z6608,Z2159,Z2159⟩,(R u124 Z3093 124)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4914,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1451,Z5992,Z1451,Z1451⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6850,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3531⟩,⟨⟨(R Z983 u84 84),Z5090,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1593 93),Z6214,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2575,Z7493,Z2575,Z2575⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1005 20),Z5134,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1712,Z6288,Z1712,Z1712⟩,⟨Z2628,(R Z7532 u108 108),Z2628,Z2628⟩⟩,⟨⟨(R u103 Z341 103),Z4187,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1201,Z5297,Z1201,Z1201⟩,⟨(R u102 (R Z1973 u101 101) 102),Z6494,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u128 Z2883 128),Z7761,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z541,Z4535,Z541,Z541⟩,⟨Z1370,Z5687,Z1370,Z1370⟩,⟨Z2210,Z6678,Z2210,Z2210⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨Z724,Z4968,Z724,Z724⟩,⟨(R u93 Z1491 93),Z6046,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),Z6974,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1101,Z5178,Z1101,Z1101⟩,⟨Z1800,Z6378,Z1800,Z1800⟩,⟨(R Z2757 u38 38),Z7570,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u8 Z363 8),Z4236,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u20 (R u8 Z1218 8) 20),Z5466,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨Z2030,Z6534,Z2030,Z2030⟩,(R u124 Z2986 124)⟩,⟨⟨Z561,Z4649,Z561,Z561⟩,⟨Z1400,Z5774,Z1400,Z1400⟩,⟨Z2253,Z6794,Z2253,Z2253⟩,Z3335⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z5008,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6114,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2507 113),Z7084,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4079,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1136,Z5228,Z1136,Z1136⟩,⟨Z1829,Z6418,Z1829,Z1829⟩,⟨Z2828,Z7609,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z452 65),Z4366,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1287 93),Z5547,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),(R Z6574 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3033 124)⟩,⟨⟨Z581,Z4706,Z581,Z581⟩,⟨(R u20 Z1418 20),Z5964,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2314 109),Z6824,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3462⟩,⟨⟨Z908,Z5059,Z908,Z908⟩,⟨(R u29 Z1565 29),Z6184,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2530 49),Z7221,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4134,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1170,Z5253,Z1170,Z1170⟩,⟨Z1856,Z6458,Z1856,Z1856⟩,⟨(R Z2864 u64 64),Z7661,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z504,Z4452,Z504,Z504⟩,⟨Z1335,Z5610,Z1335,Z1335⟩,⟨Z2179,Z6620,Z2179,Z2179⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4920,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1469 29),Z6000,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2359 109),Z6876,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3563⟩,⟨⟨Z988,Z5103,Z988,Z988⟩,⟨(R u16 Z1623 16),Z6238,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2579 49),Z7502,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1009 20),Z5142,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1736,Z6356,Z1736,Z1736⟩,⟨Z2660,Z7540,Z2660,Z2660⟩⟩,⟨⟨(R u103 Z345 103),Z4203,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1205,Z5303,Z1205,Z1205⟩,⟨(R u103 Z2009 103),Z6502,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2889,Z7789,Z2889,Z2889⟩⟩,⟨⟨Z545,Z4551,Z545,Z545⟩,⟨Z1380,Z5701,Z1380,Z1380⟩,⟨Z2235,Z6692,Z2235,Z2235⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R Z772 u80 80),Z4980,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1495 93),Z6056,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,Z6980,Z2435,Z2435⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1111,Z5189,Z1111,Z1111⟩,⟨Z1815,Z6386,Z1815,Z1815⟩,⟨Z2773,Z7575,Z2773,Z2773⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z4314,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1231,Z5495,Z1231,Z1231⟩,⟨(R u8 Z2050 8),(R Z6541 u108 108),(R u8 Z2050 8),(R u8 Z2050 8)⟩,Z2999⟩,⟨⟨Z565,Z4656,Z565,Z565⟩,⟨Z1404,Z5839,Z1404,Z1404⟩,⟨(R Z2263 u60 60),Z6803,(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3385⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z5016,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1527 93),Z6136,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2513 113),(R Z7088 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4096,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1141,Z5234,Z1141,Z1141⟩,⟨Z1833,Z6426,Z1833,Z1833⟩,⟨(R u103 Z2833 103),Z7634,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z475,Z4402,Z475,Z475⟩,⟨Z1309,Z5577,Z1309,Z1309⟩,⟨Z2133,Z6582,Z2133,Z2133⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨Z585,Z4720,Z585,Z585⟩,⟨(R u20 Z1430 20),Z5976,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2320 109),Z6833,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3496⟩,⟨⟨(R (R Z932 u66 66) u84 84),Z5063,(R (R Z932 u66 66) u84 84),(R (R Z932 u66 66) u84 84)⟩,⟨(R u29 Z1569 29),Z6192,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2551 113),Z7285,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3756⟩⟩,⟨⟨⟨Z247,Z4147,Z247,Z247⟩,⟨Z1175,Z5262,Z1175,Z1175⟩,⟨(R Z1865 u108 108),(R Z6466 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2869,Z7673,Z2869,Z2869⟩⟩,⟨⟨(R Z510 u66 66),Z4472,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1348,Z5633,Z1348,Z1348⟩,⟨(R Z2184 u108 108),(R Z6634 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z671,Z4925,Z671,Z671⟩,⟨(R u29 Z1474 29),Z6006,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2382,Z6905,Z2382,Z2382⟩,Z3569⟩,⟨⟨(R u20 Z993 20),Z5110,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u128 Z1641 128),Z6246,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u49 Z2591 49),Z7506,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1044 29),Z5150,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1762 u66 66),Z6364,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R Z2677 u84 84),Z7544,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4215,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u8 Z1209 8),Z5426,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u103 Z2013 103),Z6510,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2927 113),Z7844,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z550,Z4564,Z550,Z550⟩,⟨Z1384,Z5733,Z1384,Z1384⟩,⟨(R Z2239 u108 108),Z6720,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3319⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4992,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1499 93),Z6070,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7012,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4054,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1118,Z5215,Z1118,Z1118⟩,⟨Z1821,Z6402,Z1821,Z1821⟩,⟨Z2796,(R Z7581 u108 108),Z2796,Z2796⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4326,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5514,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z6548,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,Z3018⟩,⟨⟨(R u16 Z570 16),Z4675,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1409,Z5853,Z1409,Z1409⟩,⟨(R Z2268 u60 60),(R Z6811 u108 108),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3422⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5041,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1532 93),Z6148,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2518 113),Z7110,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3718⟩⟩,⟨⟨⟨Z176,Z4104,Z176,Z176⟩,⟨Z1146,Z5241,Z1146,Z1146⟩,⟨Z1837,Z6434,Z1837,Z1837⟩,⟨Z2843,Z7638,Z2843,Z2843⟩⟩,⟨⟨Z486,Z4422,Z486,Z486⟩,⟨Z1321,Z5591,Z1321,Z1321⟩,⟨Z2152,Z6596,Z2152,Z2152⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z605,Z4908,Z605,Z605⟩,⟨(R u124 Z1443 124),Z5984,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 (R Z2328 u101 101) 109),(R Z6841 u108 108),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,Z3512⟩,⟨⟨(R u20 Z941 20),Z5069,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1583 93),Z6204,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2555 113),(R Z7336 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u102 Z283 102),Z4167,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1181,Z5270,Z1181,Z1181⟩,⟨(R u102 Z1962 102),Z6474,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u128 Z2874 128),Z7680,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z522,Z4498,Z522,Z522⟩,⟨Z1354,Z5643,Z1354,Z1354⟩,⟨(R Z2188 u108 108),(R Z6645 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z696,Z4931,Z696,Z696⟩,⟨(R (R u29 Z1483 29) u61 61),Z6014,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2394 45),Z6959,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3577⟩,⟨⟨(R u20 Z997 20),Z5120,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1653 u80 80),Z6260,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2605 113),Z7510,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3848,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z1002 20),Z5128,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6276,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2616 113),Z7523,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4174,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1196,Z5292,Z1196,Z1196⟩,⟨(R u102 Z1970 102),Z6484,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2879,Z7735,Z2879,Z2879⟩⟩,⟨⟨Z536,Z4531,Z536,Z536⟩,⟨Z1360,Z5659,Z1360,Z1360⟩,⟨Z2198,Z6664,Z2198,Z2198⟩,Z3263⟩,⟨⟨(R Z720 u80 80),Z4960,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1488 93),Z6024,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2412 109),Z6971,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),Z5173,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1791 u39 39),Z6372,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u62 Z2736 62),Z7567,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u8 Z360 8),Z4233,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u8 Z1215 8),Z5449,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6520,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,(R u62 Z2965 62)⟩,⟨⟨Z558,Z4576,Z558,Z558⟩,⟨Z1394,Z5768,Z1394,Z1394⟩,⟨Z2246,Z6753,Z2246,Z2246⟩,Z3328⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z5005,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6082,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2502 49),Z7054,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4074,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1132,Z5222,Z1132,Z1132⟩,⟨Z1826,Z6412,Z1826,Z1826⟩,⟨Z2820,Z7588,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z434 65),Z4352,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1255 29),Z5538,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z6564,Z2083,Z2083⟩,(R u124 Z3030 124)⟩,⟨⟨(R u16 Z577 16),Z4692,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1414,Z5956,Z1414,Z1414⟩,⟨(R u45 Z2308 45),Z6821,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3455⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5050,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),Z6178,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2525 49),Z7207,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3726⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u84 84),Z4123,(R (R (R Z193 u66 66) u72 72) u84 84),(R (R (R Z193 u66 66) u72 72) u84 84)⟩,⟨Z1161,Z5248,Z1161,Z1161⟩,⟨Z1850,Z6452,Z1850,Z1850⟩,⟨Z2853,Z7646,Z2853,Z2853⟩⟩,⟨⟨Z497,Z4447,Z497,Z497⟩,⟨Z1329,Z5602,Z1329,Z1329⟩,⟨Z2161,Z6610,Z2161,Z2161⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4915,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u124 Z1452 124),Z5994,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2336 45),(R Z6856 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3536⟩,⟨⟨(R Z984 u84 84),Z5091,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1594 93),Z6216,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2576 49),Z7495,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3855,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1006 20),Z5137,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1733 u38 38),Z6350,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u20 Z2647 20),Z7533,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u103 Z342 103),Z4188,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u20 Z1202 20),Z5298,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u102 (R Z1974 u101 101) 102),Z6496,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u128 Z2884 128),Z7766,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z542,Z4536,Z542,Z542⟩,⟨Z1374,Z5688,Z1374,Z1374⟩,⟨Z2211,Z6680,Z2211,Z2211⟩,(R u128 Z3300 128)⟩,⟨⟨(R u16 Z729 16),Z4973,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1492 93),Z6050,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6976,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3613⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨Z1102,Z5179,Z1102,Z1102⟩,⟨(R u103 Z1808 103),Z6380,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u102 Z2763 102),(R Z7571 u108 108),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4238,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u20 (R u8 Z1220 8) 20),Z5468,(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨Z2047,Z6536,Z2047,Z2047⟩,(R u124 Z2987 124)⟩,⟨⟨Z562,Z4651,Z562,Z562⟩,⟨Z1401,Z5779,Z1401,Z1401⟩,⟨Z2255,Z6795,Z2255,Z2255⟩,Z3337⟩,⟨⟨(R u16 Z790 16),Z5011,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1508 29),Z6118,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2509 113),Z7085,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4080,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1137,Z5229,Z1137,Z1137⟩,⟨Z1830,Z6420,Z1830,Z1830⟩,⟨(R u103 Z2829 103),Z7618,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z455,Z4367,Z455,Z455⟩,⟨(R u93 Z1292 93),Z5567,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),(R Z6576 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u16 Z582 16),Z4707,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u20 Z1421 20),Z5966,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2316 109),Z6826,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3463⟩,⟨⟨Z927,Z5060,Z927,Z927⟩,⟨(R u29 Z1566 29),Z6185,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2531 49),Z7232,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4136,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1171,Z5254,Z1171,Z1171⟩,⟨Z1857,Z6460,Z1857,Z1857⟩,⟨(R Z2865 u64 64),Z7662,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z506 u66 66),Z4454,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1341,Z5612,Z1341,Z1341⟩,⟨Z2180,Z6624,Z2180,Z2180⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4922,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1470 29),(R Z6001 u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6889,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3564⟩,⟨⟨(R u20 Z990 20),Z5104,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1628 u64 64),Z6240,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2586 49),Z7503,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1014 20),Z5143,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u102 Z1749 102),Z6358,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u124 Z2662 124),Z7541,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u103 Z346 103),Z4210,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u20 Z1206 20),Z5306,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2010 103),Z6504,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2893,Z7810,Z2893,Z2893⟩⟩,⟨⟨Z546,Z4552,Z546,Z546⟩,⟨Z1381,Z5710,Z1381,Z1381⟩,⟨(R Z2236 u108 108),Z6696,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u128 (R Z3314 u126 126) 128)⟩,⟨⟨(R Z773 u80 80),Z4986,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1496 93),Z6058,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u16 Z2442 16),Z6984,(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3958,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1114,Z5209,Z1114,Z1114⟩,⟨Z1818,Z6388,Z1818,Z1818⟩,⟨(R u102 Z2776 102),Z7578,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4316,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1236,Z5499,Z1236,Z1236⟩,⟨(R (R Z2051 u38 38) u39 39),(R Z6542 u108 108),(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,Z3011⟩,⟨⟨(R u16 Z566 16),Z4658,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1406,Z5842,Z1406,Z1406⟩,⟨(R Z2265 u60 60),Z6806,(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3386⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z5036,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1528 93),Z6138,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),Z7089,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3710⟩⟩,⟨⟨⟨Z141,Z4099,Z141,Z141⟩,⟨Z1142,Z5236,Z1142,Z1142⟩,⟨Z1834,Z6428,Z1834,Z1834⟩,⟨Z2835,Z7635,Z2835,Z2835⟩⟩,⟨⟨Z478,Z4403,Z478,Z478⟩,⟨Z1311,Z5580,Z1311,Z1311⟩,⟨Z2136,Z6584,Z2136,Z2136⟩,(R u124 Z3080 124)⟩,⟨⟨Z593,Z4904,Z593,Z593⟩,⟨(R Z1436 u60 60),Z5978,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u109 Z2321 109),Z6834,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3503⟩,⟨⟨(R (R Z933 u66 66) u84 84),Z5066,(R (R Z933 u66 66) u84 84),(R (R Z933 u66 66) u84 84)⟩,⟨(R u93 Z1580 93),Z6196,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2552 113),Z7308,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4148,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1177,Z5263,Z1177,Z1177⟩,⟨(R Z1868 u108 108),(R Z6468 u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u128 Z2871 128),Z7675,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z512,Z4494,Z512,Z512⟩,⟨Z1349,Z5634,Z1349,Z1349⟩,⟨(R Z2185 u108 108),(R Z6636 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R u16 Z682 16),Z4926,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1475 29),Z6008,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2383 45),Z6920,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3570⟩,⟨⟨(R u20 Z994 20),Z5111,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u128 Z1645 128),Z6248,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2602 113),Z7507,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),Z5151,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,Z6366,Z1765,Z1765⟩,⟨(R u49 Z2682 49),(R Z7546 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z356 8),Z4227,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u8 Z1211 8),Z5427,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u103 Z2021 103),Z6512,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2933 113),Z7846,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z551,Z4566,Z551,Z551⟩,⟨Z1385,Z5738,Z1385,Z1385⟩,⟨(R Z2240 u108 108),Z6723,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3320⟩,⟨⟨(R u16 Z781 16),Z4996,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1500,(R Z6074 u108 108),Z1500,Z1500⟩,⟨(R u49 Z2490 49),Z7027,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4055,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1119,Z5216,Z1119,Z1119⟩,⟨Z1822,Z6404,Z1822,Z1822⟩,⟨(R Z2810 u39 39),Z7582,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u8 Z372 8),Z4327,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1251 u72 72),Z5516,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 Z2061 103),Z6550,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u16 Z572 16),Z4676,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1410,Z5856,Z1410,Z1410⟩,⟨(R u45 Z2297 45),Z6812,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3427⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5042,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1534 93),Z6150,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2519 113),Z7113,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3719⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u84 84),Z4106,(R (R (R Z188 u66 66) u72 72) u84 84),(R (R (R Z188 u66 66) u72 72) u84 84)⟩,⟨Z1148,Z5242,Z1148,Z1148⟩,⟨Z1838,Z6436,Z1838,Z1838⟩,⟨Z2844,Z7640,Z2844,Z2844⟩⟩,⟨⟨Z488,Z4426,Z488,Z488⟩,⟨Z1322,Z5592,Z1322,Z1322⟩,⟨Z2156,(R Z6602 u108 108),Z2156,Z2156⟩,(R u124 Z3087 124)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4909,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1445,Z5986,Z1445,Z1445⟩,⟨Z2329,Z6842,Z2329,Z2329⟩,Z3527⟩,⟨⟨Z962,Z5072,Z962,Z962⟩,⟨(R u93 Z1590 93),(R Z6208 u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),Z7390,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u102 Z293 102),Z4168,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1182,Z5271,Z1182,Z1182⟩,⟨(R u102 Z1963 102),Z6476,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u128 Z2875 128),Z7718,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z531,Z4515,Z531,Z531⟩,⟨Z1355,Z5646,Z1355,Z1355⟩,⟨Z2189,(R Z6648 u108 108),Z2189,Z2189⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z714,Z4932,Z714,Z714⟩,⟨(R u93 Z1484 93),Z6016,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),Z6960,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3578⟩,⟨⟨(R u20 Z998 20),Z5122,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6268 u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2612 113),Z7514,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3849,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z1003 20),Z5131,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6280,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2617 113),(R Z7524 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z326 u39 39),Z4176,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1198,Z5293,Z1198,Z1198⟩,⟨(R u102 (R Z1971 u101 101) 102),Z6486,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u128 Z2881 128),(R Z7741 u108 108),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z537,Z4532,Z537,Z537⟩,⟨Z1368,Z5666,Z1368,Z1368⟩,⟨Z2199,Z6668,Z2199,Z2199⟩,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨(R Z721 u80 80),Z4961,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1489 93),Z6030,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6972,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1091,Z5174,Z1091,Z1091⟩,⟨(R u103 Z1796 103),(R Z6374 u108 108),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u62 Z2745 62),Z7568,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4234,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1216,Z5459,Z1216,Z1216⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6524,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,(R Z2970 u60 60)⟩,⟨⟨Z559,Z4587,Z559,Z559⟩,⟨Z1395,Z5769,Z1395,Z1395⟩,⟨Z2247,(R Z6757 u108 108),Z2247,Z2247⟩,Z3331⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z5006,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1505 29),Z6086,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),Z7082,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4075,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1133,Z5224,Z1133,Z1133⟩,⟨Z1827,Z6414,Z1827,Z1827⟩,⟨(R u103 Z2821 103),(R Z7590 u108 108),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4354,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1281 93),Z5544,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z6572,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3031 124)⟩,⟨⟨(R u16 Z578 16),Z4694,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u20 Z1415 20),Z5958,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6822 u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3456⟩,⟨⟨Z883,Z5053,Z883,Z883⟩,⟨(R u29 Z1557 29),Z6180,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2527 49),Z7215,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3729⟩⟩,⟨⟨⟨Z194,Z4124,Z194,Z194⟩,⟨Z1167,Z5251,Z1167,Z1167⟩,⟨Z1851,Z6454,Z1851,Z1851⟩,⟨Z2859,(R Z7653 u108 108),Z2859,Z2859⟩⟩,⟨⟨Z498,Z4450,Z498,Z498⟩,⟨Z1330,Z5603,Z1330,Z1330⟩,⟨Z2170,Z6616,Z2170,Z2170⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4916,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1455 124),Z5996,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6863 u108 108),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3538⟩,⟨⟨(R Z985 u84 84),Z5095,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1595 93),Z6220,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2577 49),Z7498,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3856,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1007 20),Z5138,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1734 u38 38),Z6352,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2649 u60 60),Z7537,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z343,Z4194,Z343,Z343⟩,⟨Z1203,Z5299,Z1203,Z1203⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6498,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨Z2885,(R Z7769 u108 108),Z2885,Z2885⟩⟩,⟨⟨Z543,Z4538,Z543,Z543⟩,⟨Z1375,Z5694,Z1375,Z1375⟩,⟨Z2212,Z6682,Z2212,Z2212⟩,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨Z750,Z4974,Z750,Z750⟩,⟨(R u93 Z1493 93),Z6052,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6977,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3884,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1107,Z5183,Z1107,Z1107⟩,⟨(R u103 Z1809 103),Z6382,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2764,Z7572,Z2764,Z2764⟩⟩,⟨⟨(R u8 Z365 8),Z4250,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u8 Z1221 8),Z5489,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2048 8),Z6538,(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u124 Z2988 124)⟩,⟨⟨Z563,Z4652,Z563,Z563⟩,⟨Z1402,Z5782,Z1402,Z1402⟩,⟨Z2257,Z6798,Z2257,Z2257⟩,Z3339⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z5014,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6122,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2510 113),Z7086,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4094,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1138,Z5230,Z1138,Z1138⟩,⟨Z1831,(R Z6422 u108 108),Z1831,Z1831⟩,⟨Z2831,Z7625,Z2831,Z2831⟩⟩,⟨⟨Z459,Z4378,Z459,Z459⟩,⟨Z1304,Z5568,Z1304,Z1304⟩,⟨(R u109 Z2121 109),Z6578,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u16 Z583 16),Z4708,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u20 Z1424 20),Z5968,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2317 109),Z6831,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3464⟩,⟨⟨(R (R Z930 u66 66) u84 84),Z5061,(R (R Z930 u66 66) u84 84),(R (R Z930 u66 66) u84 84)⟩,⟨(R u29 Z1567 29),Z6186,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2532 49),Z7240,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4143,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1172,Z5258,Z1172,Z1172⟩,⟨Z1860,Z6462,Z1860,Z1860⟩,⟨(R Z2866 u64 64),(R Z7667 u108 108),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z507 u66 66),Z4467,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1344,Z5613,Z1344,Z1344⟩,⟨Z2182,(R Z6630 u108 108),Z2182,Z2182⟩,(R u62 Z3175 62)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4923,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1471 29),(R Z6002 u108 108),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2362 109),Z6893,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3566⟩,⟨⟨(R u20 Z991 20),Z5108,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1637,Z6242,Z1637,Z1637⟩,⟨(R u49 Z2587 49),Z7504,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1015 20),Z5144,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u102 Z1750 102),Z6360,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u124 Z2665 124),Z7542,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z347 u72 72),Z4211,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u20 (R u8 Z1207 8) 20),Z5309,(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨(R u103 Z2011 103),(R Z6506 u108 108),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u49 Z2895 49),(R Z7825 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z547,Z4561,Z547,Z547⟩,⟨Z1382,Z5712,Z1382,Z1382⟩,⟨(R Z2237 u108 108),Z6704,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3317⟩,⟨⟨(R Z774 u80 80),Z4987,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1497 93),Z6062,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u16 Z2453 16),Z7010,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4051,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1116,Z5211,Z1116,Z1116⟩,⟨Z1819,Z6392,Z1819,Z1819⟩,⟨(R Z2782 u126 126),Z7579,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u8 Z369 8),Z4318,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1242,Z5502,Z1242,Z1242⟩,⟨(R u103 (R u102 Z2057 102) 103),(R Z6544 u108 108),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,Z3012⟩,⟨⟨Z567,Z4671,Z567,Z567⟩,⟨Z1407,Z5843,Z1407,Z1407⟩,⟨(R Z2266 u60 60),Z6807,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3413⟩,⟨⟨(R u16 Z796 16),Z5037,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1529 93),(R Z6144 u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2516 113),Z7091,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z4102,(R u20 (R u8 Z158 8) 20),(R u20 (R u8 Z158 8) 20)⟩,⟨Z1143,Z5237,Z1143,Z1143⟩,⟨Z1835,Z6430,Z1835,Z1835⟩,⟨Z2840,(R Z7636 u108 108),Z2840,Z2840⟩⟩,⟨⟨Z481,Z4404,Z481,Z481⟩,⟨Z1315,Z5587,Z1315,Z1315⟩,⟨Z2150,Z6588,Z2150,Z2150⟩,(R u124 Z3082 124)⟩,⟨⟨Z594,Z4906,Z594,Z594⟩,⟨Z1440,Z5980,Z1440,Z1440⟩,⟨(R u109 Z2323 109),Z6839,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3505⟩,⟨⟨(R Z934 u66 66),Z5067,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u93 Z1581 93),Z6200,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2553 113),Z7312,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3759⟩⟩,⟨⟨⟨Z281,Z4152,Z281,Z281⟩,⟨Z1179,Z5264,Z1179,Z1179⟩,⟨(R Z1869 u108 108),Z6470,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2872,Z7678,Z2872,Z2872⟩⟩,⟨⟨Z518,Z4495,Z518,Z518⟩,⟨Z1350,Z5637,Z1350,Z1350⟩,⟨(R Z2186 u108 108),(R Z6640 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R u16 Z683 16),Z4927,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u29 Z1477 29),Z6010,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2385 45),Z6947,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3572⟩,⟨⟨(R u20 Z995 20),Z5114,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u128 Z1647 128),Z6252,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u113 Z2603 113),Z7508,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3876,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u93 Z1076 93),Z5152,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1786 u39 39),Z6368,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2708 113),Z7553,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4230,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u20 Z1212 20),Z5433,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2022 103),Z6514,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u113 Z2939 113)⟩,⟨⟨Z555,Z4568,Z555,Z555⟩,⟨Z1386,Z5739,Z1386,Z1386⟩,⟨Z2241,Z6726,Z2241,Z2241⟩,Z3324⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4997,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u29 Z1501 29),(R Z6076 u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2491 49),Z7029,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4062,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1121,Z5217,Z1121,Z1121⟩,⟨Z1823,Z6406,Z1823,Z1823⟩,⟨(R u103 Z2816 103),Z7583,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4332,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5526,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u103 Z2062 103),Z6552,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u124 Z3026 124)⟩,⟨⟨Z574,Z4678,Z574,Z574⟩,⟨Z1411,Z5865,Z1411,Z1411⟩,⟨(R u45 Z2301 45),Z6813,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3430⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5043,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,Z6154,Z1553,Z1553⟩,⟨(R u113 Z2521 113),Z7122,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3722⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u72 72) u84 84),Z4107,(R (R (R Z190 u66 66) u72 72) u84 84),(R (R (R Z190 u66 66) u72 72) u84 84)⟩,⟨Z1154,Z5243,Z1154,Z1154⟩,⟨Z1845,Z6440,Z1845,Z1845⟩,⟨Z2846,Z7641,Z2846,Z2846⟩⟩,⟨⟨Z489,Z4427,Z489,Z489⟩,⟨Z1323,Z5593,Z1323,Z1323⟩,⟨Z2157,(R Z6604 u108 108),Z2157,Z2157⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4910,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1446 124),Z5988,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2330 45),Z6848,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3528⟩,⟨⟨Z979,Z5088,Z979,Z979⟩,⟨(R u93 Z1591 93),Z6210,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2557 113),Z7489,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3765⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4170,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨Z1184,Z5272,Z1184,Z1184⟩,⟨(R u102 Z1964 102),Z6478,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2876,Z7725,Z2876,Z2876⟩⟩,⟨⟨Z533,Z4516,Z533,Z533⟩,⟨Z1356,Z5653,Z1356,Z1356⟩,⟨Z2193,Z6654,Z2193,Z2193⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z715,Z4933,Z715,Z715⟩,⟨(R u93 Z1485 93),Z6018,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),Z6963,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3579⟩,⟨⟨(R u20 Z999 20),Z5123,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6270,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2613 113),Z7516,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26719 ok26719)
