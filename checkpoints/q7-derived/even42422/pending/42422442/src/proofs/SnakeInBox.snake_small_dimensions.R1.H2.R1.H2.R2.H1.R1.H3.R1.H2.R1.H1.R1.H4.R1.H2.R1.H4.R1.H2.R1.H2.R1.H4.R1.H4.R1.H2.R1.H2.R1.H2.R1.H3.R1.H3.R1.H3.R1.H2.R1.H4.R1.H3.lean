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
private def s32807 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539273) (lf 8707610890496253411364) (lf 155655)) (node (lf 91277957880799342247591950) (lf 7526983236581629083676) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128106595147973) (lf 8265060184905422045248) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 1062963871671484496) (lf 16577781959) (lf 16577781959))) (node (node (lf 5436219401) (lf 3342711) (lf 9076626837863919976486) (lf 5436219401)) (node (lf 93091568025198314593337364) (lf 9371954881531346681884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843418185) (lf 1062934733338279944) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 8707601867903835865096) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 101165338640532) (lf 864790088998453300) (lf 9076689898154307928120) (lf 101165338640532)) (node (lf 12953526453) (lf 9371954882630858309662) (lf 12953526453) (lf 12953526453)) (node (lf 48934106603593) (lf 1130531059751780372) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577650871) (lf 6493920523659648335884) (lf 16577650871) (lf 16577650871))) (node (node (lf 126456052433063) (lf 6420241640352802766872) (lf 126456052433063) (lf 126456052433063)) (node (lf 17114325167) (lf 7896125293534955274286) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 1130504673351368752) (lf 8523603999) (lf 8523603999)) (node (lf 3326229) (lf 7674584206371291693076) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617319431) (lf 3473751) (lf 7674674287159932289060) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 9371720694350722990108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772262603) (lf 7896161336625625464904) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 1130534363923857512) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295441557) (lf 3506559) (lf 9003056034351061729318) (lf 14295441557)) (node (lf 9002857884217955877012) (lf 7379481342685233922078) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132505178579145) (lf 1130504670935449612) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507191877809) (lf 7305703361494888349704) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 990895282651873420) (lf 1080969471201927232) (lf 8560181070686570725444) (lf 990895282651873420)) (node (lf 2056381) (lf 8264961094718503436332) (lf 2056381) (lf 2056381)) (node (lf 761931) (lf 1062934734277804054) (lf 761931) (lf 761931)) (node (lf 2056435) (lf 8560036924712169029644) (lf 2056435) (lf 2056435))) (node (node (lf 7046733833) (lf 9371729699350954491928) (lf 7046733833) (lf 7046733833)) (node (lf 11953868503918762827842) (lf 7379562419573154644020) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 123709958095056) (lf 1130538758212337712) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211559) (lf 7305703368091958116372) (lf 3211559) (lf 3211559)))) (node (node (node (lf 5167489035) (lf 3473761) (lf 8560226089090658467876) (lf 5167489035)) (node (lf 62126769446957) (lf 7084369465202851627036) (lf 62126769446957) (lf 62126769446957)) (node (lf 100344827939109294114897932) (lf 8855446078252865290324) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823917) (lf 7231754255613330292744) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118209782161559) (lf 819740898585133084) (lf 9002893910262034235440) (lf 118209782161559)) (node (lf 105015777091751) (lf 7379517371482252951582) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632852) (lf 747682759824424974) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880275) (lf 9076626821371245559816) (lf 16577880275) (lf 16577880275))) (node (node (lf 532511) (lf 1144030862041055299) (lf 936857580050448454) (lf 532511)) (node (lf 532541) (lf 8265096202707324796972) (lf 532541) (lf 532541)) (node (lf 2056415) (lf 90170356072484) (lf 2056415) (lf 2056415)) (node (lf 17114783983) (lf 7674728317161321299980) (lf 17114783983) (lf 17114783983))) (node (node (lf 59926403964965) (lf 7527136356769936703512) (lf 59926403964965) (lf 59926403964965)) (node (lf 12027736542807803314182) (lf 8265096207105371308084) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047258149) (lf 891820483057057819) (lf 7047258149) (lf 7047258149)) (node (lf 3375413) (lf 882786896731209748) (lf 3375413) (lf 3375413)))) (node (node (node (lf 3288457229) (lf 3244399) (lf 6789194543922755797030) (lf 3288457229)) (node (lf 3691421747) (lf 8265042150715703230492) (lf 3691421747) (lf 3691421747)) (node (lf 16040730823) (lf 1130494775062216712) (lf 16040730823) (lf 16040730823)) (node (lf 132507192058031) (lf 8707529810309797806088) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 48932092846103) (lf 954849988058832926) (lf 8707908134668730171440) (lf 48932092846103)) (node (lf 3825655861) (lf 8265042151815214858270) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 738675560972320788) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975260759) (lf 8707800026287440527368) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3557138469) (lf 7895909108658213191704) (lf 1071984262045827160) (lf 3557138469)) (node (lf 4362592287) (lf 7379517380278345973806) (lf 4362592287) (lf 4362592287)) (node (lf 761933) (lf 1130511269750145062) (lf 761933) (lf 761933)) (node (lf 3260675) (lf 8707655914397899292686) (lf 3260675) (lf 3260675))) (node (node (lf 103915728511117) (lf 9371864807339775852568) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933166964745) (lf 8265060179407863906358) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 1130538759554515012) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 792716003695263766) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1220745) (lf 3440973) (lf 6789194542823244169252) (lf 1220745)) (node (lf 97318524510351) (lf 8855148809891132719132) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595147913) (lf 8265096213702441074752) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 1130538760359821392) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 3375485) (lf 8560172046994641551398) (lf 1220629)) (node (lf 134702591025331) (lf 6715389548831227346974) (lf 134702591025331) (lf 134702591025331)) (node (lf 7583965261) (lf 1098963530357309448) (lf 7583965261) (lf 7583965261)) (node (lf 62129454063665) (lf 6789149491433807593480) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269787) (lf 1008905279020490804) (lf 8781587028970692018232) (lf 1269787)) (node (lf 516157) (lf 7895990184446622285868) (lf 516157) (lf 516157)) (node (lf 48934106505241) (lf 1098963531162615828) (lf 48934106505241) (lf 48934106505241)) (node (lf 2023669) (lf 6493929530858903093260) (lf 2023669) (lf 2023669))) (node (node (lf 7046750245) (lf 8264916047727113371672) (lf 7046750245) (lf 7046750245)) (node (lf 11806208975238779568176) (lf 8855392014166615818286) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827031) (lf 1130512369932877872) (lf 1827031) (lf 1827031)) (node (lf 3391773) (lf 9076536755975767752724) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764852231) (lf 3277145) (lf 9002839860469435924516) (lf 4764852231)) (node (lf 3288719405) (lf 7527055294175667142684) (lf 3288719405) (lf 3288719405)) (node (lf 42336231399437) (lf 8855446071655795523656) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194667) (lf 1130538761970434152) (lf 7584194667) (lf 7584194667))) (node (node (lf 117110136348821) (lf 774702703288090648) (lf 7231952435987167510576) (lf 117110136348821)) (node (lf 65424767508519) (lf 8264925058224903012382) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167571) (lf 1130517865075179532) (lf 5839167571) (lf 5839167571)) (node (lf 16175177937) (lf 8707655911099364409352) (lf 16175177937) (lf 16175177937))) (node (node (lf 34636696838159) (lf 1080973869248479267) (lf 8560226106682844512324) (lf 34636696838159)) (node (lf 2056383) (lf 7822284272944942678060) (lf 2056383) (lf 2056383)) (node (lf 778267) (lf 747687708499165220) (lf 778267) (lf 778267)) (node (lf 208914994790492) (lf 8707655913298387664908) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 7046897673) (lf 7822230218754297856024) (lf 7046897673) (lf 7046897673)) (node (lf 117111747322053) (lf 8265006135112823734324) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 1130512370469748792) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424553) (lf 9002803822876323872788) (lf 3424553) (lf 3424553)))) (node (node (node (lf 42334217805837) (lf 3195235) (lf 9076734923155465437220) (lf 42334217805837)) (node (lf 925745) (lf 8264961085922410414108) (lf 925745) (lf 925745)) (node (lf 130306960662733) (lf 9372026976508780085344) (lf 130306960662733) (lf 130306960662733)) (node (lf 1080994218402152620) (lf 6493893499862860808200) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 117659959230615) (lf 918820090991370268) (lf 8707755012281399296048) (lf 117659959230615)) (node (lf 100617327796375) (lf 8855256897381701435422) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319301) (lf 1130511268139532302) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 8560172030501967134728) (lf 2007157) (lf 2007157))) (node (node (lf 532509) (lf 1080987063388209219) (lf 1044943972181147718) (lf 532509)) (node (lf 4094009373) (lf 8855401020266358947884) (lf 4094009373) (lf 4094009373)) (node (lf 1728667) (lf 1062939682415673380) (lf 1728667) (lf 1728667)) (node (lf 2089153) (lf 891789697939456012) (lf 2089153) (lf 2089153))) (node (node (lf 59926403915789) (lf 8855301930079440338968) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503794375) (lf 8855446060660679245876) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 936856485035114564) (lf 6778560549) (lf 6778560549)) (node (lf 3506485) (lf 1044916484390453268) (lf 3506485) (lf 3506485)))) (node (node (node (lf 5435940873) (lf 3457393) (lf 792724799788285990) (lf 5435940873)) (node (lf 133053122248883) (lf 7896125283639350624284) (lf 133053122248883) (lf 133053122248883)) (node (lf 13624729743) (lf 1130504670667014152) (lf 13624729743) (lf 13624729743)) (node (lf 140203773485231) (lf 7231799291609604079624) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 48929945329673) (lf 1144001175226966046) (lf 9076861030542101807152) (lf 48929945329673)) (node (lf 3825655833) (lf 7896125284738862252062) (lf 3825655833) (lf 3825655833)) (node (lf 103367511405016791359471638) (lf 792718756500865044) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13798732086116386390070) (lf 1071931485487562760) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 15369347237) (lf 6346391613663047041048) (lf 1108015258624950360) (lf 15369347237)) (node (lf 8523341879) (lf 9371765740242601426990) (lf 8523341879) (lf 8523341879)) (node (lf 15101305037) (lf 1130517866820010022) (lf 15101305037) (lf 15101305037)) (node (lf 3326211) (lf 882783598196326414) (lf 3326211) (lf 3326211))) (node (node (lf 8707709976289488486564) (lf 8265105198911463276568) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120437257) (lf 8265105215404137693238) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 108862053744710) (lf 7047274535) (lf 7047274535)) (node (lf 3195205) (lf 8560172038198548529174) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1351821) (lf 3375445) (lf 792723700276658212) (lf 1351821)) (node (lf 105015240155279) (lf 6715389547731715719196) (lf 105015240155279) (lf 105015240155279)) (node (lf 1044949476249747652) (lf 8855401031261475225664) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16175145191) (lf 138004547862616) (lf 16175145191) (lf 16175145191))) (node (node (lf 46732801187861) (lf 3473789) (lf 9076689888258703278118) (lf 46732801187861)) (node (lf 134702859493557) (lf 7822194193255813709854) (lf 134702859493557) (lf 134702859493557)) (node (lf 7584096337) (lf 698136016963354636) (lf 7584096337) (lf 7584096337)) (node (lf 13577312604388730732592) (lf 747672310840082440) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1302683) (lf 918834384642531382) (lf 1098979471933505592) (lf 1302683)) (node (lf 516139) (lf 7379508371979579588652) (lf 516139) (lf 516139)) (node (lf 53332287234073) (lf 792718756635082774) (lf 53332287234073) (lf 53332287234073)) (node (lf 2023609) (lf 7305649320498383061004) (lf 2023609) (lf 2023609))) (node (node (lf 3825524745) (lf 6715398552731947221016) (lf 3825524745) (lf 3825524745)) (node (lf 12953526449) (lf 9371909855430677545006) (lf 12953526449) (lf 12953526449)) (node (lf 1826975) (lf 138000521166896) (lf 1826975) (lf 1826975)) (node (lf 3522845) (lf 7305658332095684329492) (lf 3522845) (lf 3522845)))) (node (node (node (lf 204809) (lf 3391835) (lf 882795692824231972) (lf 204809)) (node (lf 7583703087) (lf 8855220867485170778140) (lf 7583703087) (lf 7583703087)) (node (lf 59928820162573) (lf 9371900864724097204300) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584194605) (lf 1108015261108060268) (lf 7584194605) (lf 7584194605))) (node (node (lf 47830836387863) (lf 900803493190197272) (lf 8560118009296671146032) (lf 47830836387863)) (node (lf 93694038668630720082395158) (lf 7379508364282998194206) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 133055269994707) (lf 1130531059214909452) (lf 133055269994707) (lf 133055269994707)) (node (lf 16175145137) (lf 7231952413996934955016) (lf 16175145137) (lf 16175145137))) (node (node (lf 999886538786652302) (lf 1008918473160097859) (lf 1062957271447437380) (lf 999886538786652302)) (node (lf 1400987) (lf 9371810775139363586092) (lf 1400987) (lf 1400987)) (node (lf 12765570287955020955674) (lf 828752501791981604) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1711431637323710524) (lf 7305739392490930634764) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 3154485291) (lf 7084369463003828371480) (lf 3154485291) (lf 3154485291)) (node (lf 15369576645) (lf 7896107282434980642868) (lf 15369576645) (lf 15369576645)) (node (lf 1925351) (lf 138001058037816) (lf 1925351) (lf 1925351)) (node (lf 3391789) (lf 828743701202665492) (lf 3391789) (lf 3391789)))) (node (node (node (lf 112711552966797) (lf 3211625) (lf 1107975676206186532) (lf 112711552966797)) (node (lf 132504104607919) (lf 7527136358968959959068) (lf 132504104607919) (lf 132504104607919)) (node (lf 8117504253868195217548) (lf 1130480481410842632) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 6051198663690790535176) (lf 1957999) (lf 1957999))) (node (node (lf 1677910037) (lf 1008892084880957468) (lf 8560226095687728234544) (lf 1677910037)) (node (lf 7010591510958326464662) (lf 7822284265248361283614) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364884) (lf 137998239465486) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724904574675183108148) (lf 891787498916200456) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 794649) (lf 6346382606463792283672) (lf 8781695123058330501190) (lf 794649)) (node (lf 12953559213) (lf 6715425586424339398702) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 1130537657895387172) (lf 1810525) (lf 1810525)) (node (lf 1974465) (lf 8707908114877520871436) (lf 1974465) (lf 1974465))) (node (node (lf 90673421238059478307651596) (lf 7896107267041817853976) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120453701) (lf 7822284278442500816950) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 138001863344196) (lf 15638241445) (lf 15638241445)) (node (lf 3473719) (lf 6493992586751244533782) (lf 3473719) (lf 3473719)))) (node (node (node (lf 106505) (lf 3277173) (lf 7231952430489609371686) (lf 106505)) (node (lf 64324987412517) (lf 7896161312436369653788) (lf 64324987412517) (lf 64324987412517)) (node (lf 1071978771065159878) (lf 1130512367248523272) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17114718383) (lf 6125057697579801018376) (lf 17114718383) (lf 17114718383))) (node (node (lf 5973155865) (lf 963864884029186092) (lf 8560172056890246201400) (lf 5973155865)) (node (lf 4362543129) (lf 7896161313535881281566) (lf 4362543129) (lf 4362543129)) (node (lf 122609976533143) (lf 882786895388696596) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783987) (lf 8781695088973470040072) (lf 17114783987) (lf 17114783987))) (node (node (lf 30239724199943) (lf 7084261376612771282968) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575607) (lf 7896071250339426730030) (lf 12953575607) (lf 12953575607)) (node (lf 14832738461) (lf 1130531060959739942) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 8707908115977032499214) (lf 3482023) (lf 3482023))) (node (node (lf 8707709976289488437388) (lf 9371954879332323426328) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333810761) (lf 7527172407557188288576) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798631) (lf 1062958374113345606) (lf 7986798631) (lf 7986798631)) (node (lf 3342661) (lf 9076861016248450646038) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1613989) (lf 3490133) (lf 9002803831672416895012) (lf 1613989)) (node (lf 8781505959783715651750) (lf 7822194192156302082076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1044949476249731208) (lf 9372026958916594040896) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175145161) (lf 138005219033176) (lf 16175145161) (lf 16175145161))) (node (node (lf 10537345173) (lf 3383707) (lf 1044926379995103270) (lf 10537345173)) (node (lf 6936804533563976614036) (lf 9371720695450234617886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206729) (lf 1130494775330652172) (lf 15101206729) (lf 15101206729)) (node (lf 132507192074449) (lf 9002758780282980319240) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 121506572181645) (lf 918839882200670272) (lf 9076861034940148318264) (lf 121506572181645)) (node (lf 1564861) (lf 8855247897879028072492) (lf 1564861) (lf 1564861)) (node (lf 12691792317210438467608) (lf 85222218203158) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16443580601) (lf 8707601870102859120652) (lf 16443580601) (lf 16443580601))) (node (node (lf 3288637449) (lf 7822203197156533583896) (lf 3288637449) (lf 3288637449)) (node (lf 614467) (lf 7822239241346715402292) (lf 614467) (lf 614467)) (node (lf 6510288977) (lf 1130533260654116912) (lf 6510288977) (lf 6510288977)) (node (lf 3473695) (lf 9002758786880050085908) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13490135177) (lf 3318163) (lf 8560181053094384680996) (lf 13490135177)) (node (lf 4362477613) (lf 7822230220953321111580) (lf 4362477613) (lf 4362477613)) (node (lf 100344237589254090412032012) (lf 8855446073854818779212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057873101) (lf 5460866824533992112136) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 84022336846697872777953286) (lf 1008889885857701912) (lf 7674728336952530599984) (lf 84022336846697872777953286)) (node (lf 93696104730989123407757334) (lf 8264952079822667284510) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327403610133) (lf 1098963530625744908) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913395) (lf 8560117987306438590472) (lf 7986913395) (lf 7986913395))) (node (node (lf 253981) (lf 963886874261880899) (lf 9003056050843736145988) (lf 253981)) (node (lf 1548349) (lf 7822338316140471222316) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 891802896575283236) (lf 2056413) (lf 2056413)) (node (lf 1720444884563640382) (lf 8707691942095406694412) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 15772000427) (lf 8264961083723387158552) (lf 15772000427) (lf 15772000427)) (node (lf 1026937276964864197) (lf 8265060178308352278580) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1876069) (lf 1130533261190987832) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 9002839851673342902292) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11745353871) (lf 3244397) (lf 9003074047650059616292) (lf 11745353871)) (node (lf 1080969475564880044) (lf 8855301932278463594524) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8707854109071898083468) (lf 698140414741495816) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503584176538450182190) (lf 7231790284410349322248) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1677910025) (lf 810734798842003486) (lf 1062946276331159600) (lf 1677910025)) (node (lf 9076653869361651826838) (lf 9371810767442782191646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 1071941932995690510) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 9002902895471056437256) (lf 16443547829) (lf 16443547829))) (node (node (lf 319523) (lf 7084252369413516525592) (lf 1098992666073038928) (lf 319523)) (node (lf 12684992669) (lf 8264952088618760306734) (lf 12684992669) (lf 12684992669)) (node (lf 6510321693) (lf 1130500274633703462) (lf 6510321693) (lf 6510321693)) (node (lf 3162371) (lf 6789140487533087719438) (lf 3162371) (lf 3162371))) (node (node (lf 130304007577771) (lf 7822338305145354944536) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933703852103) (lf 7527172402059630149686) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547845) (lf 1130533261996294212) (lf 16443547845) (lf 16443547845)) (node (lf 3522875) (lf 8560027923010472411158) (lf 3522875) (lf 3522875)))) (node (node (node (lf 663565) (lf 3211639) (lf 8560118003799113007142) (lf 663565)) (node (lf 64325255864341) (lf 8265105201110486532124) (lf 64325255864341) (lf 64325255864341)) (node (lf 1071978771065127054) (lf 85221278679048) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129856946257) (lf 7305649318299359805448) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101715094462601) (lf 864786790463569966) (lf 891813887195267128) (lf 101715094462601)) (node (lf 106115288719513) (lf 8265105202209998159902) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108007568553951382) (lf 1130517865612050452) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114783959) (lf 9076861008551869251592) (lf 17114783959) (lf 17114783959))) (node (node (lf 12215238823) (lf 7895918115857467949080) (lf 12215238823) (lf 12215238823)) (node (lf 12819292335) (lf 7822320302841473335342) (lf 12819292335) (lf 12819292335)) (node (lf 8523620447) (lf 1130534359494672422) (lf 8523620447) (lf 8523620447)) (node (lf 3522833) (lf 6493992585651732906004) (lf 3522833) (lf 3522833))) (node (node (lf 61026049810471) (lf 6641539521041959993372) (lf 61026049810471) (lf 61026049810471)) (node (lf 99135164195684672269221896) (lf 8855337980866691924032) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 114359611883600) (lf 15638257863) (lf 15638257863)) (node (lf 3293511) (lf 7305658340891777351716) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548871) (lf 3293515) (lf 8781397866791225835556) (lf 548871)) (node (lf 91277957943850287122169870) (lf 7822131141761518780444) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 110514274869385) (lf 8855355995265201438784) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 1130533262801600592) (lf 16577781927) (lf 16577781927))) (node (node (lf 663601) (lf 3449251) (lf 7305793449980110340134) (lf 663601)) (node (lf 93091568025196665124454420) (lf 9372026939125384740892) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5436448841) (lf 1130533257969762312) (lf 5436448841) (lf 5436448841)) (node (lf 62129722695761) (lf 9002749773083725561864) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 828746454143238280) (lf 900818886352986164) (lf 936849883469054008) (lf 828746454143238280)) (node (lf 12416622745) (lf 9372026940224896368670) (lf 12416622745) (lf 12416622745)) (node (lf 48934106603545) (lf 1062934734143586324) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310421687) (lf 6789068428839538032652) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3288653861) (lf 7084324427007554584600) (lf 3288653861) (lf 3288653861)) (node (lf 17114325151) (lf 8265060175009817395246) (lf 17114325151) (lf 17114325151)) (node (lf 15101321431) (lf 882802294390292528) (lf 15101321431) (lf 15101321431)) (node (lf 3162391) (lf 738671708655091732) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 828752497295687716) (lf 4764803079)) (node (lf 1450033) (lf 6641611578635998052380) (lf 1450033) (lf 1450033)) (node (lf 1925323) (lf 8265096218100487585864) (lf 1925323) (lf 1925323)) (node (lf 15906726091) (lf 1099005862830047336) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136316053) (lf 3539327) (lf 9076843010646034153510) (lf 117110136316053)) (node (lf 9002857885867424645268) (lf 7527055295275178770462) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132506252353741) (lf 882790748511567884) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177961) (lf 7674638242969750470664) (lf 16175177961) (lf 16175177961))) (node (node (lf 8117414155484147122316) (lf 1144019866924638272) (lf 8707755023276515573828) (lf 8117414155484147122316)) (node (lf 1564851) (lf 8855256905078282829868) (lf 1564851) (lf 1564851)) (node (lf 761883) (lf 1130533258909286422) (lf 761883) (lf 761883)) (node (lf 2056427) (lf 7674638245168773726220) (lf 2056427) (lf 2056427))) (node (node (lf 3825606665) (lf 7084360455804573614104) (lf 3825606665) (lf 3825606665)) (node (lf 11953940561512800755778) (lf 7527136372163099492404) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 942181) (lf 882806692436803640) (lf 942181) (lf 942181)) (node (lf 3227943) (lf 7674638249566820237332) (lf 3227943) (lf 3227943)))) (node (node (node (lf 3020136461) (lf 3490145) (lf 8707800041680603316260) (lf 3020136461)) (node (lf 7583703085) (lf 7379517370382741323804) (lf 7583703085) (lf 7583703085)) (node (lf 130306155323595) (lf 9371954912317672259668) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057627309) (lf 7674476113383164837896) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118209782210711) (lf 864776894657355804) (lf 7674737344151785357360) (lf 118209782210711)) (node (lf 101717107859607) (lf 7527091324072197799966) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974708232082422267924) (lf 792718756098211854) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577880243) (lf 7305793433487435923464) (lf 16577880243) (lf 16577880243))) (node (node (lf 794655) (lf 1008923970718318659) (lf 8560226107782356140102) (lf 794655)) (node (lf 4094074925) (lf 8855392013067104190508) (lf 4094074925) (lf 4094074925)) (node (lf 1826971) (lf 137999715860516) (lf 1826971) (lf 1826971)) (node (lf 9408965512754617893054) (lf 882782498684698636) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 26941055082509) (lf 7822284261949826400280) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821732469624815622) (lf 8855392017465150701620) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 891820488761327684) (lf 7315693637) (lf 7315693637)) (node (lf 3391797) (lf 8560172037099036901396) (lf 3391797) (lf 3391797)))) (node (node (node (lf 5435940877) (lf 3285391) (lf 7231916401692590342182) (lf 5435940877)) (node (lf 12282405043) (lf 8855337961075482624028) (lf 12282405043) (lf 12282405043)) (node (lf 14027382927) (lf 792718755695558664) (lf 14027382927) (lf 14027382927)) (node (lf 17114734831) (lf 9002677715489687502856) (lf 17114734831) (lf 17114734831))) (node (node (lf 1677893641) (lf 963857187447529502) (lf 8781695110963702595632) (lf 1677893641)) (node (lf 31339772813337) (lf 8855337962174994251806) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038939215151174) (lf 1130493676355878932) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975162423) (lf 9076734907762302648328) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10773348927599370608674) (lf 8264843990133075312664) (lf 1099005860212703320) (lf 10773348927599370608674)) (node (lf 8523358271) (lf 7822239238048180518958) (lf 8523358271) (lf 8523358271)) (node (lf 6241755165) (lf 891803996086911014) (lf 6241755165) (lf 6241755165)) (node (lf 3285391) (lf 7674674275065304383502) (lf 3285391) (lf 3285391))) (node (node (lf 130304812916909) (lf 8265096191712208519192) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729259986953) (lf 8855355989767643299894) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 936857579513495579) (lf 7449944167) (lf 7449944167)) (node (lf 3522881) (lf 828744800714293270) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1351817) (lf 3457357) (lf 7231916400593078714404) (lf 1351817)) (node (lf 105015240155303) (lf 9371657643955939688476) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035269) (lf 8855392024062220468288) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129454243913) (lf 127553751547992) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 29139004465171) (lf 3391869) (lf 9002893904764476096550) (lf 29139004465171)) (node (lf 99517816152213) (lf 7084324430306089467934) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192777) (lf 1130537656016338952) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992432) (lf 7231871349203642138632) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 237595) (lf 1080962874132160564) (lf 9002947957855609290808) (lf 237595)) (node (lf 499755) (lf 8264925065921484406828) (lf 499755) (lf 499755)) (node (lf 53332287332425) (lf 1130537656821645332) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577896681) (lf 6493992581253686394892) (lf 16577896681) (lf 16577896681))) (node (node (lf 3825606695) (lf 8855211858086892765208) (lf 3825606695) (lf 3825606695)) (node (lf 12953575601) (lf 9371900848231422787630) (lf 12953575601) (lf 12953575601)) (node (lf 17114587351) (lf 936845489918836784) (lf 17114587351) (lf 17114587351)) (node (lf 3440925) (lf 6494001592850987663380) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764917767) (lf 3293529) (lf 9076626836764408348708) (lf 4764917767)) (node (lf 62125695688749) (lf 7822203199355556839452) (lf 62125695688749) (lf 62125695688749)) (node (lf 59928551710733) (lf 9371954905720602493000) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742797) (lf 1130534364192292972) (lf 7315742797) (lf 7315742797))) (node (node (lf 14295670933) (lf 810731500307120152) (lf 7305739412282139934768) (lf 14295670933)) (node (lf 65424767508503) (lf 8855220868584682405918) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430150867) (lf 85221547114508) (lf 14430150867) (lf 14430150867)) (node (lf 16175177905) (lf 8781442887394336833544) (lf 16175177905) (lf 16175177905))) (node (node (lf 86441664369572064459407374) (lf 1080973869248479299) (lf 8707800059272789360708) (lf 86441664369572064459407374)) (node (lf 1466539) (lf 7896071249239915102252) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 1130494776941264932) (lf 680011) (lf 680011)) (node (lf 208914994790460) (lf 9002803818478277361676) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10920940896786848202760) (lf 8264952076524132401176) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 125907840344261) (lf 8855301945472603127860) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 936849887965347896) (lf 1892581) (lf 1892581)) (node (lf 3457321) (lf 7231952420594004721684) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11611119757) (lf 3260771) (lf 1044925280483475492) (lf 11611119757)) (node (lf 7583834161) (lf 8855256896282189807644) (lf 7583834161) (lf 7583834161)) (node (lf 130306155323533) (lf 138002668584987) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080994218401956012) (lf 639585919782993928) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 963870386419859607) (lf 954848888547205148) (lf 9002902917461288992816) (lf 963870386419859607)) (node (lf 135801968418967) (lf 9371765731446508404766) (lf 135801968418967) (lf 135801968418967)) (node (lf 134705007206597) (lf 1130512367651176462) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852679221) (lf 8707745983091911983112) (lf 7852679221) (lf 7852679221))) (node (node (lf 794653) (lf 1144037459110920259) (lf 1062958370959065158) (lf 794653)) (node (lf 499757) (lf 9371909854331165917228) (lf 499757) (lf 499757)) (node (lf 2056395) (lf 1130533259848810532) (lf 2056395) (lf 2056395)) (node (lf 17114734785) (lf 8560181039900245147660) (lf 17114734785) (lf 17114734785))) (node (node (lf 90671650296583557193433100) (lf 9371810764144247308312) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15503909063) (lf 9371954894725486215220) (lf 15503909063) (lf 15503909063)) (node (lf 15906709733) (lf 1130517868833275972) (lf 15906709733) (lf 15906709733)) (node (lf 3359031) (lf 8707908119275567382548) (lf 3359031) (lf 3359031)))) (node (node (node (lf 401423) (lf 3482023) (lf 8560081975002093977638) (lf 401423)) (node (lf 1482805) (lf 8265060165114212745244) (lf 1482805) (lf 1482805)) (node (lf 16040681615) (lf 882790748243132424) (lf 16040681615) (lf 16040681615)) (node (lf 16040943791) (lf 675614716802023432) (lf 16040943791) (lf 16040943791))) (node (node (lf 48932092846101) (lf 864785690951942188) (lf 7305793459875714990136) (lf 48932092846101)) (node (lf 4362543157) (lf 8265060166213724373022) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038389123694614) (lf 1130500273425743892) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13798732086116386258998) (lf 1098953083654438920) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 125356406571173) (lf 6420178589958019465240) (lf 9003074085033454960744) (lf 125356406571173)) (node (lf 4228243487) (lf 7379562416274619760686) (lf 4228243487) (lf 4228243487)) (node (lf 15101304989) (lf 91269867700262) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 8707745986390446866446) (lf 3350935) (lf 3350935))) (node (node (lf 8707655931444491223180) (lf 8855401009271242670104) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745221) (lf 8855401025763917086774) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 138001997561926) (lf 7986864231) (lf 7986864231)) (node (lf 3227973) (lf 8560181045397803286550) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1613965) (lf 3391829) (lf 8560081973902582349860) (lf 1613965)) (node (lf 131403519221903) (lf 7084324429206577840156) (lf 131403519221903) (lf 131403519221903)) (node (lf 936859236700815496) (lf 9371909865326282195008) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638257865) (lf 138004682096728) (lf 15638257865) (lf 15638257865))) (node (node (lf 10182981046451145187346) (lf 3506557) (lf 936839987864404006) (lf 10182981046451145187346)) (node (lf 134702591025317) (lf 7895981169550786134046) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432137) (lf 698139315498287116) (lf 14027432137) (lf 14027432137)) (node (lf 132507192107241) (lf 8560036922513145774088) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1286173) (lf 1008906378532118582) (lf 8707908139066776682552) (lf 1286173)) (node (lf 516123) (lf 7527082324569524437036) (lf 516123) (lf 516123)) (node (lf 103971162662587912732344344) (lf 882790749182656534) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16577798329) (lf 7674584201973245181964) (lf 16577798329) (lf 16577798329))) (node (node (lf 7046897703) (lf 7084333434206809341976) (lf 7046897703) (lf 7046897703)) (node (lf 869299194305118384) (lf 8855446057362144362542) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17114587295) (lf 1044931880975925296) (lf 17114587295) (lf 17114587295)) (node (lf 3359007) (lf 7674593213570546450452) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4899151881) (lf 3440987) (lf 8560172045895129923620) (lf 4899151881)) (node (lf 4362477615) (lf 9371729701549977747484) (lf 4362477615) (lf 4362477615)) (node (lf 59929625468997) (lf 8265105227498765598796) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722466349) (lf 1130538762238869612) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47832447000599) (lf 918817891968114712) (lf 8781478938181588418608) (lf 47832447000599)) (node (lf 93696104730989123407855654) (lf 7527082316872943042590) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 1062934733606715404) (lf 1744981) (lf 1744981)) (node (lf 132506789224625) (lf 7305739390291907379208) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 999903581552459926) (lf 1080976068271767619) (lf 1098986069003272260) (lf 999903581552459926)) (node (lf 2056363) (lf 7527172396562072010796) (lf 2056363) (lf 2056363)) (node (lf 1827037) (lf 1130504672546062372) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 7674674273965792755724) (lf 2089087) (lf 2089087))) (node (node (lf 3154468875) (lf 7379517368183718068248) (lf 3154468875) (lf 3154468875)) (node (lf 125908377247941) (lf 8265042163909842763828) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 1044936279022436408) (lf 1990887) (lf 1990887)) (node (lf 3440941) (lf 8560117993903508357140) (lf 3440941) (lf 3440941)))) (node (node (node (lf 112161730035853) (lf 3309929) (lf 8707908128071660404772) (lf 112161730035853)) (node (lf 132504104607917) (lf 7822284264148849655836) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707800064226900869260) (lf 698136016694919176) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826572574827) (lf 6124985639985762959368) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 13745439023113) (lf 1080949679992627228) (lf 8707800048277673082928) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 7896071241543333707806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098995421161226388) (lf 1044920335231418382) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662549) (lf 8560181037701221892104) (lf 16443662549) (lf 16443662549))) (node (node (lf 6510092313) (lf 6420169582758764707864) (lf 9076861042636729712710) (lf 6510092313)) (node (lf 12953559197) (lf 7084360467899201519662) (lf 12953559197) (lf 12953559197)) (node (lf 6510321749) (lf 1107975678689460260) (lf 6510321749) (lf 6510321749)) (node (lf 1843393) (lf 9076861010750892507148) (lf 1843393) (lf 1843393))) (node (node (lf 90673421238059478307602444) (lf 8265042148516679974936) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933166964805) (lf 8265006136212335362102) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 1044942876092203076) (lf 16443613413) (lf 16443613413)) (node (lf 3359035) (lf 7305649325995941199894) (lf 3359035) (lf 3359035)))) (node (node (node (lf 3288440841) (lf 3309941) (lf 7305739406784581795878) (lf 3288440841)) (node (lf 64324987412501) (lf 8265096193911231774748) (lf 64324987412501) (lf 64324987412501)) (node (lf 999913480043151502) (lf 936833943771676680) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9372026984762366017710) (lf 6493992579054663139336) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 48932092846089) (lf 1008900880973979692) (lf 8707746009480191049784) (lf 48932092846089)) (node (lf 106115288719541) (lf 8265096195010743402526) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116066455) (lf 882790749048438804) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 9003056017858387312648) (lf 16577880279) (lf 16577880279))) (node (node (lf 56628540203047) (lf 7379409281792660979736) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575599) (lf 8265006131814288850990) (lf 12953575599) (lf 12953575599)) (node (lf 1008927826794610844) (lf 1062940781927301158) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3514795) (lf 9076861011850404134926) (lf 3514795) (lf 3514795))) (node (node (lf 1433647) (lf 9372026936926361485336) (lf 1433647) (lf 1433647)) (node (lf 48933703852041) (lf 7822320312737077985344) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 1130533262130511942) (lf 6912794663) (lf 6912794663)) (node (lf 3162439) (lf 6494001601647080685604) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 882795696851353736) (lf 3359063) (lf 9076590807967389319204) (lf 882795696851353736)) (node (lf 8781442908838841073806) (lf 7895981168451274506268) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1663051) (lf 7822338331533634011208) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 1062977065811017832) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 99516339658901) (lf 3408255) (lf 1098969576328855590) (lf 99516339658901)) (node (lf 9002857885867424759972) (lf 6641611579735509680158) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948553) (lf 792718755963994124) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074417) (lf 9076545756577952743432) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 846763051944411276) (lf 954868679756505152) (lf 9076897063737167347768) (lf 846763051944411276)) (node (lf 1548467) (lf 9371756731943835041836) (lf 1548467) (lf 1548467)) (node (lf 12691792317210304249880) (lf 137998776336406) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1908921) (lf 6494001588452941152268) (lf 1908921) (lf 1908921))) (node (node (lf 7046832165) (lf 7895990173451506008088) (lf 7046832165) (lf 7046832165)) (node (lf 680003) (lf 8264961099116549947444) (lf 680003) (lf 680003)) (node (lf 12986944728738600517712) (lf 1130534360165761072) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490079) (lf 9076545763175022510100) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13423018121) (lf 3375457) (lf 9002902910864219226148) (lf 13423018121)) (node (lf 401453) (lf 8264952078723155656732) (lf 401453) (lf 401453)) (node (lf 100344827885064449117683724) (lf 9371954907919625748556) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057873069) (lf 6051162634893771505672) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 84023517546404981246148614) (lf 1080947480969371672) (lf 882802289893998640) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 8855247890182446678046) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327135043605) (lf 1107970729880502284) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 8707691939896383438856) (lf 16577896691) (lf 16577896691))) (node (node (lf 4362330141) (lf 1008922871206674467) (lf 9076843027138708570180) (lf 4362330141)) (node (lf 4362575925) (lf 7896125292435443646508) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 1130512369127571492) (lf 1810587) (lf 1810587)) (node (lf 1720444884563509310) (lf 8781478918390379118604) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 15772016811) (lf 8855256894083166552088) (lf 15772016811) (lf 15772016811)) (node (lf 1630279) (lf 8855355988668131672116) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 1130534360702631992) (lf 7315726437) (lf 7315726437)) (node (lf 3408175) (lf 9076626827968315326484) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11678236815) (lf 3309933) (lf 9076861023945032040484) (lf 11678236815)) (node (lf 131954281685166) (lf 9371810766343270563868) (lf 131954281685166) (lf 131954281685166)) (node (lf 14027415751) (lf 738675560167014408) (lf 14027415751) (lf 14027415751)) (node (lf 16175194347) (lf 7305577260705321746440) (lf 16175194347) (lf 16175194347))) (node (node (lf 3825410071) (lf 864777994370547742) (lf 1071953475720118320) (lf 3825410071)) (node (lf 9076653868811560468630) (lf 7527172388865490616350) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254343) (lf 1130534357884059662) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443416757) (lf 9076689871766028861448) (lf 16443416757) (lf 16443416757))) (node (node (lf 352291) (lf 7379400274593406222360) (lf 8707908152260916215888) (lf 352291)) (node (lf 1564735) (lf 8855247898978539700270) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 828753601303609382) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 7674584203072756809742) (lf 3187075) (lf 3187075))) (node (node (lf 103915728511141) (lf 7896125281440327368728) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874311) (lf 8265042165009354391606) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 1071964473856475204) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 9076536757075279380502) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5436219405) (lf 3252619) (lf 8707691956389057855526) (lf 5436219405)) (node (lf 64324987297813) (lf 8855401011470265925660) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071978770662473870) (lf 137997836812296) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856946225) (lf 7674584199774221926408) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 101715094446217) (lf 918829986596020270) (lf 8560181064089500958776) (lf 101715094446217)) (node (lf 12953526455) (lf 8855401012569777553438) (lf 12953526455) (lf 12953526455)) (node (lf 1108003719927611542) (lf 85222083985428) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114783927) (lf 9076897037348888281096) (lf 17114783927) (lf 17114783927))) (node (node (lf 126456052433063) (lf 8264852997332330070040) (lf 126456052433063) (lf 126456052433063)) (node (lf 12819292319) (lf 7896107279136445759534) (lf 12819292319) (lf 12819292319)) (node (lf 6510338079) (lf 1098969578946330662) (lf 6510338079) (lf 6510338079)) (node (lf 3178773) (lf 6789140490831622602772) (lf 3178773) (lf 3178773))) (node (node (lf 61026049777679) (lf 6715326497336932417564) (lf 61026049777679) (lf 61026049777679)) (node (lf 99135754491495030974873608) (lf 9371846814931498893376) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638257831) (lf 138002668650576) (lf 15638257831) (lf 15638257831)) (node (lf 3342663) (lf 7674593222366639472676) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3375437) (lf 9002758795676143108132) (lf 9518817198302440800262)) (node (lf 91277957943850287122137102) (lf 7895918118056491204636) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107132035271) (lf 9371864829330008408128) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 1130534362313244752) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389090457404407816) (lf 3187075) (lf 7674728331454972461094) (lf 10035389090457404407816)) (node (lf 93091568025198314593222676) (lf 6420241643651337650206) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62128917192781) (lf 1071941932593037320) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695729) (lf 9076536749378697986056) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101165338640520) (lf 918833285130903604) (lf 8560226100085774745656) (lf 101165338640520)) (node (lf 12953526425) (lf 7084333445201925619756) (lf 12953526425) (lf 12953526425)) (node (lf 53332287348809) (lf 1071941933398343700) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310323383) (lf 7231790286609372577804) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3825524773) (lf 7527046284777389129752) (lf 3825524773) (lf 3825524773)) (node (lf 1581121) (lf 7896161322331974303790) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 1130511270421233712) (lf 1843423) (lf 1843423)) (node (lf 3277079) (lf 8560027921910960783380) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1543626759) (lf 3178841) (lf 8560118002699601379364) (lf 1543626759)) (node (lf 3288719405) (lf 6715398554930970476572) (lf 3288719405) (lf 3288719405)) (node (lf 1679437) (lf 8855392028460266979400) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 1130537662458789992) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12147990677) (lf 702645109250031640) (lf 9076861025044543668262) (lf 12147990677)) (node (lf 1499191) (lf 7822203200455068467230) (lf 1499191) (lf 1499191)) (node (lf 1080987069898653896) (lf 1130512367516958732) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057856721) (lf 792708307113869320) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302559) (lf 954873077803057187) (lf 9002902928456405270596) (lf 1302559)) (node (lf 1564843) (lf 7379562415175108132908) (lf 1564843) (lf 1564843)) (node (lf 778323) (lf 1098963531296833558) (lf 778323) (lf 778323)) (node (lf 7852630109) (lf 792710506137124876) (lf 7852630109) (lf 7852630109))) (node (node (lf 7046897713) (lf 7379508360984463310872) (lf 7046897713) (lf 7046897713)) (node (lf 11953940565910847266882) (lf 7822284277342989189172) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 876647) (lf 1130511270958104632) (lf 876647) (lf 876647)) (node (lf 3309863) (lf 792714904183635988) (lf 3309863) (lf 3309863)))) (node (node (node (lf 5167620109) (lf 3514795) (lf 8781587017975575740452) (lf 5167620109)) (node (lf 532529) (lf 7527091322972686172188) (lf 532529) (lf 532529)) (node (lf 130306155323589) (lf 8855446079352376918102) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 630578720528236552) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100066162573463) (lf 864776894858919964) (lf 891809489148756016) (lf 100066162573463)) (node (lf 135802102669479) (lf 7822239229252087496734) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726246480931749908) (lf 828747553117241358) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16309182643) (lf 7674728314962298044424) (lf 16309182643) (lf 16309182643))) (node (node (lf 6510092319) (lf 1080981565829988419) (lf 8707800060372300988486) (lf 6510092319)) (node (lf 4094074909) (lf 9371900847131911159852) (lf 4094074909) (lf 4094074909)) (node (lf 1728715) (lf 1044925283906158628) (lf 1728715) (lf 1728715)) (node (lf 2089201) (lf 8560172032700990390284) (lf 2089201) (lf 2089201))) (node (node (lf 59926672416805) (lf 7896071238244798824472) (lf 59926672416805) (lf 59926672416805)) (node (lf 12027736550504384708614) (lf 9371900851529957670964) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564549) (lf 1130512371275055172) (lf 7852564549) (lf 7852564549)) (node (lf 3424565) (lf 891794095985967124) (lf 3424565) (lf 3424565)))) (node (node (node (lf 122889) (lf 3375473) (lf 7305703377987562766374) (lf 122889)) (node (lf 16308936883) (lf 9371846795140289593372) (lf 16308936883) (lf 16308936883)) (node (lf 14966988943) (lf 1130500272620437512) (lf 14966988943) (lf 14966988943)) (node (lf 16175194287) (lf 9076464691784659927048) (lf 16175194287) (lf 16175194287))) (node (node (lf 3825410069) (lf 1008893184392585246) (lf 9003056039848619868208) (lf 3825410069)) (node (lf 4362543159) (lf 9371846796239801221150) (lf 4362543159) (lf 4362543159)) (node (lf 103366625961301253300994070) (lf 747682760227078164) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975031351) (lf 1044909887320686600) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12148121765) (lf 8855139800492854706200) (lf 1108013059601662040) (lf 12148121765)) (node (lf 4228309039) (lf 8264961095818015064110) (lf 4228309039) (lf 4228309039)) (node (lf 761885) (lf 1130512369261789222) (lf 761885) (lf 761885)) (node (lf 3293443) (lf 828740402667782158) (lf 3293443) (lf 3293443))) (node (node (lf 130304007577741) (lf 8855392002071987912728) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933703852101) (lf 8265096208204882935862) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986815079) (lf 1130517868967493702) (lf 7986815079) (lf 7986815079)) (node (lf 3547567) (lf 8707691947592964833302) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1613961) (lf 3490125) (lf 7305703376888051138596) (lf 1613961)) (node (lf 97318524477583) (lf 6420241642551826022428) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455598217) (lf 9371900858127027437632) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584161865) (lf 138004279394392) (lf 7584161865) (lf 7584161865))) (node (node (lf 29139004497941) (lf 3416479) (lf 891803991590617126) (lf 29139004497941)) (node (lf 134702322573461) (lf 7379472335485979164702) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223433) (lf 1107970729612066824) (lf 6510223433) (lf 6510223433)) (node (lf 13577312605488510795824) (lf 7305658325498614562824) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 253979) (lf 1144013269854871604) (lf 1044936275599753272) (lf 253979)) (node (lf 499739) (lf 8855220876281263800364) (lf 499739) (lf 499739)) (node (lf 53332287332377) (lf 1107970730417373204) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577896633) (lf 6789140486433576091660) (lf 16577896633) (lf 16577896633))) (node (node (lf 3288653833) (lf 9371720692151699734552) (lf 3288653833) (lf 3288653833)) (node (lf 106115557171377) (lf 8265105211006091182126) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967038111) (lf 1130517867491098672) (lf 14967038111) (lf 14967038111)) (node (lf 3473693) (lf 6789149498030877360148) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3342681) (lf 7305793448880598712356) (lf 4765048839)) (node (lf 4362477615) (lf 7895990175650529263644) (lf 4362477615) (lf 4362477615)) (node (lf 59928820162629) (lf 8265096220299510841420) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194661) (lf 1099008061853302892) (lf 7584194661) (lf 7584194661))) (node (node (lf 954862087519273109) (lf 819738699561877528) (lf 7674674293757002055728) (lf 954862087519273109)) (node (lf 65424633258023) (lf 9371729702649489375262) (lf 65424633258023) (lf 65424633258023)) (node (lf 16309199059) (lf 137998105247756) (lf 16309199059) (lf 16309199059)) (node (lf 132507057660081) (lf 9002803816279254106120) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 105014031999119) (lf 954875276826345539) (lf 9002947964452679057476) (lf 105014031999119)) (node (lf 1466523) (lf 8265006130714777223212) (lf 1466523) (lf 1466523)) (node (lf 679963) (lf 792723704772952100) (lf 679963) (lf 679963)) (node (lf 208914994659388) (lf 9076590794773249785868) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 10920940896786848186376) (lf 8855247886883911794712) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 13758963909) (lf 9371810779537410097204) (lf 13758963909) (lf 13758963909)) (node (lf 1925349) (lf 1130517868027969592) (lf 1925349) (lf 1925349)) (node (lf 3522857) (lf 7305739396888977145876) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13758603405) (lf 3309923) (lf 1062939679261392932) (lf 13758603405)) (node (lf 106114751783085) (lf 9371765730346996776988) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306960629901) (lf 16845045787) (lf 130306960629901) (lf 130306960629901)) (node (lf 1067481769849749676) (lf 8707502788712033533960) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117659959279767) (lf 963856087935901724) (lf 9076689893756261417008) (lf 117659959279767)) (node (lf 105015642742935) (lf 7379562407478526738462) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653364932) (lf 936833944174329870) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852564533) (lf 9076680864566774104072) (lf 7852564533) (lf 7852564533))) (node (node (lf 6510092317) (lf 1144046255204073539) (lf 1098987168514900038) (lf 6510092317)) (node (lf 499741) (lf 8855446056262632734764) (lf 499741) (lf 499741)) (node (lf 1663131) (lf 1071946881670430756) (lf 1663131) (lf 1663131)) (node (lf 17114603713) (lf 8707800028486463782924) (lf 17114603713) (lf 17114603713))) (node (node (lf 90673421238059478307651620) (lf 7527172385566955733016) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 126458200129735) (lf 7379562420672666271798) (lf 126458200129735) (lf 126458200129735)) (node (lf 16443580645) (lf 107758045659163) (lf 16443580645) (lf 16443580645)) (node (lf 3408183) (lf 9003056024455457079316) (lf 3408183) (lf 3408183)))) (node (node (node (lf 663567) (lf 3539313) (lf 9002803832771928522790) (lf 663567)) (node (lf 31339638579237) (lf 8855355975473992138780) (lf 31339638579237) (lf 31339638579237)) (node (lf 14966907023) (lf 1130511267736879112) (lf 14966907023) (lf 14966907023)) (node (lf 17114718439) (lf 8559964864919107715080) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825410057) (lf 954857684640227372) (lf 7674728341350577111096) (lf 3825410057)) (node (lf 35737953542169) (lf 8855355976573503766558) (lf 35737953542169) (lf 35737953542169)) (node (lf 118211661586583) (lf 828747553519894548) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798700558169410289718) (lf 1107960283043397640) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1368103) (lf 6641539518842936737816) (lf 9076861061328427384936) (lf 1368103)) (node (lf 8523341871) (lf 7527136368864564609070) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 137999850078246) (lf 14832804045) (lf 14832804045)) (node (lf 3416479) (lf 1062927584633487374) (lf 3416479) (lf 3416479))) (node (node (lf 8707709976289488486540) (lf 9371909843336049639448) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933166948361) (lf 8855446061760190873654) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 1044943975603830854) (lf 7449927751) (lf 7449927751)) (node (lf 3260741) (lf 1062931982679998486) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1351829) (lf 3424597) (lf 8707655926492527198244) (lf 1351829)) (node (lf 131403384938639) (lf 7379472334386467536924) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044945627757707400) (lf 8855446067257749012544) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175145189) (lf 138005084799064) (lf 16175145189) (lf 16175145189))) (node (node (lf 10182981059645284720658) (lf 3539325) (lf 8560226090190170095654) (lf 10182981059645284720658)) (node (lf 103915996881045) (lf 8264916051025648255006) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206733) (lf 738675560435449868) (lf 15101206733) (lf 15101206733)) (node (lf 132507192107217) (lf 8707610875103090622472) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1946329101) (lf 900825483422752832) (lf 8781695115361749106744) (lf 1946329101)) (node (lf 417835) (lf 7822230229749414133804) (lf 417835) (lf 417835)) (node (lf 12691792317210438565912) (lf 1130511268676403222) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2007273) (lf 738667310608580620) (lf 2007273) (lf 2007273))) (node (node (lf 7046750217) (lf 7379481339386699038744) (lf 7046750217) (lf 7046750217)) (node (lf 565315) (lf 9371954891426951331886) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 1130531061630828592) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 747678907909849108) (lf 3408159) (lf 3408159)))) (node (node (node (lf 598025) (lf 3473755) (lf 7674737337554715590692) (lf 598025)) (node (lf 62126769446959) (lf 7084360458003596869660) (lf 62126769446959) (lf 62126769446959)) (node (lf 59928551661581) (lf 8855401037858544992332) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315497005) (lf 1130537662861443182) (lf 7315497005) (lf 7315497005))) (node (node (lf 30238650327059) (lf 954846689523949592) (lf 9002839867066505691184) (lf 30238650327059)) (node (lf 93696104730989123407855638) (lf 7822230222052832739358) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610181) (lf 1130533258238197772) (lf 64327403610181) (lf 64327403610181)) (node (lf 16174948529) (lf 7674674271766769500168) (lf 16174948529) (lf 16174948529))) (node (node (lf 999903581552459918) (lf 1144026463994478659) (lf 1107993268392230980) (lf 999903581552459918)) (node (lf 2056347) (lf 7822320301741961707564) (lf 2056347) (lf 2056347)) (node (lf 1810643) (lf 882795697320525860) (lf 1810643) (lf 1810643)) (node (lf 69826975227999) (lf 828739303156154380) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 7181033515) (lf 7822239225953552613400) (lf 7181033515) (lf 7181033515)) (node (lf 14295867589) (lf 8855337974269622157364) (lf 14295867589) (lf 14295867589)) (node (lf 1990891) (lf 1130531062167699512) (lf 1990891) (lf 1990891)) (node (lf 3457325) (lf 8707691946493453205524) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1171471) (lf 3178861) (lf 9003056033251550101540) (lf 1171471)) (node (lf 105564995961004) (lf 7896071240443822080028) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854109071898132620) (lf 698139315229851656) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574767) (lf 6493920521460625080328) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 31337759301653) (lf 1144000075715338268) (lf 9076734929752535203888) (lf 31337759301653)) (node (lf 9076653869361651925142) (lf 8265006123018195828766) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 1130531059349127182) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662517) (lf 8707754990291166740488) (lf 16443662517) (lf 16443662517))) (node (node (lf 794689) (lf 6641530511643681980440) (lf 1044949469739286608) (lf 794689)) (node (lf 12685058221) (lf 7527082325669036064814) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 1130538757407031332) (lf 6510321741) (lf 6510321741)) (node (lf 16175079617) (lf 6789068429939049660430) (lf 16175079617) (lf 16175079617))) (node (node (lf 97318390292645) (lf 8855337958876459368472) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259987013) (lf 8855301946572114755638) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 1130531062973005892) (lf 15906676933) (lf 15906676933)) (node (lf 3391803) (lf 7674584207470803320854) (lf 3391803) (lf 3391803)))) (node (node (node (lf 5435924489) (lf 3342709) (lf 7674674288259443916838) (lf 5435924489)) (node (lf 31339638464533) (lf 8855392004271011168284) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071971074081079438) (lf 1130517864806744072) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1974385) (lf 6789140484234552836104) (lf 1974385) (lf 1974385))) (node (node (lf 84122774184073) (lf 1080958476085649452) (lf 9002893914660080746552) (lf 84122774184073)) (node (lf 101717107974297) (lf 8855392005370522796062) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553951430) (lf 891797948303196180) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880247) (lf 9076842994153359736840) (lf 16577880247) (lf 16577880247))) (node (node (lf 88859811120685952352403462) (lf 7526983234382605828120) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575583) (lf 8855301942174068244526) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 1130533259983028262) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 675621313871790100) (lf 3547567) (lf 3547567))) (node (node (lf 61026184060967) (lf 6346391615862070296604) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874249) (lf 7896107289032050409536) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 1130534361642156102) (lf 16040927463) (lf 16040927463)) (node (lf 3211591) (lf 6789149506826970382372) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1006706695) (lf 3408215) (lf 7231952429390097743908) (lf 1006706695)) (node (lf 8781505959783715651726) (lf 8264916049926136627228) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12175328511995280900106) (lf 8265060189303468556360) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1925227) (lf 1130533264412213352) (lf 1925227) (lf 1925227))) (node (node (lf 117108525703317) (lf 3441023) (lf 1107976775717814310) (lf 117108525703317)) (node (lf 9002857885867424759956) (lf 6715398556030482104350) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16175079633) (lf 1130500272888872972) (lf 16175079633) (lf 16175079633)) (node (lf 16175194321) (lf 6789194527430081380360) (lf 16175194321) (lf 16175194321))) (node (node (lf 990878240020267148) (lf 963875879145463872) (lf 7674737355146901635140) (lf 990878240020267148)) (node (lf 1548459) (lf 7379517379178834346028) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 1044920335768289302) (lf 778333) (lf 778333)) (node (lf 135256306679992) (lf 7305658327697637818380) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 3825508361) (lf 8264925054926368129048) (lf 3825508361) (lf 3825508361)) (node (lf 1613893) (lf 8855256909476329340980) (lf 1613893) (lf 1613893)) (node (lf 15101321425) (lf 1130537658700693552) (lf 15101321425) (lf 15101321425)) (node (lf 3522847) (lf 6789194534027151147028) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006739467) (lf 3408225) (lf 9076689887159191650340) (lf 1006739467)) (node (lf 7583703085) (lf 8855247889082935050268) (lf 7583703085) (lf 7583703085)) (node (lf 100344827939109294114947084) (lf 9372026965513663807564) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 6493884492663606050824) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615985504407) (lf 1143997876692082712) (lf 8560172052492199690288) (lf 100615985504407)) (node (lf 101717107957927) (lf 9371756724247253647390) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632900) (lf 698139315632504846) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662547) (lf 8781478916191355863048) (lf 16443662547) (lf 16443662547))) (node (node (lf 253977) (lf 1008922871206674499) (lf 9076861041537218084932) (lf 253977)) (node (lf 4362575917) (lf 8265060173910305767468) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 936838892849070116) (lf 1827027) (lf 1827027)) (node (lf 1720444884026638398) (lf 9076626823570268815372) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1417261) (lf 9371765728147973521432) (lf 1417261) (lf 1417261)) (node (lf 12027736550504451858498) (lf 9371864822732938641460) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852597349) (lf 1130537659237564472) (lf 7852597349) (lf 7852597349)) (node (lf 3440943) (lf 7305793440084505690132) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1006739465) (lf 3342701) (lf 9003083054849314373668) (lf 1006739465)) (node (lf 131954281685164) (lf 7822320292945868685340) (lf 131954281685164) (lf 131954281685164)) (node (lf 14027415695) (lf 1130493675550572552) (lf 14027415695) (lf 14027415695)) (node (lf 132507192090799) (lf 666607517547266056) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5972893719) (lf 900806791725080606) (lf 1098975073886994480) (lf 5972893719)) (node (lf 1515577) (lf 7822320294045380313118) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 1098963530759962638) (lf 48934106488855) (lf 48934106488855)) (node (lf 1103514964915290292) (lf 936823495189987336) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 417827) (lf 7526974227183351070744) (lf 9076861048134287851600) (lf 417827)) (node (lf 4362592311) (lf 9371756733043346669614) (lf 4362592311) (lf 4362592311)) (node (lf 761941) (lf 1130504672680280102) (lf 761941) (lf 761941)) (node (lf 3195139) (lf 792711605648752654) (lf 3195139) (lf 3195139))) (node (node (lf 97318390243469) (lf 8265060162915189489688) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453641) (lf 8855337975369133785142) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 1130534361507938372) (lf 15369543845) (lf 15369543845)) (node (lf 3375425) (lf 747680007421476886) (lf 3375425) (lf 3375425)))) (node (node (node (lf 401417) (lf 3277175) (lf 8781478932684030279718) (lf 401417)) (node (lf 93089501971846011145191444) (lf 9371909845535072895004) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 1044920334828765192) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 738665111585325064) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 828746454143238280) (lf 1008901980485607470) (lf 8781541992974418231352) (lf 828746454143238280)) (node (lf 12416639129) (lf 9371909846634584522782) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553853078) (lf 137998642118676) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781975) (lf 6051171644292049518604) (lf 16577781975) (lf 16577781975))) (node (node (lf 15436464295) (lf 8855148807692109463576) (lf 15436464295) (lf 15436464295)) (node (lf 17114325175) (lf 8265042160611307880494) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 1130537658029604902) (lf 8523604055) (lf 8523604055)) (node (lf 3195157) (lf 7231862348601457147924) (lf 3195157) (lf 3195157))) (node (node (lf 91276186993368266130636814) (lf 7084261378811794538524) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 99135754527527676485861384) (lf 7822338327135587500096) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911047) (lf 1044949473161969744) (lf 16040911047) (lf 16040911047)) (node (lf 3424585) (lf 747687704002871332) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 1155209) (lf 3391821) (lf 9076545771971115532324) (lf 1155209)) (node (lf 97318524510375) (lf 8264852999531353325596) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455614601) (lf 7896161332227578953792) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 1130537660848177232) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1543675923) (lf 3219847) (lf 882796792335859750) (lf 1543675923)) (node (lf 101716973740181) (lf 6641602572536254922782) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223437) (lf 1130534357481406472) (lf 6510223437) (lf 6510223437)) (node (lf 62129722499121) (lf 6494001586253917896712) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 101165338624136) (lf 963869282075697204) (lf 8707800052675719594040) (lf 101165338624136)) (node (lf 864792845495992472) (lf 7527055302971760164908) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332287348761) (lf 1130534358286712852) (lf 53332287348761) (lf 53332287348761)) (node (lf 9372058511608756486326) (lf 8559955859918876213260) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 2617548809) (lf 7895981166252251250712) (lf 2617548809) (lf 2617548809)) (node (lf 4362543153) (lf 8265096203806836424750) (lf 4362543153) (lf 4362543153)) (node (lf 15101321375) (lf 891809493645049904) (lf 15101321375) (lf 15101321375)) (node (lf 3326231) (lf 9002749779680795328532) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2617368583) (lf 3211609) (lf 8707691955289546227748) (lf 2617368583)) (node (lf 35737416622125) (lf 7084333436405832597532) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551710789) (lf 8265105225299742343240) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 1108013062084804712) (lf 1941613) (lf 1941613))) (node (node (lf 14295474325) (lf 711652308504789016) (lf 9076897053841562697766) (lf 14295474325)) (node (lf 31339772698647) (lf 7895990176750040891422) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 936833944040112140) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 8560081958509419560968) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2080563215) (lf 1008916274136809539) (lf 936856480538820676) (lf 2080563215)) (node (lf 1564827) (lf 7527136367765052981292) (lf 1564827) (lf 1564827)) (node (lf 778315) (lf 1107970730551590934) (lf 778315) (lf 778315)) (node (lf 7852630077) (lf 8560081960708442816524) (lf 7852630077) (lf 7852630077))) (node (node (lf 7046832137) (lf 7527082313574408159256) (lf 7046832137) (lf 7046832137)) (node (lf 11953940565911115702338) (lf 7896071253637961613364) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 942183) (lf 891813891691561016) (lf 942183) (lf 942183)) (node (lf 3326247) (lf 8707655917696434176020) (lf 3326247) (lf 3326247)))) (node (node (node (lf 5167751181) (lf 3162467) (lf 9002947946860493013028) (lf 5167751181)) (node (lf 7583834161) (lf 7822239228152575868956) (lf 7583834161) (lf 7583834161)) (node (lf 114912724033677) (lf 9371954913417183887446) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994218402152652) (lf 8707493781512778776584) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 117658348617879) (lf 900805692213452828) (lf 8560181059691454447664) (lf 117658348617879)) (node (lf 135802102669463) (lf 8264961087021922041886) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400518164) (lf 882790748645785614) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9224480056519836713138) (lf 882780299661443080) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 237593) (lf 1144031961552699459) (lf 9002947965552190685254) (lf 237593)) (node (lf 499765) (lf 8265105209906579554348) (lf 499765) (lf 499765)) (node (lf 2056403) (lf 1130531060825522212) (lf 2056403) (lf 2056403)) (node (lf 2089185) (lf 8707745985290935238668) (lf 2089185) (lf 2089185))) (node (node (lf 59926672416781) (lf 8265006119719660945432) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430052551) (lf 8265105214304626065460) (lf 14430052551) (lf 14430052551)) (node (lf 7852564517) (lf 936856480001851419) (lf 7852564517) (lf 7852564517)) (node (lf 3473717) (lf 8560181044298291658772) (lf 3473717) (lf 3473717)))) (node (node (node (lf 3288457225) (lf 3408241) (lf 7674638259462424887334) (lf 3288457225)) (node (lf 16308953267) (lf 7822338307344378200092) (lf 16308953267) (lf 16308953267)) (node (lf 16040730767) (lf 828747552714588168) (lf 16040730767) (lf 16040730767)) (node (lf 17114718443) (lf 6789077433839769534472) (lf 17114718443) (lf 17114718443))) (node (node (lf 5972893717) (lf 1080950779504255006) (lf 9076843016143592292400) (lf 5972893717)) (node (lf 35737953558553) (lf 7822338308443889827870) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038939215151126) (lf 792714901499109396) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13798732086116386390102) (lf 1062924286098604040) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 125906229502117) (lf 9371648634557661675544) (lf 1071986461069115480) (lf 125906229502117)) (node (lf 4228309023) (lf 8855256906177794457646) (lf 4228309023) (lf 4228309023)) (node (lf 15101305045) (lf 936839992360697894) (lf 15101305045) (lf 15101305045)) (node (lf 3318163) (lf 7305793436785970806798) (lf 3318163) (lf 3318163))) (node (node (lf 6936768500368374268044) (lf 9371900836136794882072) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874309) (lf 8855392018564662329398) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 108857557303323) (lf 7047274567) (lf 7047274567)) (node (lf 3178821) (lf 882787996242837526) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1220749) (lf 3539277) (lf 7674638258362913259556) (lf 1220749)) (node (lf 131403519221927) (lf 6641602571436743295004) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035209) (lf 8265105220901695832128) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282160193960349040712) (lf 129752774836312) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 46732801155093) (lf 3441021) (lf 9002902911963730853926) (lf 46732801155093)) (node (lf 103916265447573) (lf 7527046288075924013086) (lf 103916265447573) (lf 103916265447573)) (node (lf 7583965257) (lf 1130538755527983112) (lf 7583965257) (lf 7583965257)) (node (lf 13577312605488242360368) (lf 7674593206973476683784) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1286299) (lf 864791188510081078) (lf 1062950674377670712) (lf 1286299)) (node (lf 516147) (lf 7084360466799689891884) (lf 516147) (lf 516147)) (node (lf 48933972287513) (lf 738675561106538518) (lf 48933972287513) (lf 48933972287513)) (node (lf 2023657) (lf 7231862344203410636812) (lf 2023657) (lf 2023657))) (node (node (lf 7046832167) (lf 6641611576436974796824) (lf 7046832167) (lf 7046832167)) (node (lf 12953559217) (lf 8855401021365870575662) (lf 12953559217) (lf 12953559217)) (node (lf 2089183) (lf 96767425839152) (lf 2089183) (lf 2089183)) (node (lf 3490077) (lf 7231871355800711905300) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3359067) (lf 7674728330355460833316) (lf 1122313)) (node (lf 401455) (lf 8264925057125391384604) (lf 401455) (lf 401455)) (node (lf 44535388872717) (lf 8855392030659290234956) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194637) (lf 1130537662727225452) (lf 7584194637) (lf 7584194637))) (node (node (lf 1237015) (lf 864774695835664408) (lf 828759094365454384) (lf 1237015)) (node (lf 65424633159703) (lf 7084360459103108497438) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309215443) (lf 1044920335097200652) (lf 16309215443) (lf 16309215443)) (node (lf 16175145169) (lf 9076590792574226530312) (lf 16175145169) (lf 16175145169))) (node (node (lf 855771350710796430) (lf 963882476215304259) (lf 1044942872669519940) (lf 855771350710796430)) (node (lf 2056371) (lf 8855301941074556616748) (lf 2056371) (lf 2056371)) (node (lf 614427) (lf 1130500274499485732) (lf 614427) (lf 614427)) (node (lf 208914457788476) (lf 7231952416195958210572) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 1400875) (lf 9371756720948718764056) (lf 1400875) (lf 1400875)) (node (lf 14295834821) (lf 7822320306140008218676) (lf 14295834821) (lf 14295834821)) (node (lf 1990885) (lf 101165472350264) (lf 1990885) (lf 1990885)) (node (lf 3375405) (lf 7674674278363839266836) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13758734477) (lf 3178857) (lf 1098968476817227812) (lf 13758734477)) (node (lf 132503030849709) (lf 7379562406379015110684) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898132676) (lf 698134917183275016) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994217999302828) (lf 5534689829625983565832) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1253401) (lf 963856087936163868) (lf 936845485422542896) (lf 1253401)) (node (lf 135801968320663) (lf 7527136360068471586846) (lf 135801968320663) (lf 135801968320663)) (node (lf 990909030104334484) (lf 85221681332238) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7852433461) (lf 7674737322161552801800) (lf 7852433461) (lf 7852433461))) (node (node (lf 532505) (lf 5829873772398985314328) (lf 8707908146763358076998) (lf 532505)) (node (lf 12953559221) (lf 9371954890327439704108) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956932425629850) (lf 1130534359360454692) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1974497) (lf 1062926485121859596) (lf 1974497) (lf 1974497))) (node (node (lf 90673421184014633310388236) (lf 7822320290746845429784) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1646665) (lf 7527136373262611120182) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 107762542116932) (lf 15638241477) (lf 15638241477)) (node (lf 3424567) (lf 9076861015148939018260) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5436219407) (lf 3195253) (lf 9076590809066900946982) (lf 5436219407)) (node (lf 64325255864371) (lf 9371864809538799108124) (lf 64325255864371) (lf 64325255864371)) (node (lf 16040648847) (lf 891797947497889800) (lf 16040648847) (lf 16040648847)) (node (lf 140203773452463) (lf 8707538817509052563464) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5972893705) (lf 963864884028997667) (lf 882806687940509752) (lf 5972893705)) (node (lf 3825639449) (lf 9371864810638310735902) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164759) (lf 1130504671472320532) (lf 135804116164759) (lf 135804116164759)) (node (lf 13798732086115580952630) (lf 8707908112678497615880) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 3691372583) (lf 6715326495137909162008) (lf 9076870070726705397868) (lf 3691372583)) (node (lf 8523341855) (lf 7822284274044454305838) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 1044926383417786406) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 1071934784022446094) (lf 3449251) (lf 3449251))) (node (node (lf 8707709974640019669132) (lf 8855446045267516456984) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 9371954895824997842998) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 1130531063107223622) (lf 7986798663) (lf 7986798663)) (node (lf 3293509) (lf 8707908120375079010326) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1613973) (lf 3473749) (lf 8781442902787499622436) (lf 1613973)) (node (lf 7010555477762724118670) (lf 7527046286976412385308) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1044949476249747592) (lf 9371954901322555981888) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638241481) (lf 135247849783323) (lf 15638241481) (lf 15638241481))) (node (node (lf 10182981059645553180693) (lf 3359103) (lf 9002947947960004640806) (lf 10182981059645553180693)) (node (lf 134702859460757) (lf 8855211861385427648542) (lf 134702859460757) (lf 134702859460757)) (node (lf 16174948557) (lf 747682759690207244) (lf 16174948557) (lf 16174948557)) (node (lf 16175194345) (lf 8781397851398063046664) (lf 16175194345) (lf 16175194345))) (node (node (lf 85837127663780156267462668) (lf 918839882200645667) (lf 8781713129760258621496) (lf 85837127663780156267462668)) (node (lf 11584834534455200006170) (lf 8264952087519248678956) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 12691760790363645214744) (lf 1130517865746268182) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2007225) (lf 8560027917512914272268) (lf 2007225) (lf 2007225))) (node (node (lf 3825606693) (lf 7527055291976643887128) (lf 3825606693) (lf 3825606693)) (node (lf 581699) (lf 7084369478396991160372) (lf 581699) (lf 581699)) (node (lf 6510338137) (lf 1062946279485440048) (lf 6510338137) (lf 6510338137)) (node (lf 3440927) (lf 8560036929110215540756) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4899151881) (lf 3490139) (lf 891802892078989348) (lf 4899151881)) (node (lf 7583703087) (lf 7527082315773431414812) (lf 7583703087) (lf 7583703087)) (node (lf 100344827939109294114947140) (lf 9371909871923351961676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 1130538762373087342) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 47832447049751) (lf 963853888912908312) (lf 7305793455477668479024) (lf 47832447049751)) (node (lf 93696104703966975552176150) (lf 7896017198347805163550) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48933972254741) (lf 1071941932861472780) (lf 48933972254741) (lf 48933972254741)) (node (lf 8892402629997261095088) (lf 828737104132898824) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 8191210140077751713934) (lf 963886874261880867) (lf 8707908145663846449220) (lf 8191210140077751713934)) (node (lf 9224227824150015983770) (lf 8265042159511796252716) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810635) (lf 1130511269615927332) (lf 1810635) (lf 1810635)) (node (lf 69826975227967) (lf 8560117989505461846028) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 11745468587) (lf 7896026202248525037592) (lf 11745468587) (lf 11745468587)) (node (lf 15369609413) (lf 7822338320538517733428) (lf 15369609413) (lf 15369609413)) (node (lf 133056612319460) (lf 1062950677531951160) (lf 133056612319460) (lf 133056612319460)) (node (lf 3506477) (lf 8781478922788425629716) (lf 3506477) (lf 3506477)))) (node (node (node (lf 3154370575) (lf 3195245) (lf 9076843009546522525732) (lf 3154370575)) (node (lf 131953275027628) (lf 8265006121918684200988) (lf 131953275027628) (lf 131953275027628)) (node (lf 8707854107422429315212) (lf 1130484879457419272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143666995246) (lf 6789068426640514777096) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 48929945346069) (lf 774706001822973982) (lf 1044931877553242160) (lf 48929945346069)) (node (lf 9076626847213796245654) (lf 8855301933377975222302) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653250196) (lf 1062934733740933134) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443547861) (lf 8781541966586139164680) (lf 16443547861) (lf 16443547861))) (node (node (lf 303139) (lf 6715317487938654404632) (lf 1062963868517204048) (lf 303139)) (node (lf 12685058205) (lf 7822230230848925761582) (lf 12685058205) (lf 12685058205)) (node (lf 794717) (lf 792724804284579878) (lf 794717) (lf 794717)) (node (lf 139654084690112) (lf 6493992582353198022670) (lf 139654084690112) (lf 139654084690112))) (node (node (lf 97318390292621) (lf 9371846792941266337816) (lf 97318390292621) (lf 97318390292621)) (node (lf 40136939708425) (lf 9371810780636921724982) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 1062957274601717828) (lf 15906676901) (lf 15906676901)) (node (lf 3506491) (lf 738672808166719510) (lf 3506491) (lf 3506491)))) (node (node (node (lf 401421) (lf 3162487) (lf 828753596807315494) (lf 401421)) (node (lf 64325255864357) (lf 9371900838335818137628) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071978771065159822) (lf 74772696489992) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129856946281) (lf 7231862342004387381256) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101715094462613) (lf 1144008871808360492) (lf 9076680890955053170744) (lf 101715094462613)) (node (lf 12416639157) (lf 9371900839435329765406) (lf 12416639157) (lf 12416639157)) (node (lf 999917328870719638) (lf 936833944576983060) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17114783975) (lf 9003074032256896827400) (lf 17114783975) (lf 17114783975))) (node (node (lf 127005875364007) (lf 7822131139562495524888) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114341567) (lf 9371810776238875213870) (lf 17114341567) (lf 17114341567)) (node (lf 6510338135) (lf 1071947981182058534) (lf 6510338135) (lf 6510338135)) (node (lf 3457297) (lf 6125057704176870785044) (lf 3457297) (lf 3457297))) (node (node (lf 61026184060943) (lf 6420178592157042720796) (lf 61026184060943) (lf 61026184060943)) (node (lf 57730333745161) (lf 8265042170506912530496) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 1130537660177088582) (lf 16577798375) (lf 16577798375)) (node (lf 3260743) (lf 7231871364596804927524) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1543577607) (lf 3424599) (lf 7305739405685070168100) (lf 1543577607)) (node (lf 8781505959783715618958) (lf 8855211860285916020764) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679563) (lf 8855355999663247949896) (lf 1679563) (lf 1679563)) (node (lf 7449976939) (lf 1071984265065775208) (lf 7449976939) (lf 7449976939))) (node (node (lf 12147957909) (lf 3473791) (lf 8707908129171172032550) (lf 12147957909)) (node (lf 9002839869819446395028) (lf 7084333437505344225310) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085556937) (lf 828747552983023628) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194289) (lf 7231916385199915925512) (lf 16175194289) (lf 16175194289))) (node (node (lf 990895282651873428) (lf 1008911876090257472) (lf 891820484265033796) (lf 990895282651873428)) (node (lf 1548443) (lf 7822239236948668891180) (lf 1548443) (lf 1548443)) (node (lf 761939) (lf 1130531059885998102) (lf 761939) (lf 761939)) (node (lf 2089211) (lf 747674509863337996) (lf 2089211) (lf 2089211))) (node (node (lf 7046897701) (lf 8855220865286147522584) (lf 7046897701) (lf 7046897701)) (node (lf 46734412161093) (lf 9371765743541136310324) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305041) (lf 1107982275759226928) (lf 15101305041) (lf 15101305041)) (node (lf 3326245) (lf 7231916391796985692180) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1155085) (lf 3440993) (lf 936838888352776228) (lf 1155085)) (node (lf 4362477613) (lf 9371756723147742019612) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939107644646129676) (lf 8265105231896812109908) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823949) (lf 6789032397843495747592) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118208171548823) (lf 711654507528044572) (lf 8707746005082144538672) (lf 118208171548823)) (node (lf 101717107957911) (lf 7084369466302363254814) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762089264516544363790356) (lf 738675560569667598) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 9002839845076273135624) (lf 16443662515) (lf 16443662515))) (node (node (lf 4362330137) (lf 1080980466318344259) (lf 9003083072441500418116) (lf 4362330137)) (node (lf 4362575901) (lf 8855355984270085161004) (lf 4362575901) (lf 4362575901)) (node (lf 1827019) (lf 1130517866685792292) (lf 1827019) (lf 1827019)) (node (lf 14093884494345342271550) (lf 7305793435686459179020) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 24741897609229) (lf 7379562404179991855128) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027664485213765386246) (lf 7896161325630509187124) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047258181) (lf 1130538758749208632) (lf 7047258181) (lf 7047258181)) (node (lf 3457327) (lf 7674728321559367811092) (lf 3457327) (lf 3457327)))) (node (node (node (lf 122893) (lf 3162479) (lf 9076897052742051069988) (lf 122893)) (node (lf 1466419) (lf 7896107269240841109532) (lf 1466419) (lf 1466419)) (node (lf 14966988999) (lf 747682759421771784) (lf 14966988999) (lf 14966988999)) (node (lf 16175194343) (lf 8559955857719852957704) (lf 16175194343) (lf 16175194343))) (node (node (lf 48929945346057) (lf 918821190502998046) (lf 1107982273275953200) (lf 48929945346057)) (node (lf 35737953558581) (lf 7896107270340352737310) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426915254295) (lf 698140415546802196) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 8560226073697495678984) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 7822122132363240767512) (lf 1062977062656868440) (lf 1351717)) (node (lf 4362592303) (lf 7084369475098456277038) (lf 4362592303) (lf 4362592303)) (node (lf 6241820701) (lf 882796796832153638) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 8560081961807954444302) (lf 3219847) (lf 3219847))) (node (node (lf 130304007577765) (lf 8855355973274968883224) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745223) (lf 9371846809433940754486) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003074085041038983332) (lf 1107993270875504708) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408193) (lf 8560036930209727168534) (lf 3408193) (lf 3408193)))) (node (node (node (lf 663561) (lf 3309943) (lf 9002839861568947552294) (lf 663561)) (node (lf 93091568025198314593337380) (lf 8855446047466539712540) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750395977) (lf 1130531058946473992) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913457) (lf 8560027915313891016712) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84122707067016) (lf 1080959575597277230) (lf 9002902921859335503928) (lf 84122707067016)) (node (lf 106115288703129) (lf 8855446048566051340318) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287348821) (lf 1044920335634071572) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 8707502790911056789516) (lf 16577781943) (lf 16577781943))) (node (node (lf 15436529831) (lf 9371657641756916432920) (lf 15436529831) (lf 15436529831)) (node (lf 12819226783) (lf 8855337970971087274030) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 828759098861748272) (lf 6376054815) (lf 6376054815)) (node (lf 3277077) (lf 7305649324896429572116) (lf 3277077) (lf 3277077))) (node (node (lf 91277957943850287122169894) (lf 7379409283991684235292) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912455614661) (lf 7896125303430559924288) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 1130531063778312272) (lf 16040911015) (lf 16040911015)) (node (lf 3457353) (lf 8560036937906308562980) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p32807 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15bc08e52c18a8a14fc27a52378fd2221c0169236a57f0c7410b4783910a1e0a957d2af20814af62a284f4a5371fe494d86ec851f07cc32b4287851e0a1c19b52af8e3640840c881a31ff64abc80752bb883e11da377c2a9054e1bbc82452b98fd212dc44388270a354ade30f8636a2f3187c8bc52b59f024ace04380baa56308348fb42bf857e0cda957d1f7250f083494352ad8bda195a955c5ed07814aa6079903ea54f030408246f18de216da952c2a502fd4a8e0119290a543163c3a1529f8802186a94ec887109216a294dc83910fd1d9e3b387ee90ef221443b52378fea48da94cc2c502fd4a5e1ca83a4a52b03dc06446ef89e63f52375c1bb066d169e37785a70dd54a4e2fd84caa5230e5c2f784db07854a3e10791f6a51b403c107817ca5170e0c2c9813283af07840eb8336a51347343fa528780ca3d6a942d21f109d13f61ca85c5096a0e9227dc4fb0a7a13f2941c4ab09f14a0625b83a485470a8c3fb527f81be13744e8527d8bde13841e142d98c020f3216bc2d706460b62151c8630f090a7e151831b053d49ee2c483c709e949e62b392778b06168293ac0bf0b1a13e2939c09d0ade1342374c34106962c3a2dec5e50b7a1ae4307884f110a21dc374527185de0b8417589b08c9f107c239464b8ace16822d6c64f0b5a192a937c561008e148431a81d124db22443dac86b0f6949ae0d88202826b0c7c18c85870269499e93389c9028225f2934c6312309499e09e814f15ad49962d585ad0ce5498e88291090cee441a930d261027a05445545261933a497e0a1896aa4b31504239518fa31e080a3d8d2590f6149762c4854ea4b70cdc361c6c304d1489618b922511114966446889aa4af495c4f7814312f9495e09e815115fd49563018180a40f481c0a38965027225f2220c373088149462999250a4a716142d092518a6e11c2925d2052495493e2b5920e8fb30c5c3f287d8856b0ad4926c89d0f9f220c3e7524ba492258c09c897aa49304f40a38a06a48f15bc8ba5245a48649140aa814312e14916921897b0282271a921c13d02a2053c56a51d586fe4752090c10f0241480e901924182aa05440a58958a47f161c2d0523da47a053c0a08149129d48f691e8959027225c291ec13d028e27f291dc7f510df221c437523986e60e4a91bc5f307830e5c1e05235802e1342919c397005a0f0a438c86310e148c62ff85b6a45f17fc0be4d0b9b7a09d4685522d897a48ae447881591062052914c5b70e421b042a7522794fe04e457f522591321f4a911c35f071148862ab872887470e541d143bd872e0ef290fc8850fe5487629d854d08a1486e0a4814713914866038807f00fa3c8a90bc3470e551af639086bca42b0e542df83e70745484e07384b713c5484620f8450a41f16142d046bd8d7a153a423c37b108d48362b683a908a114861a586350e5d04ce0888132888306dc126821c887710ec2908440a417154c285859aa41315843179184a40f259409e8a08a40b05440a58143129d480e90189630292271a901c147029e295a3afc46309ed1d76002875f0eb947a68be883aa36309348d84003800647a21c0c3810e8548062e783b8a3ff174430d51fd841a47ee302817c89970b0c0bf44c98992132c2a751f98bf605fa8fbc5fb02f947d61338336a3e710148f8c5f9079920a613182d28ec71d8c4148516a3cb043c8f247438e3e1d0a8dfc20d02f1336e255854e90e715b42a74001800246fa3bec8870ef9217e442885e8ecf1d9c439445f88b6117c276854e99b3336c66c854ea3df20e43f743a1896e00041d051bf812a46fc28b51ed89b2145a3cfc4b7139d1dae3b5879ea3d7082c10383368743145c1d08827110e01143be8092a3d3145c8e083a4a3cf218c41451e58a9e0c8409151e388c6118410e51e18e3e06042ff86030e85477e301817ea3bb127c2d0478f8ad61e3a8edc059043947661ac811f8ade047a8ebc56d099d47562c8811100b204d28e3c10f238d474e3028180a3a315bc04e84d6a38b043c8e251cf8fda1dfe431877e90b321ec42c51bfa37e1df28e6c8870fd1472e302817ea393216443d87ea9037226440d4823911a1ec240fc84510451dbe3b7881ea38f15c48e2c35302410e8600183a12387145c8e0c7e9237f221c41351778ae245da8dec7c511061e2a8bcc5a922f21f9a8ddc7e9110e21428dcc6210c91225e44b868ca36f1f14441888e911706dc10c476d911618c43b688670d2146d63478897912e2264432486981560ed426b47718ee221a28d0c349234146ce8be8888a3630d441c951af85fe45ea8d6c04d024146ae0db81eca3270d748c94789911a1e228d4d19b07111f0e44687c2a34f12a427351a5809e05940f75183a3061a428d1c63103a146862b2919f8c621cba8cec263036e0d5419b519ba3021f7a8ccc9ff12e62ac48cbc357013645d28cac14f0292256a8c9c261056946462b2872c908f044405e81328fc7228c1c487758eea1f8a3adc75b108e16a28c7c73d231b227c3dfc86b0f7d462e10188650f7322643dc5189822204d28c3c4ab09a14616346872f2307219c8c0c88d11151e4e44c8792a2ff22843cdc8450f3545f644c8896a2f70d3c1c95179910a211a8bbc10f00a21e3e1ac81208ee71dcc3c7411f821e027408f5175821e047a8b9c6250662153a8b8c42308e1) (ReplayFast.packedGroup 6 0x1aee07c803a859f082c00482ce8ce303840d2928c859f082c81f87851ff6181495780e1080640bc1e78f81096e4a043f48887104e145c26c87a5207e40bc7c084b7074a03842f285e3209241144249299059e19c444086bb0e0d1e9607092810fde20e442986050b7e0e9469e8d3f0c1e472c0be8879059240840d2900f041e47ac82190448f0b082c00483c7079e082c81f8403205e4b4c07085e902b24abc1d28f8125021fbc41c87a525b205d40138f5b0f0a016406352d9879e03841058403205e16fc2f4903f1f024a043f7883910a6183c33a818f201e064c81083c725a60e940f992d901911e161e780e10416100c81785bf0bd240fc7c092810fde20e4429860f0cea063c807819320421e1496cc2fb04b54b5e1468336a55f4b5c9574785a5a603841d284b725021fa444388270f0a145a96bc3c7054a0e9406492d381c20e9410580f9250d4b3e0f881a5201d07c6106817c83d707ac18e81f09fab14dc23b43a59faa40fc06e820b074a3f52966c4fd2382146a1d2d2cf074a40fa962c6770c1d1f5e29883170fae20da1d2c20b001a001c962902f074a3c4a962c20b01c2003481792a987d64a02952c03b0415410e07086750cee410c0f1838f04b91bbe377903f233b467496251df801a10428cec0090415411e1bc919c8faf21143eb47f38cfe183a3d3c7db0f4d1e1626c80c88ddf082c004903f25523fec8ef8f81206a082c3778fd501f2411a377c0e107be179c1cb84dd07861fcc3fb888510c620943c285170dde12e415792d2a08f038481a903f07be477c7c0820b0c124a94824870d208e12e4006841109a6273a952d2a501c10a8e20f8454817304941e082a301714aa68ef8f8101c240d44249049207e4a961ef84db25221fcc44288250a2e12e438b90468703162c1c05287832640828efd03501c240fc81091df03263fea8efc0e107be3e042f3839723be412430192871faa13741e187f710c61e1495286eea50f3e048ef89a92091477e07083df09b64a443f98885104a145c25b902f1cf7003410549a9859e477a105c0e11cf606547fd81a9204226a48078d3d041621e430291cb1faa05f4160820d1eb640fc1fb80df250e4aa40978127078e25ca954d2871cf603840d49021032a3fec1058849209240fc43c8fd501be137c4d4900f0c0a05f41068f5b23960b0469e92cca50f39ec07081a9204206547fd820b05fa472a105c20b01c239ec0ca8ffb035240844d4900f109213ec16192a88417082c4d4900f01c239ec0ca8ffb03524084161928702f14b26162925484173f540708e7b206a0f8c0ca8ffb035240844d4900f0c12212482484e1207e105c93f82fd02f2082c10692c8a5ab107c23842bd82fe05f415e91ea902722344095281872a16fc94052afa55e3fea969d0490e1a411a820c39720814b2e35e92b78962153a95ac2a50dd94aa626581790bfe083423a5299859e495291ac5e70781410626e83c2935301f473d487f858a472a43cc2c32395212630192988f0f188432347818ce20e02070d0410e360382377c08701ae02ea236c46d0a9d18ae27983cc81c3410443f85f901c20f3c81087811ff605641e684d90dde40fc4d485b90b9e17342e5902f208e410c1ca84b50f0e412435c85f10dda21e444388490fd216a431583a68f0f1e047fd9021208226a42e69047207e173c81784b510fe03841e785f90f0e0f343778701001222024d4d0210f023fec43f90410bf203841e7818b0c361ac48074881a08e40847c0829f09a609e45cc47878f023fec81081911cf51e06810904110fe17e407083cf079a40fc3c3817f0e02412495b90470d7200247c0829f01d609e40068f81208e40fc81784b509a621ec4d4887501821f6c7ea87810b451e1e43f90411cf64b2c43f90211cf64adc96992af209241142f590470d72410481f80e107da40bc43f92a90bf20f3c1e684d90dda22043ed8787246a13b47ea8017003e4ad291ac87f208217e407083cf079a40fc1f6902f0b1248d482092b10346403a969d04101c221fc1e785f9079a1c048e552cba51e11bc80780671eb54ade38a9040a55f0a948e5523588ee14dc20f92352401215e443885690ff40d4070903f07a640bc1f0800d1cf511e620f854e88eb11d429f847890f7171425d86d090c321ec430482d838e170c21a92b68fa722643e983168b47021c06b84b70129135e07484b90a2d0efe1cb83be81c341049578e7b10fe102407087190076411c06780f901f600340038fd5207e3e048178f130b460e968e7809281c31024070803a87430e5407583a481c34084070903f0bf210241e684f32092136406780c101ea3e048e5800d1ff640bc37785f1072a0e92070c5f908120f3426c8fd5207e408407084d7001a0024003902f1f023c4c1d0882c90ff4abc73d90410e3621fc81a44d7854a0a9c26b487fa04240fc0038f1300ee017c8078f5b25623fec38792ca9057002408045a3801a13f481744d7a3f23fea269c4d30a6a135a1d2c4b70a2e209c415888710721fa443f83a50b461bb2965d2cb20914b463b386d0a59717cc01684db05524a443fc883910fe1bb435c92caa59f00247c052cd825e049c4bc52cb8e2a411a416c087096e02ec28b87870fb620b2964cfd51a7a3d6c097812715bd4b1e38084faa58b039c7c04093810e12dc08a8092a587)) (q (ReplayFast.packedGroup 6 0x4e4527532b81461342993c56b264d4ca63178436a64f1bbc992c00f22e94c8e0a18bf6a643098497fc34725fe1cb298fc585263b12742d0531b830e41aa98bc30507254c2e98587530e924c5a98cd1830e514c5e0a18c2aa6171d4c61493170f0a4c2a435c14310d54c2e2c0836f0272050c5308b7d22ee195411b8c1d09124c2a98bc305261d30a63a98c28a62b0f2c2db42b382de0aca614c1430ea230a2989c655112d4b962d792e4a6231224904530f827a1d4c0a189d2a61b224c40c859aa61718bc44bc8970e794c26403843ca60f05040a78972a60b161c42353038c5e2fc2980c36d06de2a8297fd1b705014bf625584cca5f70c940f440a9815245d297cd1b30e594bde3ea88a0a5eb205425e52f38dca1cea236c46d086d4bc60488116903f207c45052ef8fb6224a976c891101610f2975c1e725d306e432352e7822a3f02972c5b50c8d45ee1b882f322f54a7e2e8816aa32315ac8e2516f8ad604828b6c0eb096e470c94b515d881247c28a9c7bf04051f5e25487d681731634099409381724b942338092a27b12ec8c851198fa61ebc0e846998d32186a874c3ed22d142963e988890e55416e2ed816a9fe317d430d4fcf8b9e4a7a7b9c58d23113d4e19b86bf8d7e09a277cc17d208e05fa719c81d09c538c6106825688cb11942a7446d901620ba234c46908d91086359840b0c350e362108624857b17e430d41e184c60b52049d15d012601fc77c40b9a2de024c77c8e331c6202e48b68fcf1ea6004482d81870332067485290e9223217ec95882bd1ee60e340f092e70d6609727e7c09300e23be205cc0931df206542f181a9034e0684852911921d2416c00c8015002244f47e78f5307de4ba48a980b91fe20b0c0bc820d25d502e60498ef90046034c043805d1ee608340bc805b054a02e2974c0931df24ba4975c05d1ee54ba60498ef9032a069c85291fd21d14b969728f72a5cf01a48ae52e58126019477c52e386ae046a970c26306f20b5296fc53309f14b761aa91aaa4bb12ac92e52db8ada0a8a96cc53d0b4145a625b9296812745a4049807721d14b3e1a88393064a07b28b4c0071ea50b063b187f68127024c7b9800700be3d4a049c093001a44f2049c2c1214a024c1e7800b0012416c7e785c9031245b4204916922a612dc91b929685834b3c88c820d02f20b0c160805b25a7164409952cfa5a6002c82d4459a59e1fb2049c00b0012001c82d8fcf1ea6172422c809322324b4e0cf818522da4ac485240938d7645a47f884b70126473c94b4459a2d20f941e9845922b94b3e3bf8115012d3f6e04d83570ae245d222cc46322a5114e229853708b1085610a922e9faf3f5c26e8fdaa08300ac82052c38d7213f437688330fd94ae617c8392a55f098c14c52ab8c0605f2952c1bb0b6d4a8e2e58786a01f16c43234fd3a01e3f4a946d1bb0c1d4a1e8ea899ca50315c48245215885a485293fc4b701ae145a93ec1f304ad49be1be8336a49307cc33a8256a3ff0e4412e5043a522136c82151eb8baa191a8d8c5bb0d06183a8d6d2b92551468e2b384cea33b16543ab51938ad2113a8c8c5c5252d45ce80884df203541261a99174a08b0dd40974fdb89c241427ebcfd709b63f6a821c7f723ce146281fc37b025d226644c90251fea063c80450358ae20472817c4b71835408629f85a0a01f137426f903c9ff717541514f819a7234ec2a74f5b8b2204c269ec0e1000e34f2789c42f24293bf629e854508e539ee2c391889a7f15ac08e4d3d80da01e477e48999132404c0c58ffe9133064c0d28ff2911b483c2c28fd4910f083c91748858b220e0c8c440058efe0012441c0c701920dec43ec591231121ae09c8a6090d318141e6409381ce024a431c3e124fd21361a5926e90971c8c8b948458696468a416c67b1059210e1cb927c9073054492448378ada21a241ac5712359058e0ab8162822f042c08b43a7872a0e9a3f2c2df232504ae086812a82eb05640ba43c3872e0f0a1e2c39707891eb63f287ac8f3b1f943ce47918fca1e423bcc7e50ef11f5642287d490332114421480d908a20623edc84510191da63ed8768883b20e420e476590721d923fcc8390ff1202e435880a8fff21ac3ff47ab90d61eaa3bbc86b0eed1ff644187fc8f8b220c3e247a991061ea23b0c88d0ec10c5e4468316900f223440348039132200a3e5c8990f9520ce431887c8eb322143ac45a9909a16a2418c84b0b5114c64198530905f20d42984803905e14c23eac8370a611d864188530883b200c20e43178faa0c5a002c76100091d663ac80048ecb1d9400247698ed20012440c5b50c911fbe08792c28fd300a495547a58ad648fa3c7c3e125451e161b991b08f0317ec8ff46ef821e1e3a363c7210d8d046e087811a823b043c08e4123821e048a312c7230c4904c60888130826f044409b412f822204ba338c34d232118ae2c78780874b180431542cf86560c94169420b82f2030c02d40e1874a0b3c10580e10c12477a278c4ab09e90e9695282cf206a1bbc0168ffb00523d6c10583a501c203e481081a5201e08340bc80bd00b50b3e81f919d074a03843c2860510f2408496783a5059e082c3c28605079a40fc2788879204234f40708671239611dc06085371cf6001c81780091e2604741f58f81022a256a3c2cffb059e082c1d280e1250e) (ReplayFast.packedGroup 6 0x150c193853b0a92212c0fb8219074e06640d381a3105a0cb42a48c95195e327c2e885fb1092195a416c073074d195e2db863f0d8d0e9e198832703ee086429d85430a9a1524425832d074e195c1ce8d4d0336065c63e8c670bf6173c42485b70e321b1a32bc3a7189e0c7c19881ed03ee341433d861f03e631ac416885510be4ab46bb43a780164df429d854d001a115c18f833103da0c9c0fb82191a0a043c2a18549074e3534651819b032e374c6d188492526377c6898dcf09f2137c50d804516750e9e198832703ee002c9be853b0a9a003422b80090cf6187c10c81f3063e07b42a18549074e3254416885510be01ec32b80e10bda478c7c043a78cf60c7c29d832d0a92066c0cb83a7086a32bc6498c9f0e3232e426882a110b712ec13d8b14874f170c30f810f142e18dc42a885b10ba217c8f7876b0cae0e9c0b185e10bd602440bf8ced058a3432682c54d021e14ec65b8c85038e003400484571bb6341421a8e1e9aef0cc41938c4f18de01ec8f18c729a9b353400c800d18b53536635800b1a6907de6a681f7022201846bb805b18a535de0398d4d83ee4e0c64a8199189d034e00f80d3256507de18f833103da4e0c6a6937d1aee043c0889381192207dc5068139150935de29d854d001a115c18f833103da4e0c9be800d1aee4e1c69a4d77801a066c0c19385086a374c8fb8d5e9a9b35340cd81831aed387e08a8a169aef35dc8fb8e1ea70714ec2a6801908ae002c18f833103da4e0c627818d192e05f42fd81a7195d4e0e0e39383270f10d49c2c22f160d4e0e0398c6aa6fb4e0c9be8cb2a707070c0e38d48a703044402d4cc380b6330a9bfc19b195d4df60e28c948583136c160929090d70554435463f852605aa31cc6390c7e16da9bdc4ab099d4de61bd858d018604ca9bbc5770af2304a097c37b017a04ba983c58d017e04c229fc58d017e04ca0e9c5450a7e13e20e7c1d30616073a95dc497257521ae0a5814313f9128e20f845686ef128c983886b09460ddc09e89bea64715743678731245612a428184c0a5db15849769360894721ac1bb84a302824c8a9bac09b053d46de7409053032a4002142d1b705094dc62e9864926ab16d436e421f862a0a0a10dc21f064a086a985c09d0fdd42d61ab93548a4315549868520894721ac1bb930b216a4dc42b5920f164a4da45d083430ad64dd425186c90d9e2fcc04e811d09a6111c9ae8bf0a6eb2c941a188910f6a12745fc8631048612545f8804702c2074a251c72b26c218c45f884a317f14dce99b872ea6e305041bb536f815e4db602a812aa6d7027426753698ad6465a996c89d0e7542d609c8141149d30a685a905b201121ae1bb886b1851308e01f811a983b06c4114884c95c71b3c140486b95c60ddc9858753060a21ac1a9811f02862cdc61186310696090c2ae8c1d0e5e22443da81d302c24cb45d95367800e041a60ec03f008e471c60e517f8b020dbc372917ea69f4d3c44753658caa4d7e1b785810e794d5604d811aa69718bc2428896a6931584397534583624462360c6c109614c3e936872ea6030b0c062524784564c4a8bfc0b70e7e45fc0954ae3a61e0dda560c7d30f5e0732558c82310892a861a1826105c2058413e935703a527fe2eb816a86ef0ddc571935f0ea22b323e3d1b704fd0dde9858a8d26be2b341bb8ab105ba18c41a582fb060a2b044b98261047a05844ff827d0f8e1f143da888f1542074a4ffc089011a023c4ff8add06a6491a8ccc43d0a4e166a8c8c35315cb022408d4ab186022ac2550c72f234200fc2ab89ff23222b821bbd30b151a4d7c566919926024d941c9837306ee2a845725301a6be2b349858a8d069e2ac411e9300a333088c9858a8d0c620d2c9af8acd26022ac41a791990e5e46842a8855d268a27fa8ccd35f159a46644ff814b2691466644887710f6a4d7c566930b151a088c98086310696044c9aa81d326ce15c49a59198a6cf2a34318867506962b6c2d6848924121a443288609033e1d4c2529262a60318c41a5816122a627fc98088910f6a074c9aac03f008e471c56d53018e5e155c9a451538c620d2c8d0804326a92a869858a8d154206c4318834b0caa4c048a9851d0e5e4614444806d0f72080a8a9c6550e7a225c44f806d22a54d96111822b07260dcc5505363836208ac0e8535fa6164c1c0a480cf02aa27fc570856b23320bac9af53618c6a1584398535f8ad62a3411f874715ca483c19e836307121f7c8c0849515b64d762b08520a6b715ac98f5359883e113a9abc7c50f654d5693681d2a6a709849a8c6cf25fd4d3e40a84c08ecb1d942d4463b8c8218ec2db53418d9219c2993c2eb24454c2e9a0930b269e27fc1ac8155264e2b829a7c14926834c2c9a089ff269e052c57052b986e24ae29a7d30b0ea62b329a0d30b26822b329a6c3470d9e1cb29a0d30b268225cc9a5c15126931d4c5705347903e139a984c8970d1a149c9848866a68b02a456e5341860a1e14550917715b64d04558834706a24d14111825315c6122490486550e922b929a2c34707260ddc572875115c6122411b93438caa48229a0c35105fe4cb604d8107000e046a985d30b02824c8c996933f86b24c9a99ec2eb048e0e2299dc6550e794ce6131829ca66f1f544495335a3521cb2999c38923361cba998d2ef086d4cbe926873aa65b))) (q (q (ReplayFast.packedGroup 6 0x1086359854d06620c7c193853b08ae00642e7842103de17d42fd822104ad018e6668cd700c632cc0038069190133366668d4900c632cc0888d111b2e016c1068d73000e061c6404d878a9a150c088805b042611c2688cccd00c632cc23e8331063e088c0f4854d021e14ec0298013089d333603180111965018e03180751901326e10688871935018e0318cd708fa153429d803f08aa150c9c08067042608346b98471001a375c217800b1a92383c1f28e0f001a375c29d85490012340c66684cf205d333620481891c35329e1618178993715342a191fb08e1321630791bb1e2521762b2834d0e5d1f861f783f71b9d02563da87e0800b001404a485b8b96186a42ac3770d2b215434a83d507d637a242acdc31ba60f7c6e7469590ba37b20fbc695001621540fb819b10b6325242ec3d31c15215642a8caf10b701dc0fb485590aa1a54033854d0662150c19385cb0d4a103c30d85f50bf617e410c938108f5215642d885d194e21540fb821500c2333242ec1f700f607dc42d8855042a217242ac8550d2a07dc6428dfd001632460cd80e0990b1a5400581f710aa01ec9bf8c9490ab153434a885b0a8617ec0bf8471064e0cb48ae840900760bf40608854970b023c991485d80de324242dc85d10b607dc03d8c970306325242ec00b0d29216e6b3869503ee060c00580e090ab1c0416a482d8e2613e234ac69503ee216c34a882d03ed1a5642a8d110d2a07dc0338331063e172c352885d03ce326c6278b851b0e31bc64285ed003231ac198832700c231e46299381043205fc1528d8b0e1e32326c5c61b079e136c9618c890e32005463383a118a92e16642801906620c9c2fd85f90bee317c10c801503ea31546468c6f18d6150c29d854918f213d426784b709b62e126c3c4050c35360e2e5900f0c3535de2a6854308f528560cc81a31a61217603385cb0d4a16b432485b114291a5603386210d2a21746bb85cb0c9135de42a8d1183ee32bc0398c7c90bb019c42a8331063e079c68886950bae217400c811108c2355e20a83769a2317d403386210d2a0c7c19881e70bae2854323485d80320f3c230885d1fe231f242ec3cf10ba0f5c7f88dec90bb0f3c7f88dd290ab217442a81f71a22216e42d8c4e9a230fdc1fa8df890bb07dc0d3885d198607da42ec85503ee00646888c4f18d60f54637846310b9344600c81f707de01cc6514ce98b6a193264dc07d03ed215664d885500e232aa64dcc7910ab07dc42a8c9b18d60064661c19b18b5326e0d381f6905b01c4416485590aa07da431c023078521560d381a50b7e319c0cd818f18b6317c42a92a9002a315242ac849191a17943f391cd243e2144307867f0d12321463985ff09963164820846118dd1d8e310923083ef326c42a876303ee0c7c193839310c507de0fb8d931b1e2cfc1f58cc290c7043c088803924791d8e3b18d8f03ee364c2a1854910c6355c4248d9f1aee344427c8ce9079e0f7c4348d8699d3137c0888ce918c633de01c837699d333dc0d08d2d003200546c18ce921d2470493f4d778a8615240888cfb8586033443c84f48ec707dc6c981110ec603141618cfa8ec7363c0fb8d9319361d8c67dc8631aad330e0068d8290c706240ca8d2d0016318a3b1cd111b26218c0068009109233ec6c18ce91b3e1fb41f584b701ae137c3b1486390c6361c6c983310a860c9c2a48c631aee212427c88690832478c6614d77803234160d08d2c90c734446c9810f0a8615241dd85e707be137482084f70fea473467d8c6301be218c4b08415075a01144ed4cfb801a00246c192a919d133de2df85c11b06006469641f7993607dc42a4a158926186a0fbca1500ce07dc6c74b338b6219320fbcd8300160024674831f0662079c64d810f0a76152425b84cf19ee362c90e842f166607da67bc5cb0a861524352840f0c3617e42fb8d871b3e13d41e984db184128560338c9b06620c7c00c81e71429330e088805d1985285650a800d18c6102c03a8d8a942b00346318a150d4a11142d64a159b1e362c1f98b3e80cf019c64d8a151b06003442a4a1580ce326c6cb854d021e14ec2a4839d086a115c50a81c91a5a00546748d8f099e12dc599c04314cd2c1e2ed863e942b14ec2a6839d08ae019c64d8d97086a0c7c19881ed03ee21560388c6283ef043c50b8009022a33a2033c31f066207b42a6853b00ce32cc0fb84571bae2154640800b26fa35245838a1500f63804207819b1c3528566f8810f19ea28540228b3299eb0f4c7074b3f82220dda583c06710aa32040058d490a8615240c18197033635cc6db8e1b10f2212427c915c90ab019c0398cb290970fb470741f7996600340388c8080cf0c7c19881ed0a9a14ec0fb806710963414006845710aa2c1c6a68dc9081e066c6e94b07838e10d41178249160e199459f48558a760034004854d08ae212c0e38ddb086a2ccc42a8cfb1aee0f9467a846119ed376e0068ddb1b9301ec6e44ddb88ce01846634d778a9a14ec1ce83d308ae2cca682c1f700ce0c7c19881ed1096216c233885d80c2314a42dc07b18e521560878e1e9097313c006800b00124df464a819b195e1c546498c9519460c7c29d832d0a9232e415084d510b520b60408ca680cf01cc0fb882d00ce3242416c08108ce329a32bc62f16310e9e36a829c83ef0c7c19881ed0a9a) (ReplayFast.packedGroup 6 0x317c05a8129002a34a2094c06718f2044438980f7191a17c409482a5002e31ac03480c709b205ae38c92c3191104a608880c4816b019c05a801902131c6c69440b580ce315463c8c6b00d202d438c870b18ce317c193832d02220b4c64680cd055217c426c83a0816b01a40338c7918aa0e5462f81590d4e172c64485c509fa1f9c3f68871016a1c4c64685f10d7221ec3ad827b0c3a33d462d40b580ce0c7c1968d29053a077c94f406980ce31e41e783d3057a31ba012c06300ce044434a806902be175c0ef8015002218fc00c816b04d6009405a8d4d18fa31e462a8c890b7e0fac8b484b70fda1dfc8f388710b4621ec62c86b9191a0b1c06280cd019e47b205ac0b5021233fc6578e231ba603a425b85c508b243a2084c1950fc2325c6728d7b1abe13f40748cc4816b382c0ca8d6a804b018c03485d703be05ac13586950c7e006400a84d30022057c11180670a86152464a8ccd109213e40128129016a334c6678cbd19ba331c3f0810909f904a668e8d1319be34646938d250b7e43a425b86b925a102d605a805d195502d605a84df1c4e377c68685bf21d204268e785a2816b04240878111016a056c0ae88ef119a238c1a48129158102d605a805d197502d600e84d302221d6467f8d0919e6324c3f085e509fa12d49618395007a1fc457880b50ed11d6602e8caf1972328c3f084fd0d721d9a012c5430a9213e46a68c7918aa313c62c8c53191a0e542d184b7010e00f401284df0ef624dc3ac40698d2a019c66b806900ce21546668c5290ab019c42a81e51a05215602f8c4e80d3019c66b8855021e3334698805d00d232bc6fe81e50896014a64ac5430a9204444d48cfa90ab06840338cd70d2a21540098c9500ba333465f4855834235041fb8cd71a6a21546708c9b23f608340078d3100ba325264dc1111aad21560d080e9255212dc3f387ed243e479c42a88491aa521561fb878f1a72145c43c84df1a1d1a560338c9b10aa1a546a4485598ce215463e4c9b80ce33040af85d703be0054008816b04d6326c3568e31193e35346338c55189e31f463c80eb2552331625b8458993f331464f805d195d327e0d4805d193d326e6608887193533066608c7d18be064c6334cc599a606a46624d299a52316c62f818518cd340e35591fe9937150c2a68c9b08ed335e6818cd718f91d9e3b3887a9a63334c0d08cbe99eb077c3244cc1998233d2694cd31033a06446944d319ab6061c6984d499b660684698469583521a52681cd031ade061c6a24d03832a06846944cf59b6606546ad4cd798be062462d4cc1835206446b74855833e06a462d469598fa06746a2406799ea019c42a8cc102220ddc659800d0d2a472c66b8cf7801200ec676c0c1020132ce35385fb10b521560888cc106ee33b467a800b00ce215465982bd19ee358c6b583d3001a357a67bc54319ea002c676806710aa32cc66082bd02220ddc2a6853b0a9206147c08cf707a6003469a4cc199da33d400580671a062154659840f081233040c280e11b0e01b465f4cc19ace361c0368cc09a07150c29d8d03080e168401c8c809a0733d44438ccd1aed33b667a80671a0604446b98d4919da0dda6a4cdb3001a368c1f58dae99db00346d185430a76352466b84070b4236bc6d5800900721664676937b2425352635588870a9a150c6a4820d08f53526088805b04ae35246624d73910e15342a185cb0d4e17ec958861b081e11da681ccf50016019c2a68543022221546d98d03198a016c109800d1b4635cc207840908e135ce08882bd1b4e0ddc1e98dae9a93079402f8c9e9a07019c02f8007193d33de0058d40996735140c28d6e90ab21540cf81931a51215669881891ab5019e2a18549022232cc07c80671092003427c8b3f007221a442a4b3f8bf620b617e817e80cf32cc07c85430a92340c033882d22b9019e681800b1966044459f800d00ce33dc203800708c60ddc1f58caf00be334a67bc00b167e044467b83e507d637f2681ccb30e36340a59fcb3f1a81019e0338d5e9a43088412d4d03807204441bb800d0d2933d600381f699af221c2a6854323f621a4106840708ed32ce00381f7021e04441c8923c857b1a9c2e582bc99030444087924a967f382c0c48d6a909716c432440679a6a06246e940638222018c7008067079e2cfc6eb8cb31a9217244258c81081e101c7078e1b1be2179c0c4819f1ae636dc66b8d2120821fd48e691690012340a66bc0f92601212e425802f167e32cc6a48067082a061c0cc8d731b2e4ac40328cd6909732cc6a4806700c63804202884a9967002c640801100e232ca666c20d27012cfe59f80191a912cfe0318e0100ce1034640840b1097068470d406780ce386c4258dd7167e0fac707484b803235240338e1b001a0684640442186620c7c0878053002207a2033c0670842001c640442180ce10846b9818700223522210c0631c02019c0098dd706620c7c193853b065a15242fd817d0842478c3598011001e186c6a48d030b9a38b415084d504f612ec01a8bae8843019c0098dd7022233346f843c187ae0f02033ccf51be2018c7008463084232042fc80670d6604447e78dd710960dda210c0670d660cc418f800b084207bc252875304b933d6088837719ea32041f08e0e99eb003467a8dd69a2315342a192b1251e11ea666c3d706ed)) (q (ReplayFast.packedGroup 6 0x1b9439c8503095202cc9a351f380220a626a6c6c91a9947be9ae926d23bd47b614c85db0539478614d833702be06bc0e651df808e18d40e751ad836220d23b2d1ad0e5d00f61b687b9007905ce24b92da82e305cc0b88764a3b717ec0c051cf84ae0e4a8e4c36d0caa080a8ddc3752311113e2b6844ea35b147439e50db86ea436a41ac34b106a49b45c251a786ca0db45f750e98b22211a86dc05510f940fe1ba91aea05f067c8354ffb86d60db45804ff19d1239c40cf8e929f9f1d4412b4f818a8e14e42674efd891208dc1b68655261138b6716901326363a9a716ce2d032a06847f94e31848a08bc5b94e2d9ce60624743467386aa05946c745ff8bfe19ca713c1a3034e063483c4e2383163a2a363c4af0de61b5436346258c7618942db4e1f8e22325a70dcddb0ce1383e244843c9c0308bc0b78e869be30d54052804b0235377e00380090235376e4448dd7a2fa1ce26e4cdb718d2069463f4dc38a6614dc23d4db798ca36040d48d949b67107c23d4daf9b0235640c88c649b570f1c6d3c58908e132fe2c48cbe800b12e40024d6b8c5e122444b92090d1a15d4185886523121ee46b5428b85160cda6d1c0bd0c9e4aac16a4d9f86aa059405282989b2f05bc1748e889b27123c8da42b78f9e0ada6c7c00703cd362e0bb82189b0f436c86b867721b135fe2be88cc9ac7093c0db837f1ac535ee0288571054535de30c849b078e477c20b4d739dfa13da6adc2631a26411c3908d5a9adf07f418a82b085e30bc417289b89ad701541014d6786821cb2331c6630e85358e33291da9abf1b7c3ac4d118f6e120c6884d5b84c6411c1bc872318a5355e05f810081471b6c051829e989f0d546278298837706ec3124cbf997e13da6a9c3c7082535360af829a9a931b2467d4d458706164c8f04d41864a07ba69cc891106934d62418d31873e10ea694c5910cca016495d4d27817e04da692c43521d9347616b91fb258d346639181b9066d344e1aa81670db20a6a688c39f0fb610ea687c589257500f601e81fe9a1b18c40d881cc824701440914d0982ce1b6414f4d05895649ca681d1810e5d33fe0fe8315057533ee0b2809f053d33d60bc906099e71ae43b34ce583de1aac0f34ce18b26211a66fd1c90c6d33762b68c9a99b30d7c1b08aa899af08cc1258b9298ab191462a4cd386560c7414d4ccf819204ca666c55d0e611b1e13286c68ecf1d9c89e4cc78536005414e4cc58c622cf2661c5610aca29aa1c0c6f9070118962118624998302a460447058ada0ea462f84cc824715c409147038e0a1c0a65fc54508e132f60bf82189977004c20c4cb9801e048265bd2a5066d32be1b0835d158d328e1af8ca299574c940904ca386ba2d9264fcc4f05411fa6427921f0fd1326e1d4844e992f164c1c18742992b15748cf4c938cde16da381c7030b6d1da62b78768970b18d45c24c8d8df618aa644c4932419319e1ac805103d902a61ab80a898c718bc244918318b5317e2a2844e98b718bc9a44c598146134a62ac3ab0bbd314e2db86f502ee0b4a627c32b03dd1bfe0f581ef036e096a37ac6f50dfe16da5c2c04703a12856044825f053926de32d865f0b6d26d61ab9174926f162423b4661878e13ea32ec65d0cc216da477c36d248d11661fb845881af0fb406b48e387d646b2466c36d26751bde20f86f68de315dc37843498bc60d221e0c023078121ee1a38b8490b712ac9b5441d873210723acc5810eb11ce61b4873888ab15a422a48558aba4d32425c5f91f9d13f61f684fc908703dc980483586964d82054c56f01511fc601588428fc3043c41a46bf86a6047a09bc591026d0a3614686be8f3f0dd429f477f80321dee00981e68ed3029c8ba475986de1cea39cc57d25e504de1bf8059026d1bde7fd84508a5332b4655854e855b030c81f403da2fa1cf439c8529055a1f4a002c03d00091bc627f91a68d2b1b6c995464f817a0dec168463fa3120dda22ac41f092a11522f8ca4f008a2fc22d1c05b08ed15363218543892e0a8a15cc6f70de10ade15c830f056d14ee186882e88b316fc94684fc869316ec96243278ada107c92e42db8ca61b9a0bdc4930c9d05ae066810082531a9432341098b96191a06bc0e90f3d01a6352885a804b018c012806901ae02d40848d051b2504260d381991a89035e034806703ee318c63e8011198501a603480b5802207da034c06700d2318c62d8067032e1c6c633406980d234b438d8a1480d306740cc871b1afd0096031802500d202d40338108816b172c0ef86a71096077c00c80110d4e216c2d68493243901a62a68543199a32cc443812901ae221c0338cb3016a1534666853b0a86152466c806900ba32da06bc5430ca232cc666854d01ae04a6202847681af33342a685430ca211ea05ac10f03ca014c009844b082501a638d80691966019c6668549016a31644d4927b251e34442a6854323e611da05ac0690bf633342a68543016a472c0bd820f08f502d60578327065a1c3c16a406980ce31e4193853b065a152462f80b518b201a462a80d70252319c69482d10206061415380191a9a133c25b89b48253316462a8c7901ae317c2a18327065a152438984f905b6323415784df01fe26da034c067016a316462f8c79002a34a43898c8d0be20abc26f80670e26323463c801718d601a40b540b580ce) (q (ReplayFast.packedGroup 6 0x374733544fa052407425a9022a6574cac5e4544d9d6212d475f544b9d3e0f4c75054499d620f4c7595447968618d461754458286510e0a58a08a88312342438c1ea7bf4f7c5e449d593ca27bc28589d4a87f050c54852cd896a4b32a1ec37105f60e4aa1dc567230d50e601c93e0a70309849c054378932483aa1ad1d510d550ce16f838888a7114c0b080e0a6d72154367934e99870dbc0954937926e11d2335c36726d50cc62ab8cc2837719ac0dd41ed86620094313831f03d94dce1a09372a86350c45f9850d137d50c6288850b138550361b48b5e9d73503475c4b6986c60d7c1ae8b68a85f3b1c1f38ee4a85b0d2c39652c781824b1a051c3030145388e7119071031a3ac2711c1a31c4550ae74f9063032242a257ec5790af615dc57e54298a82152c23b54278b1213da9f7c53d27dd509630285b6926f24dc1e65423935213d2a10c1a1030e42523f4c7e906914a161a49285078118962db81b90c495066a0b8ec728323b92a0fc5ab07994af68ea82549b934af423d4db79b9236daa0ec5410a9611c291cc34f247102ae0b280ab053d506e1f791269b9337240d181a71b69500605291749c4f389ca005417a82e44bc1eb9148a8330f54768541787c60fbc88f53f9848a4fe2a0ac5d70c99504ea098a1304662832a09c23f0452289a997c0190772005c2ec829e85770da499782baa823296c0228c04980f50444e18507180d504628684ff1389503e2ac85550aa6299a64fc019193d4866009811a9d6b3ad490c8079010638f275cd01120d2061c7524e279c4e3ae40c781a51d113ae67138e9303163ae2674c5af19d14ade1978265256d5036a068e91030639f2a06c199031a3ff294cd29909e9502e02289f4966716ac599540982aa052c52754078b1e325c1c183a5026534966929106a80b45048aa83e31db910862ea83b883ef10840fb526f808e010c50050258e3e098c9374ff18296290273fce7f280a40940c481a11fe1501673f81a903263fc2812ce75032a3fd273fce7f204a06140ce8ff0a04b41e40c38eb89cff40947ff81911cfd500ea0194050312068474854059cfa06547fe5403a0963b940c39098993f0d540098017193d5006a00906120d606a47435401a8023a9c0c98e9ca80306540c890b08b670f342d984b0a7ff011450953fd848a08bc11d8b04a7f7190c24b8d7aa7f308ec54553f7983a2b3a9facc1d15150a9e83482a71fc10ace1b282b2a7e7165492253f1845a08e454253ef8a8a11ea9f6c0351c014fae2bb84e29e6b3d9475b805d1e694bb631a834b25d94fa64c193e7932630744e0536b8afe02dc09546d38da64daa3d8d3630f6223329f2c36306c22c0279bcf37022a3eca962d2c5113d4f8e1a393da88a700644ff801108a54f860508106a7bf0bbc4f753dd919a4f6e8d98c5aa7b346cc39753d78ba64d569aa8646a72709849c953d582822ae29e9c011002a046a9abd35704f94f461a3931090b715bc42d53cf80964f3604c811a9d6b486472180771d4538fe75a807900fe38fa75acf3300e23ad29e5c6cf0122398a9e4c0f902654e6601a9398a78f11bc2338410a78b176c2db53c3947605245d4524d982a052453f473f86d21b9439f924d05654bc61a2855f25e14f06085810d140d4efe29a927aa77b0d1c63153bb8ae202649d053b9a77205240a08a06a773295c09c8ad48fc71f8c39c519b86820b7c42a919b24454ede8c68200a76b49b40e753b3955204e451753b1816e0ad29d7c00701f9048e1ac8122a75b475412d53ab86ea4b4a9d4c1891dbd4e9e1b4873ea74b1634941532b82c22d32852d05b13fe004400c8015265506fe1a181bf04ee09b485253a38c9e083409753a1809a04729cfc0c3026d4e765ac82df16c94e6e1a0872e8de71bcc25784f4a7333a9475383df1d414e5e37986fd0c754e562b7925ca4531804914539383620d0c18b4c678c86319a398c3470e614d362c4934d126d4e468c0872b04e3208c18b827103994c26318834b23024c24291872ea61306c41a58823062e09b468646bd8d7a1b72662d3090c5e3312984d30916994e3e23382a2a71b079c31092478bae191a12fc31504be491c0fe538b8df24a0a9c4c6fb0e851c0e2c785b70e0619b43a146c58d8a09a213fc26104fd3f562998fd4a70f1b3c2ae808f25fd1cfe2be873ea70b0f1c20b5383868e316a98bc375262d4e0605982b4a4631b943f24db3883e083c6d9923108ed4dfe3288220859f17e42db42b586d21b9415a8738840b081c1674201840a0c441004d1d8e02030468e537d8ba207aa571c09115c54d462b2809126a14dee9bd8b9b05d62f4a9bdc2e105ca2ea29b5c6d70b6d4d86008800f05313d8e7998eb500ba3d8a649c66919254d3623d83c709494d2619e81d0a677188c23d532b8ada115c2a284d4a6470034229531b86ae4c5604d91f321694bbe21d92ef26b90bc61788bd305d2271a984c635187107060e0872aa6030e7421f52f38ba2173414f52db8c1a123c34852d18032114a6b9c5891ae5475e1d491d6a58b1dc434552bb88464972959c34b048618c442292ada4da1caa952c58b0e854a3e2eb86488e7f1b9439f4c5384c61b6436a8c528dd71c8c375527f801e004414f4cdb8ada336a939c1fd015e491e0b682d0a463124c434521d86ae1f82909c47708ea108c98a51ff8afa) (ReplayFast.packedGroup 6 0x35ca3c81df002232d2037c3c10052035ca3c83bb28e201bc29486031c3a1c2c6ca86870c991c2e2948e1d0b8651c41078d7100221c2c658460380de035ca3c83bb28e2180c326c411183d180e1e0806f0252083c06b94790a521a0c6ba81950016320a094c0d707820eec09480790c9901be1e0869f0c0636540378cd5042a35c40c694748c070f0434f860301ae0eec2a5854108e6193610a8011193a063c64c46038cea0f0401480d7077651c42a585410c9a040c3018e1d1ae2170c385d23728d9180e01494710c051936014867501ae51e4a3881df0c0601ee03d8d948c07179c2df8c848a531c8c923402980520f061dd80d7283900a60148dd505271744391872103e317d42db41298a964962014c0d71b9651e4a3885e70252332401487f910a607c46c281df236237620efc7230bae077c32641f1834e002c636412981ae0eec0058c6d032a358410a941c805300a491a4103842a11ca06bc1f102520eeca388721001610541e08dd518fe008c29485db002a3e0468086dd01ae03a425b829302060b046da8e29032226a46b8452982520f046ea800b18fe07c4a388e25096a13f43f387ed243e479c3c794511c52347c4d48d7103221c446da43c18bce002c0f89471078231b40ca81a71ac23614350928f1bba37641a4884f243e1e3c8208de1135234521e0c603025207c41dd800b082a1c8429483c10d33176c00a85ff85263e0436e43c1825207c400583bb082a179c30185290b7e51c439085390a8e13341e086270bae4a3c00a85ff19161abc62b818f227a31848e6876310a21fcc64345ff8e3e069c6ce8ceb08b2035c0748675060a467447143c183e2151c29c84cd0252002c1dd84150bce180c294839728e20f042ff8c8b034e36722ffc5ff096a249434c8c650d0a1c2a34cc5bf034e116427e86290fce1c443ad86b91b4117fe64181a71b310f060f885e7001617fc71783c1190517fe0f885470a721334094800b0776105430185290d3217fc3c08c8a8bff51c42a58539096a1fa4318862f166a17fc60d469983e2151c29c84cd02520eec20a94710d421a646438c8b28d61fa625a86b518491a662f394710d324a1471a46998bce116433a8677041e1c4434c45299b6e4a3c61094710a9614e400a80111f0233bc22b85291941180e09481f10776002c20a94710a9614e416e81a9034a36dc63686af251e00540088f8118ae115c6288529896e10d460d400181d6136c00082c08007136c00182c083e351c42948cfd16fe36c470c8193034a35b46c88603251e221c0f88e111c261fa466846a18d42083a67ec5290e223862656d23722791fc6a38860e8e1716fc3078851239a4a5a2f7c541065221ca294cdd10bde04a4706800b18f616fca3881a70a5236441d1928f0d4247347088e1310a20d22294c54b0a8214e42a381a71b224a3c70880110a5117be38585ef0a820ca4a38863f08ce384a385c1290776002c20a45ff83ba115a107c7230e3e083c2ff46af99064a3c63245ef96fe1b7c328812907761c2c30385ab0bde51c42a085471ba213d42df8cad0d5e384433b860f10a2213c8e6921f0fe2346c161929519fa44f438b8e148d5f16fca3887230d5d32b65bf8db1195a4a3c0d28d90995b1b7c094871d28e22dfc708834910a247346e885bf0e1616ac3908321065e00547c086dd074610d48f98cac984336e40d48c8296ff04a47064781832a35f2385c5ef0dbe04a41cb94711c1a37442df870b0bae176c7088e150cee187c35c860f10a2213c94e921f02b21fc46b6871d0996346a385c7230e4216da357d28f0c8e3644212867f251a0e8a1e0c4fd0fce487c1e04699a8e237747098e2b1c6e170c3c787f5239a45a400a8d06825304a42e887230e4245b2294c4350a5104a609485d1077651c42a585410d321abc359947b08f61294385805906ed1c2e3a9825a8d5f174434c802f28e20ccc19486af0f0208646108b7f04921c2a610c02f045e1c2e38d8dae8253002c2e8870b02521a94947849318ca1e04630818b0e3631a2385c00b190631b42e1870b18421c3c6474c21991631b42e883bb28e21c8c39085410a72151c36f84cd18f613d425a84db184245b630985b68e1731b4a38801518ae31ec38c870b18d2323c26d916c82531c8c0945471803251c234cc5f50d3151eea3c854b0a724a3c0088456a8f3152c29c801108a151c6005946528e2002ca3c5471a8f651cca3880191ba951eea3883f728f551f630f86770c6d51ee00c8dd0a8f351c400c8c6ca8ef31840c78c64a8e351c41f583ef001631eaa38d47328e251d60058c7ea8e71744167547187da38323b3c6b90ecd50963918721284951be63a83f118f50b3e3918721059d4a3e356928ea8db10d41d1545f88c63352947c723251d17762fe85dd28bd51ae39186750cee320c947c1df251d51a62308c86a8cf38341f18c7aa8cb519463d8deb07ae3742a32d46518da0f846e2546587a60fb46385461a8c237441f38dfaa8c736c41ef8da8a8c30fac1f88dcaa77321ac9dc545f88c2372aa2ec6fd09e9516ea2d83d507be3742a2dcdeb07d637122eec7230e4217742db545986a6046aa2bc4b50b8a1b42a2ac5f50d2e186a3b3c2790ecd514e434845b24b921ce099837690df107c43945178a2e1b444378826a8a3037c26e8516a46717cc9194e679d6e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a0a2ebc341266917461a391a910a916f613182f305390b4613182f306e20b422ddd1e90b3516e62b48495241d16962d2807100fa3ca22d2cea900ee391a294c05f00ca391a26ace4d00e23bfa22cc58309ed10ce1ba8f72884f0bfc91c43c1a1760f5c8624349a82e0f841fb83ed22410b161e983df1d910a4e1f58ed2851f167c2a741f1849e4b720efc565266221720b4ce23285504a60038cba812f0454072809680d704a403e806b1c9504a67ae80651d49040e1a586310aae1cba06bc3530ed101ee118931280df1ae4948923b0da100a600c806f08fa00a408191fb078200a4a39807b00de04a40148103284a16e48e580d728e601ec017806f28e21a0c0b49215239a21440d38db7058a36842f2860e82d301bc03d80811b09040e037807b005251cc0818129032a069c6ac412981023652081c103005251cc03d806f00ea180a081c07b020606546b0410380de035c341807b08fa51e4a38842d242a473442881950352357421391b10bc60a4c6bc40d780f600bc014947300de11f420c802928e601ec037847d28f2152c06b81df1c3a06546ba91fb0c0a221c106893681af035c014947300f636546cc81950bae50946ac40d7805251cc03d806f08fa51e439081a7031a38746b8852901ae181431d402980f601bc23e9479005204a46f781031be6077c0d38d88820700a46e281291bde01bc23e807b28e2152c2a09215239a06544288d6502060d246fa412982d201ee03d8029051d01ee01481f100de11f4a3c812900f6002c64185d703be5094a3b407b825201bc23e94791c3a00440ef807b196104a600581288783221c19ac20d28510a4e6be85390a8e13346b684b50d3e30ba094c12900de51c463f8c8718da0a4c21686830b763c4c3f591cd10b2214430785a50bd218dc63081c7110e3192094c06f28e2002c63f8c6d0bc600446288f13239a21448d8406f805204a40379475051f51cc0f8406f825200a40378def02d31c6c0148da90052068c0c88d891aca4ac40088ccb00ba3292037c12928e605a40378db5032235c4a3991fb041a019466a406f82d201bca3981291baa51c42138e251c1a13f425a87ed23ce1c7c35a83910eae1654077851a82d304a403794731b2a06340ad8d70825300a40b481291b8a17746ee412982d201bc094828f001651a2147c02903e104a60b4860900de00a4a38802f051e37d40948335084e37dc29c85471bd6105426684b50d3a309219ac029066904a609480290d0a362435081951ac90a3e0b4806f025251c438f828f084e118471a83c10cea1a146cd83911c261d5c077859525990f062198d790bd20f02219d1cb058a38dc2f283c188b2384a147c16900de11840d48dba82d301bc0b4800b0bc604a433b861f0b7651c41e08851109e473442f828f086631b4a368292851f0a3c8fd4433a39a04a42dd9471032a3584a3680111931109e3908698878304a42dd87f082d3178c09486770b7600a4a388dc5251a51c40b44335835236a20b4d46d02d10a4e0088c5082d300446524129805204a40b48df283e3002c6384169a51e36240088ca5001601cc6384129a8e604a470e8011251e32c46ca807328e904a62308129251e376471585e3251e002c64194710e461c8461081951aea18148e584cb278a0a941628d231c5e024c70884df2585057630284cb0bdd04a61998329025205746ac819500161aba0aec18f034e002c630415b86660ca4094d1e323f501be01494791bca51cc6ff806f1c06175c0ef94251b1a063c6b4406f80de372c0148de528e637fc2df947102b636b40948e05069221448e6946d195207740d28d8c8253056c6d680291bca51cc0948dfe82b700a46f294731bfe07c4703806f037a372c2df8c4b28e205a46b491cb10f20a941628d171c121ae42f2815b1c0a221c6c686850c1e213c43b86ed09be37ea0adc5e50d7216fc1ca861f0cee0d242de8851109e1cdc39a8857239a4a7443b947d02b60574376842708661c9c3eb929682d300a46f281f11c0e01bc6e5816928e637fc2f481590b7e0e54a3887230a961c8419a85410a7248a400a85b71c1233e42fe86b9227a45e470241f180523794a398dff0e42176c00a94250bfe35a40c98dac80df00a46f294731bfe51e4a3880111952035c701806f0782381a037cdcb0b7e51b48e6885100de36b41a48e05025306940c98d8d110e35a206bc723282901be6e585bf28da473442884350d9214e42a387111c1237ec26685e5096a1932014c0d700de00a40088ca88053035ca3c802900de04a46ff83bb0ba20a4c0f88e030bce51c400a85bf28da473442884351c0e14e42a38cf909aa12ec326cb390c62183a149c1df052636320f8c1bd0052035c03781291bfe16fca388e0303e2381430f86770c9a32a421a8cdf28d9193603780d71c0604a46ff81f11c0a19dc30f83bb28f200a42e88e070b7e179c1cb947103ba363435b81a5031e36b46b488491c121ae41a48851253a104449441f180de035c0948dff0776152c2a081f08ba316fca38854b0a820a4c6c681df0022380c654843528da1fac42c83c1037a51f470281f1820635a40ca81f087832c1c0058dad035231d2149c1a703e3002c63a412981ae0eec149941c80df1c8c39083c100de17440f8406f805201bc21781290c0700446584129825200a4037842d085e) (ReplayFast.packedGroup 6 0x151c0c78c6918ba31ec3878715191e0a6c645827703ea17ec659861b1906173c2668c6d096a058a0fac02918ba31a40c28c60831f01840ad80210d6200a40c78d331a8607d41f683e11a6e212c69d41f580521504194863f25620644695418f8d62063c2e7861b0bf606740c38d5c831f1504194819d030e0cd46ae92b10c7d056e030815b0042087438a85390a8e063c2e784cd03ea36446ce820f18ca361425a83ed175d07d6014844b18d2065c62e418f8e421c8ca2a82cf0b6e17ec30883870ef6063c6d7877b06660ca42fd82190c2207d4225c0290332068c69943878666515410e871500521c8c2a583210a8251941c386470102079c2258470870f0ccc194821900520c840f48387041e24944778874870f2ed4588823d11310cd66d88da507da31a210ec02906420cbc10e415b80c200840148321065e056c10ec7150535056e0108061001a0ca419083930e1e1c8438a83350e461c7c0ad87570c2a18442db415b8a8e14e4266847302b61924351821d070e36c2351c3871b7919261c38da4843b0ca41908393096a2ebc1e9821d070e36a20adc5390a8216842ca80291b0234bc6c88d9d1b0a03c4966818507a635640ad8d8888e7151c29c84cd06520c841c98ba50e6a11cc6c88d9d096a3612239c32906420e4c5d085410a8e087427a8ba70a02065c6d8421d8a7215042d0802906660c84194846308c20b3c10e85cb03d24ff219ac715042b00240d3420f8052360469782771b39069e01481a71a66354413c8ce2834f342c13b827b19dd063e2e580818d461922030c02100c200a46a38db5032e3652030c0291a8e00846da8061033a31fa030c03b004201846ff80291a8e36d419085410a720cbc04080f5053234048ba8e0d0b4209d42cc8a3b022a2c1a040c3290a8221cc01080610102375400b810081032cd46ff406180520c8419786b500c21184710818f0102027c14c418f8052351c6da827500123402040ce0d064214e438f8547105603d46809175001a375426784b7178628e45e281390caa2ad48ea8b5680c337bc0148d471b6a0c8429c832f0a8e383441580f50532340413a800d1baa133c1e984b7175d008601485410a72151c38d80810042351c0c78c7f00c237bc01d86bb1c1a03ec68f84f70e2e0c0c68084dd1c4a134413d84b9177d018604080210e36063c63f846308c201841c886b50d7621240d3406180421c6c040818f18fe118c66a80071b2a0184658418f8e3e01f46ca83910d6a1d5c70687110b2a38a4077815d031e37ba0d3c333065234820c7c06528bd057601183e120850086010818f0042083c014819b034e3172010c08102ba0cd46ac802118ca083e35d800d0076085410740218342008219ac1890041083e2a0832901f221ca0aec08100420624040871100421c6c0ae85410a8e083c6b6833528ce1dac6f5420f8a82151c1ef83eb07ee083c19a876b18e10cd601d80f9001a0856424945a841f35840068c6082bb15041948873041e1aec0d08c60804300a438f8d2f07221ad46a187570e2216540ae820f004234aa0aec02907d60fdc69b800d18b900860148d550a820ca431f88730d763174077802102b9083e2a083290c7e21cc1068ca682bb410c2318d3a81030574040820f005206540d08d2a82bb05741078081005231840c48c5c82bb05742a083290429083e0ae871b0a820ca41078c7f042b1aec439420f8e3602040148d47030e35c20e1c6532539057638d815d1bfe38341f283f31baa003463f415d82ba0034a30415da8de0fd41fb8dfa8103020438d81c302ba1a7c107415d9b2a08546c68d9107e2152c2a0815d08e5070e38d8081283a05740e1941d066a47ea0e1cd951b1a0fc46c840818386003404048498a82151c42484f910d1020638d8029125202020c7c18f0052066c6954081810237fa3bdc02906660c843bd41c38e3624dc6ff81c316fe02060408c7e96ff0ccc11183210052363a0e1c71b126e37546ff81c3166b0f9470641c38e3624dc0148d47033231fc0048d011baa14e42a38e0d099e12dc59a81c3160f001c6584937805224a60418c9083eb00a46308c5d190e320c0fa867b038a2c32477c8ef0a8e14e426680291a561cd40fa8b78924b151c29c84cd166a1cd4477c1830332318244cc0291ab234bc0c38c6490eb00a46a781c51c551dae434887909f1058e35c85c728ae21d430a876b178618c40b14877863245d20f6c263208e4d840f6485f86560c7414c485982c2073a42bcc071812303c28189c690a70bd4970485186764cf2427c815101121061a681168ff308dc1b693128fd70dc43f547f38af223323f8c373049a222a3f6c49b1b551fae17981e08ddb226437681970336060c83c46ed8dda061481747e989fe16ea3f3c2ff26e91f5e98681028f030dcc12883928ec70d4c95c475b81e2000a39bc63311dd1cd60148d431a6e12d46a8469d86661a72393c55d0952023c9b5470b86f604ca0c6cff52012063473a46eda0c2062485846b785f21e12357c23b02c23c2a350d3d926bd1a7601481e88d330d4c1c9468789225102326c80b108118de1bd80bd03c1183e36d8c588473058411c90088c07189c22b45ff82c240522f7c7b502c2072a2f4c161047a454a2f2c71909a516f61a785bc8bc70e0c29f45dd98b618bc448880b0875176e80c9005031a)) (q (ReplayFast.packedGroup 6 0x17dc07889d1048e0b8467c8e711d32171c35c8517096a005c7454cf9804606741609005096a005c7fb4cf79d36401c0ce908099df17ec2fa800919dd33ce12389d185ae02f49bc89d099df41f474b819d200533ae1ac812097b31574170935296c31c6c2fd85f916c22f646759073033a00547fc4ceb97b217e438d8191030e407c00880711e612f662fc85fb0e362f645b08eb31d1a061400a8e7896c32f6438d85fb0bf22d848398e8d033a3fe400880711e392d865ec871b0c2617dc2fa85f919de041c5648b6113ae19546754cefa1fa064476b4ceb963a26525eec1b704412f665ee8bd899c7002c14f4bdd80121c5438d85f70bf2002c0068bdd030a40f481d8f7f0ece40b25eed0ff22023eb480f8cd121d52f662fc85fb0bee1c6c38a9073211e42440048f910ece0034841476590ca219c8be91810ec92d8664b8376963b47541bb42478c2618445ee8b1d179a091c2fa85f90c122d845ed834119be318c5ec4cdf8b0a125496a4b618c262c740aa8bcc963b18443098bdd0bea17ec58e87f116c208c430487530e922f6c5ef87f30caa227c3b884910d1d2c76308861317ba182458e823d0c621d4c5ed810311221dc4248869099ab188499d4cd184f633ca311c5d30c4616da59ac2330292254a2a2cb350a8a475a665c11b023a0c64664c5330265062e0c581971ce1330e38c901899771be464b4cb586da463a659c6311e5132c68db8cb1213e061c7774cb18342062474a4ca98aae4c3442a4ca584c20c5a650c3552049327e2b586b5247d32463698c90993b006400a84d2993712ac2c483cb28b932662b3931e992315bc0539186991f472ca11486f859a0b2419b44ad895a21ba155c63525dd035612791aa8177021c15580d50175322e42a8a02990f4b440f54c858112045a629c2f718a52cd62b68b3484ef1c8413b42bd89fe0af2194c57106510b161f082c498eb0b8c9c04c2f845630ba638c56725f931a62c08cc294971724525469d86421a72633c0291a9531960148d32861f00a469741bf839206fa0b8c15902e1097e187825e98c308ac9844c5d86ca33fa629c37918a531662c4921298af108464f4c5186ae5002312c9b70c490cb619692b6989708346d9470386fa1c0a571c34d15c52e161a58b84985f0d2c6864c2585ee356a610c4ab0cad307e0db8c66831b09849d84183831a060c0cc8e88983715e43fc4c07a41e02fc983846309f52fae17e8d1c97c74b149af4bc583de1ab40f34bc38dbe49ea5dfc261270d2ed62ab8d66973b15e439e4b998362195401e4b7f8aae50b25b3c1b124492d5e0b782b0966b128464d4b1186020e4a2edc5db162241b40c38eac9647063474e818720c12c560c48f26962306640c18e98960f039c0778e511cbe06247294ac99592039c07780f11cad2b265648eb701ca3972564c0ed01c63ec24ddc9bb159203640718f74959326ec72e80d11cd526ee07380ef01ba393a49bc0ed01b23f8a494c0ef01e25122492c891112a1ed43ba934906220e22477c56b286d22663068c6290eb011c79c452988be372226ac52909a921ce7ca8f99096a3e3a425cfd71fa640da2c5c58b2715127e24f87a490930b1476143358b6e0cd42fa841082f716241e3817a8ef7183c00c80a28ccf15743b0463f86fe39ea2e4c5c917da199c0aa8bd48b93199c5ea85c902822b222e4c7a5267e2c8c31f85c88ed7089c9114735897e02244da46dd824e3da2333c6670ea62fb2333c66702862b22333c6a30cce2fb2351c3530cdb15ac992916e8ccf0d4c0a889bb023e1e7c5f38beb0aa613fc2bb8667107a166c24387e117c5199e8c08353023e2f9c42a8b9d1fb62f8c9ae8df1164509c613887308caf0f1ca1346498606040231fcc1d092a2f8a2fec39f086d17268ea8b6689e319b433385b688e747549dc444ba3120c6409043878b9245a219ac6210bfa16da194c3ad009a1142169c4950f490af6254857709c909de197832100520a6436e421d8b0613c210ac2f7105107d68ca89bf028e293a0adc4a9010315749b54049a5560b540bc40218102056c024802103ea1504194819f033606846c08c6900760ddc31f8847237d07d60148d330a820ca40fa8d2f06ee18fc0d4820d18ba00ec423817883eb00a40d28d3282c702fc1bb4081804201240ad80810052058c040802907be08541fb8081005207d40cf8c5c8103518c0fa8080842b067c69d41f590d233dc8e541a7818220aa0b1c19f1a85056e024802100c102066d883f718d10186014808100c234ca040c029033e064c695407b80f20382030c19f03123572024c02100c2058c38a821502c60034197806102b61ac40b1870f0652008438a804905a600a4190829b0e46150429c871f0a8e133410e8baf17862f145cc8369034e189c2e582bd010213d403d8bbf174a1b941728dbe80f71d4c5e0848b0af201ec1268b56834f151c29c84cd00520cbc190829b0a9607d40d3421d8e6a087413b84b51b7a06146be42779b6206146b6421d9b4a06146b041f5978618bc5db800708ad069e0148db91a9606146ba404980520cbc190829b0666152c2a085390a8e17ec0038cb30c3607bc2e78009099a115c0d391e5031e376465a80491c2212d47174049962a28e40248bb6831f063c32b8b12831f18d43188bba82c701840ad86b1004200a41908539065e) (ReplayFast.packedGroup 6 0x218e3b385b90282237a417c7670b7224ca3b3c7470ece077c431882f1932239c09f88ba905f218c3b3856703be26942b389cf2616476401f8395105e235c46982aa905f15841ca839b073204342c0882f101610e4469c47d241d00ce24180328ebf4c1c05f84ab0ebd218e3b381df10c6052446991d511fe307447a91d9029e22ea431c5870ece1274325476796c21d9c3a7892b10c6156c0ef8baf12164da40a488d2975f0e541cd88550d9e48b2431c5f7029e218a495cb61175e077c495850f0a021d3c45d8945029214fc46983190cd924ae0ef813b0e9e24aa3b3c1df127e04940a4849d0ecd2ebe0ef874f127d2d860ef81410e9e239a4e7c141029222fa4d2d31f129921de0a788bc90e721dc09943f980de38ca019c395072e00cc1fc486383be4d6c45d45f7829e052445245f5a83e0ee224fc3950732127a2d3c39b073215f497b87388277126409d449f868215842d341df868215843fd413b83be05241d0849f027617d42fb874f11a517de0ef8583068217dc3fdc395073212242d3c62f2662316a09dc8ef0e8e077c1a0813b117e235446785870ff6229498288c10b4e1d3c39c88c927b6234a3fdc14f03bd1e9e119922287630f1ca138cbf1ae612bc34b93c7076226da3b3c8cb0f4a238224fc13b0aca15842ae892d1196127c47046578a6a195a3adc06f103a13923a6d35d0c6a1d06448880b087d1bd6364872f0c4e1c12373c81d102612fa0efc75303bd198e3cf88a483bf04ec46d84990e9e24843d288c503be198c48c41df872a0e6424481de8cc704ec46d85870b4d184e0a388bc898715fc086839b0732140c33384c289d70e6c1cb86e509d517ee1e392c11b5517de2d388c88beb15ac93b44c3903a02c209dc74f027616e426145319242131c46244c3a86e14d429b85510ad617dc2c0857f098614c42fa89348a6312643a68531123917d61a68395129a12242fa45f7821a0e541cd8399100620142fb813911a6122499445f78ea624622fac0450bb9169e2b491dc8a6336ac3a0927a8a2f18bc49f413b8276145a28fc89b1abd145e086839b073250dc2dc85510ad623243a7874711a62354317858126e5135e2b285611191131e317885c898723143a688d483bf18bc0ef43a18ace50da1c3c08901fd0b6e97a853081630e6c1cb80b109c90b06261851f098d091e2c7866283c3098c17b91ed0dea078206ac1b7063607a400880d48387322c4fc416386ca05bc11781fc80e3326c2b7810f095649ec010925d08463242037c39907361d82016c4450841000e64b837d254a031a000c5fb0e361c545b082470002000c01690771f6232b48778019001a2742016c71b0e2a000c2fb85fb005a42747ca8767210e00647fe819d001a3a42016c71b0e2a000c2fb8185005a27448288f830ece0034818402d83221c6c38a80030bee002c7768e5d0ece006476340038bf6426c88881850322413c0058eea8003091c5b083970e2a1c6c2fb85fb0bea1784001806f000241fc88d802d09b64a443fa87f7239a20cc0389029070e070c00690f480e300b40058ebf01d20b0425b801921e9000600187150bee17ec00090a7030a064482f800b1df5000638d8715048e000c03780eb16c2184c2fb85fb0bea17e42f084db00e2000414f900504ea2ec44d2816309f5000626d806f0bf60e841708001096e0b6a1d0c5fb0bc20e8416dc019211501c626d802d030a0aa491983a10fee1fec41987a70b4e05d432a905d003244fa037c5fb1f723e640c281911f0e002c7314003848e2d8438d85f70bf617840388003001a01bc7c68e57030e00647bd406f80de3e6c0c88e6480df01bc729819d00323dda037c02d09b61ae415486e6800701c41238b61072e1c5438d85f70bf617d42f084d3000601bc0ac802d09ae3eec7db8fab09b61ae494885c505b5135e0c284d7096a002c7be44d7830a00b430985f719c62ebc00582ef05823e22037cf8d10e63e6c7c785c50eb5000e0378f8d10e63e6c7c78e530b8a03cc001406f805a135c25a806f0a2e3eec72b9291251213f228bc02d03220bbc1608e6489af39640c88faa80df00b426b81911cca01bc72c44d79f763eac037c5c500dd01c61238b610e2a1c6c30984b909ae01c40c2819119de09e407589cf001a17dc00c8e8480e32d8426b802d09721c6c2fb886319a217dc38d800d0a2e3b0400880711e79218e01684b910c6334607382c090c732b487b44d789722d8438d85f70bf633cc84084d720e2171466880031fea03a40058e8889af17ec2fb908109b6218c3fb91e709ae33e2431c5fb0bc2218c67cc00d1d1133ce5b084b9048e33bc13c80eb0e2a1c6c30985f70bf633cc4e7c4d3175e273c14f8cf78016041a679c019001a33da677c4b904f20002373d29b2521145e76081872055070e0ac81871d7a3afc35c85c703861b9a123c015048e00245b087150e36184c2fb85fb0bea17841bb89d10a2e06140c880f11d0a0aa426d8cf28a2f27440168159072e33bc75e8ebf1d8239d435c929109b6145a677c02d01de061c81582c1002e513a4e8c9d11d6e061c81149d1830a064473e4247802a1c6c2fd8009048e3a443c7cffd033a41da123c5fb0bee1c6c38a8b6119ee33bc1cb85e109b6091c83f8e891fea1ae43c781570a2f171c16dc7f50fee4a7441982da848f136c30985fb06ee))) (q (q (ReplayFast.packedGroup 6 0x252c2438557072a0e6c1cc8663086e20244058815112212fc4a0846d2736248a331c0b1129618bc4a6875109c5169e05f809b0c91091e0ef82470162252c23684e382aa248a236c6bf117a02c423642478ae202c44a58557072a0e6c4a084e30d9e24342d38923048e223c40a8734848f1d44123894c8b4f3f6c43b44e3928202c44a58557072a0e6c25e8815111e2ed449184c386a61f82123c0b11296040c8bb88f683bf091c4628033119e02c4468814302a2198c45f403383be130c46280330e922352019c1df0b4e22fc01984e321d223022d3c1df0162050c46844c383be091e058815511a1077e01984c30132169c0ef857702760e541cc81551232121c2cd8521107a23ac4038359184610e20efc5a7013204ec0588931123e077c4798635008e16f20efc3590162077c4a491750a66091c3a2894a848f02c42718913108e091a2dec39507321d049cd44e38afa0e6c1cb84e28b4f026409d80b1072a0e64a2c803f0b4e24c42de843f0c6a1d6e02588f28b7b02c435f893d072a0e6c402880922fa205425e86c90d9e1d24484894b0b7a1ce448945a7813204ec3ff85a709221d4449945a78aee169c0a188de8b4f41242999459072a0e5c2d38375231202bc3ad80131b8e118c6e047ff8aee516401f839507321de624380d08e17055448d413b8162155c09d46e7872a0e643a6464d91224d722fbc3950732235c3a688de828b02c449e81451211130e9dd803287f3055446d42db8aba2eba123c14111c905161ca839b0732157436782da806702c401988b9114a155c05888b90aee13641cd8397028a1b7c9f58247117a17dc16ac6fb0191091e05888b9028a1b7c1fc4145816222e41cb839b028a4fac40e85770732385c3b0414589b20b5445e8145115a130c05780cb0706091a261c0b1117215dc1cd83970bee139405b84c2828b0b5445e80b111720df4123864d114e05143a488ae8c9b02bc94588bc8bef0e6c1cc881d0ec20434261d28b114d091e05888b90aee0e6c1cb84e50ede20fc2cd8247092222ea16ac0b111720e541cd83970dca22b426188b5175e22ac1ab82f705aa02bc15e881d102612fc25e80890d924ce216ac263016222e416a87eb06f622bc298c145114d130e06b88af0162055445c43f98aee0e6c1cb93eb07f21dbc189932c81a3166c32684388067054401980b111a2034449e4387814e1fba09dc561126103660d8816281a302c406b813a806702c41cd839709860e1c2be85f711a22394068855d0dce24c4298853301b2053c48f8375026602bc272875b10421c2c3ff8033124d1b9e2b8853181621574087857d072a0e6c1cb814f123e41241ba8089097e204440d853109ca02bc82281331bce313429e846881a30e1c373857d072a0e6c2ae80d08dcf0e546e640d9872a0e6c1cb80d901c61b9c27245f7870e0e542fb8dcd070e17dc0068c770aa60e541cd839701b2038c37382bc8e17379c2018c768bef154c2be839507360346298875b102203422d3c37519924122236c15112950e1e058815112961d24058813b829e247a068c0d1097d02c63a9846d070e17dc09d839b072e245448e8501016222bc3a389230afa169c46d9305121e138e1b486e509c61dbc99645a78bee1d1c491810d070e24742be80b1115e11b409d89150a020e6c1cc874f124215743338baf101e0fe42d3889b120202bc36f890f119a214c47c40b18bee02c40a388c48a630e6c1cc857d100502c623683870bee247409d89150a020e541cd87790162207440984e98aba12fa058c3870bee247427489230afa11b409d89150a020e6c1cb80b109ca236c05780b30b0e1c2a274c77908da0e1c2fb891d02762454280839507360e5c29888db07064a2c057933f11d615741a584bf1022205440d888f09d21b7c123919f12411de62b5846d0bee022404789b5120114c623683870bee130c48e446d8ea617dc236874712450fe61cd839707f111b629885f70ea6246c46285f70ef2236c2c2810d070e17dc48e857d0c961d3c23e892108da125448c47798bee1d3c3bc89208fab4eec48c47798f4a11f42fb933f11d618c426b87788a631d4c089810b070e17dc1cd8399123a15f42dc89190ac61f5444985308e171c2c48745318bee1d3c298480f8afa1d6a3c8c84f097d11b61ca839b0732158423647798b722462309c92d0d7e22ca1c3c753070d135e1ca83990ac24cc49ae43878b060e1c2b585a1093a17dc26b813d11b616e448c8387124217dc8ea88f90ac2307430988eb1be2240226bc5b90bee24642c18387115e4da448084d712421584309c3470ff5135e2b5931c870f16e42fb813b072a0e6426b86130ea6231448a8919028e04e42418045115e236c21c80bf0a7e4c1c402880f06fe01543dc87790f2223e41c3874f12410e1e11b91c9010a0c2c0178387022d184e2fb88c90e92235430981390f3e23a2464c8c51246051c09c88af0bc6236a236c62f08d9184e30988d48eb70e6c1cb875a90c7221423794068ecf12ac3afc0a1076a133a2fbc74f0bed1c0638080708bef17dc3af814f0282229a2fbc75f0ece17dc0a788b28bef1d7c16985f6905f00842a7475f8ece1d7c2dc874712691d7e417824b10c605241b191d50b0e211c3b385b9122223ec46486550f4a4da4482833b05be466c1c4892d0fba1d7c8be93a7125d) (ReplayFast.packedGroup 6 0x1e7c45c84e3828e00ca24fc41f191111b605f858a887302c43a4839b923e052401943998ada1d9a1cac3c7083e124c6d3432984c64c6a189c5890796517427d936f27dd077e249813b883e0ca2019c0b1006604ec49e88d1072a077c81a811b12620d6447980470625077e04480b100660e6448f813b127a23442ae86131212026c0ef4399806602c44688395027624f4a2c80890aba02c401988d10c2602944844395816200cc4688395009a24c21cac0330162234401f813b127a1d6c189c55d0dcd04ee058803311a215bc1899049123e053c08e9175117200fc1ac88f3277624c409d85bc862702c401980a711a1077e0a788b881a3124c66e403383be03440198313119e13fc28288cb118e0554462830528710c4e0688143117e077c3cf815511890c36255841f23ae003c90641df81a205444524153823e0c6429f40d1806603440ef815306260c34286874912810c4e0a98313117a22bc45a84ff116e14c49bc8745115a22ec1ae849f116645dc90e88a91156090416f85d086271434274415381ae054a186c7491179054e18985110a0e054c48a830d12390c4e0aa88ae83bf055401980d103be0c4c35f87d483bf16642cb8557072a0e6c1cc81df09c618bc3a0846d1006201421c803f261642d42fb873488db11b42cb85990e82155c271862f03be043428b85a70026198a28bd1d90d7e0554475446d8b2e16643a0855709c618bc1ca839b073211b401f8439100a202c401853b0e5a1b248e8810d0a2e169e4a088e909fe21544a385a71219145e1ca85f7013633c425c85168bef145c42a85f688db165c2cc87410aae138c31781df261642d439a870b09fe215448385e308d91c2e985893f0e961c2a3a0c55709c618bc0ef8395073222444058439007e4c2c85a87350a2e155c2fb86130112046c3a2835911e91cd64a0890d0e8223da331d0b5021a155c331873511ae23643a0c35915ca184a39ac4ff070614fc3a289448cc74c2c4768359279916f631a85bc8c270e541cd86cf10aa17ee91584c48bef1d1448545178e8a24fa189c3130a2e178c2fb857b0e92236a2fbc5e30aae0e6c1cc87491236246446d91771fb60434475890110060d2c36788890e59145e9dd893486270c4c3a4894709fe2502068c03301a217dc2fd866309fe141c2bc85570b32145c0aa87348a2f1afc30987510a2e138a39ac91b123247640ef88ea8cc7141c2bc855711661664271862f117605543a888ae8bf717dc27f850702aa01348e390351236027445745f78bee1cd449745f78aae15e42cc84e30c5e25143a8874c89c70e541cd8399086e202c448853b0e5d0eae1e486388627247427f891a81a303442bc8557021e0e6c1cc8313023e47649858d0506320ce4190803f0d9214fc39688891006043419385f68627034401983ab0a160c4c3cf80bf0a7e0d6c2d384e3078e055448a44e38af213ec36f873b1136460442a81551201135e00380fe8627142c189814311ba026c18183f98072041a189c5790aae0e6c1cc84d7062611b442a8889100604341fc44d787360e6448188dd10aa043499b43138af2155c1ca839b073211b442a86cf1112223c8be8803102a0c4c262873b01121b7c9df904888db050c46c43ab81a21c2c3cf814311c103460a880d0872f1cec39e86df0ca217ea186c4ab0ade029c1d784ce85b71bcc20883ab136d091e0d88cb483bf18d426b40d181a200ca0a2cbc30e7503460aa8599115e035c45a850b1162034426188b281a315e42ab839b072e0e640a2880301a20f1c6f141458aae0e541cc8805086e18bc3a888ba81a315e42ab839b0732200c18687fb093622ea019c03303be091c0a284e302a203442bc8155115e035c45a82db1156487445984870a4211b2068c5790286198c3cf853f0632047c0aa8557072a0e6448d82db120242d47ed803f0e82034448c4741890e2462331c557072a0e640aa88db0d7e238416d88d91fb642d446f803f0ef113a60a9891a89c71cd449784e3120e0b6c49c86630aae47643a0930a89c715e439a892f015224e42ab839507321d34243859b107a201c409843909c613a23a6c15512391d0601f86e711e11cd69dd866382a222da0a2c1df006602c44a186631172051448f814111ca02c448f853f06fe23f41198319023e24f49bc89132336169c48441458162077c1238033128602c433188b90f3e23942c0810d0d7e24f41ca839b07321574333814510061e5417f809b1fb642d44028931007e10e4080806d015e31a2331c0b1072a0e640a7891f06a6198c47980d7127a157439a917528b215c401f874d12611cd62ae80b1072a0e64044800f09d2471c40b8931101618d4023843e8cc702c40a7891f0162035c49e9177027602c45d78df1121113a61ca839b09d1138e01f919088db37c4454424783be00cc058824708da138c3a4891e89c7138c3a4891c89c71d2427187451241138e3a4855707360e6427188db021a15ec401883b1112166c081848511d645dc48c44e38e9205442f188ae897f01540bd449f890a127a236c0b102aa05040a7894311ca178c45c424783be091c49a80b11296121c2ab839507360e64271803f08722024405881511220554491835308da250425f84bd01121b24367890d06020a7c14e8323072607749ae88f689c702c44a586630112516427146638162)) (q (ReplayFast.packedGroup 6 0x1ad483a476790ee0ec68ea93790ece05e40aa814b144e052c0aa9241260e01542f18a5b26f229040b787bd14b202fc1d89409107e123438b8711060613ec9d28a3508c6294c36790968763126c1d8483f905604123b3d3790f3e10cc3a487668f7b08c432a93b70fe51d9e02a814b02a2255c4a9896702de08bc2bc875112ca233432a93b68eb747a43f945a99ede01947744545814215120f0c2f725c105c60b8875302e21d3c3ad41718ece1d440f08171049208ec5a441718ece07840b883510f7a08bc5c685a9049231123dec7bd107e4754427483f8f7a0784117883e909f050c0a58a04907f052c51647bd82e21fec3b3c1e1048a1cd639a8c0f02862b4a3adc1e1048a07841248c108e6b47540f082450e6a078215bc2b711391b5e36b85af89e21d32298c5af110100f632a81b1007a22221d6c26126a107860f0875302e207841d6875b0b7205243b391d50f7a4c7c2b585308f7b050457d4767a3aa14c40a0856b286e47541a08ae911322b7a3adc5b923aa2b4c3ad813914a91d6e2b5931f26d22e9c1a3856b17fe304463194370c1a2fd2298c14114090eb61d6874f03c10eb60f08531075a1d6c0a48a7b068229f45168655262216e4534475b875a14c40f08b711822304c52a8655069a4c442dc8bfe8a630eb40f0817126d215ac43b82590ece05042dc85ad109e48fc23e85310eb62e3c60e8c348eb711f41a0883f21b21d6c24c87bc8eb71d6c1a08b81186e1954452c7650d191ef660e80470556318c1f58b7a8a632c245a48b4b0a622cea3b3c5b916e230445d38c1317fe19549e843ad8e8e07860f08385075a1d9c3de8a790272475457c47bd83c20e141d6817106a616a43b381e1070a0eb40b886bf187e157462283050f0a2d1c1a586310e5e22443da85bd178e058442c91df007e471c619476783c20e141d6814302961d9c8ea8a048ecf1ef40f0838502860eb40b883530ece2bf42d486bf15e2155c57d85ef09222a4c0818631060a224444987b50ee22064348859b114a471c7ed803f10b22ada452cafb152618c457485ad008e0aac8ef8859096e067c55b809b1f691ef63a481e08ecf07841c291d5075907860f087bd0ece22c23dec15503c11d9e8ea876683c307843b3c8a50f7a1d9c458c14115f11d9e3de88a502e2052453c8b8d0ece476461f8df121d22f1c8cd8be88ecf2d1c60e87668f7b0554452475b86c61d6a2f7c3050f090786607814303c10eb645283ad171a17bc53c813915f21ef45a381b10ea2010c62288afa34222b693688448f7b05c41a887bd04a64c5a3decb8d0e92311c1ba85ef14f205c462283050caa1ef48748be88f7b0db40b78591231204cc02a80af04021eec3de91810f9e19c43648cfb178e098417082b090a7195465a45ef971a214c2f78b468ecf4eec61945ef86a61d9a1d6c143029617bc1d68a1b02961d445168a7b092218c460d874914f90eb60b88351140a28b498b82530e9229ec53e84910caa22a43f98a69113e1dc434786090c1a297c24983ad115700e420c45ef8286214c0b886bf11562a9c5498af1069606c442791c71fb600fc55b88550bde2242455c35302e23f3c98b48a9890e18bc60d48a7a3662152452cc0f029629540b88b7110ee2cac60e93bb17fd21de1ac93ce8f030d4c2d4c3050f01109e1268426883b10742d441e1a3aa2b4a0edc3550222098c05e837b1a32027c0f041d583aa076c19b48718a6632aa429c7fb02e1213e5538ae9183a2a4a41fc62f0c622cea3fdc0990e97012ca2c41718e1605c43fd874b13b605240a0896105a625e23a5c74b028225e23a5c14912c21d2c99f89868e9730743a546d18da221c43ff48318e4247d20b8c14f0ff500ce0198170800b00cc00245a9806616a2410c03325391ffe01988308ebb00cc3ae47fb8ff61c2c3a989c48ff71ffc3fd42bf86e60d440db82bf0f0920763178e0e902f1574367873083a306c411481d090231954184c62f091208dc904868d06160c248c5480f845206c45c248098daa1b644db47fb8ff6051c52a47fb8ffe1fea402c34b19291ffe3a9870a8ff71fec3ff48038026005c69f47ff827a2b4a3fdd1d50e161a8c5b886a3267e2cac60e82d317fd1eae0258cea8e171eac4f4870b029e303a3eac3590ed11eae385815102aa27123bcc24f183d1d6e1af8b908e9b1c2464b474ba3aa266a385c7490e150ace13082b28e171d2c623874d0e961c2c1ba8b8d06da1d6c1a98751188a195411b8767168e45dc6b58c328ecf30743f08c328eb727a40a38a788e971d2c3a6d1d50e151d2e3a4874a8bbf057c2ef474b82a2266c4f6836d0af21d444f584910caa08dc3fc814b0bee18c44b089db22ee261a3a0c36d27251bd637a872c8e6b08bc5b8470b8e1627a409e8af88e17050c0a889788dcf1eac0d546638f7e058a309c263274517de2bc934a8b7b0c142d3c09b26ce42d22cbc63b01a9162e18086988a770c0c68445318caa0e6a28bc6c90e3913ae82d8c9c89d30934271c30124710e6e1a08235241102c63e587b906ba08b40b78d6e80df17641dc40338066052c058806f073510e61a8943c80df00cc2b280b10066042c274806f103a138c45c8517128604e447280b10872252c1ba85910266211c05784eb1225145e058803309c622e43cf813911c913a6058843912961604472857d1286) (q (ReplayFast.packedGroup 6 0xbce17992ae8cbb0d944bc4641862a09f206ac0d51062190431d865d1b151a7617b82631b3d035612781b706f60d64087869d01aa0cda4bcc2e916ad1fae3729346818f031c3f5497386a650f24b5c23d10b10d868ea8a2686230d8c1b08aee828b0c440a291d50a19253e0aa8982862305148ea93f30e92050c0a8897f0296253c1a9875112fa050c0a881c312d2090c24385790296253c023852102060d2c155884d18c6222418883eb22fa1cec4b986df24f614d465546d399361b4a2ffc23d0bfd258611d8858928b18d454b4935808e284205ac02901691cde3178a08828b24d43a48145128a1cdc0a88996928b05140a889e08e6f051449a857903861434219805502a226140d88229196a19543a889de8a1b050c0a88974828b1cdc0a281511341051639b89350af2070c24388ed26f205444c8898106d2052c4a9835301ae32ac29a935d0a422224286917d028923b60a1815112d51cde4a2893502a21cdc219805512c2070c4764961838620444abcc1d1315253620d82948e6f0544493857902a225140e189430e6e252e2ca92569293155440c87db23311cde2428736928f052c4aa49458ea224d24a1c14312d124c60a58950924f050c4bf48ed983a2632288c0472815143647685110a1a2de2492c9d7073e279a48ec055237523d6087856f1222247234bc69711e918f620f863c81630b94058481d8ac2207248ac14f16691c9e49389308e4324540bc4295821e4e52145c295051512b639084ac8a07140c39348dd86c22372294c5890a51188619e8924866b188419a41ed86aa07b24a0c35f06c60d84556493f890e270249ec62f273524e635c86d0926b055449a475b8eb6482a3b5c33d0ed524d60a881c327d124ce1ab80a5023524c64988b7504862c12498c23704522cba497cb05008e2db2496cc0304862c9a36cc6c70db216da495cb77166230746024927849608cc11f8b0c924711bc65d875692431c4427d491f8e224b0248ecc9b1921246e38884f88f8f1c443e340b5836e02d2489d1d31226509a48ccbeb02f124568fd92c9058613ea489d1d32531244639192ba8b2f052c4a942a18ba60a82133cf5f1d4e017479340b584ce02d419b426784ce05dc2cb490f8b964df2486c19320cd242e0068009099d134638484d082d305a448684b7002a242a486cea5215e0644834490b9caa3e740c88f8a921342bc86b819320d1241e86790b907da3a8a482d0cf21a20fac85c48d791ae4372481c5350a665172480c10711d7005c20a478f91d627443c748ff91fe24044758903030a3a2c25a8e9892073a0c25a8e76920306740c890051ffa12d47fb48ffa89e23fc4e88187289923fe83f9077096a41c231ec4930c7a337247dc0e111f6067c47ec185212923ee882818920e923e68818185212523de66988e48a9316ac80745478a92151a47ad26528a923ce97581ea91e3474c92a84fa91db2664285899491d7274474847c78a8e162493d87c700420cda2a3c5470d8a0cda2a5c54b1b5600823e3c6c5018a13e2398c7c70e6123a61fb83eb1d89239e5e88bcf073e2f32472c3552349238629a8c5e91bf02fc04f86488bb30ee42ec8c5691bb0d8c1ae8aca91b7124460d416782ce1b6430b8c5491b312442438a6c8ab315642a98a5291af3e9425d90ba91ab107c24b847085b7125c2c483c70c320b6c1ca48d3809e321a468c0a109a1233e006801701fd232e20f84710dee13c2464c01503d5231e1ac9174918b005c90c48c18466092c4cf48bf849608cc55548bd8c5e08dc34648bb8922121c60148b9878e4b1a322c53525bd18f6322863d0b6d1fc6122822f16ed0a76384871105390a2e014828a8f7b0d8c1b6940c85cf0b9c4de82df135d1ab635684a48ecf005c00484148bef0f2c37e84fa85db12bc27c42e785ce0bb45cf44bfa7de509a1d8cbfd10aa2e8a0e1c595076217dc9dc924b0296050c3a88a0909221d2450583050f0a27dc3f988a11032226c8c08579115228040e186951406482c25f83768d2b12ac2b68694897f1d24505875114120c143c289f717d627ec0b784bf0f79070e1cc81c28bef45dc1d8887702a2050c4ba876727e61e141268373036e0d642ca874909d21d44a1e871b12fe25b492b896f04920da41a385f718c6194430687f1197a0ddc3028ddf0efe1052459c47f24151d9e3b383b102a2050c43b88b2916f0f1c20a48b392d605440a1917712ea1d244bf859511521d4492b4767876221dc9f943b182224de41d8835922ee1d9c1bf81b7009637c408d8ceb002a14e40f381ef066e093c97282689163079c0f585cb25d11d9e0a883b10ece155c45888b2916b124465448b381ae1e7c9bc8749137a279c6f889af00960984367945901120b8497f48b182a21d9c1d887511be21e7c8bb88b1134e26b4454898e916315e406b879f22ee4de445889911332265c1b48855090e2224654917d0a161cec4ca86df24f6012c29a91c49163035c3cf91771162276445489e491630db42bc80d70f3e45dc2ca8855111245f43f9873b13be1b7c2438ca9009627549df91c491030b8c5df4767876245dc0aa876702a227044c993791162272c4408df1060d22c644286f900aa325c3a2865106122722440c76702a205544c9822f076245dc4e08487115227249bc89b1132605bc44092711be2268a440c17919ea) (ReplayFast.packedGroup 6 0x155c09781c303b629545208739114220648ce81fd14a2121c2cd84ff14a602ae36d80aa83fb076c5208739113a1dbc3728591106e294c25484ff0de24fac05783bb0266235440481fc825f155c2bc83031426504c0d8895f0696307452c8a51092e04bc52088df14aa1ce444d918116fe1cbc3648627013e49fc968829e83fb0c0c1918319198d04be1b68263025e18dc32780550dbe05b439d918d03f9169e18185a6889f052c0aa844f02a225644e5836d0af2155c2ca870502e248744e093e7090e260c34e873b114220640548aca8d3b1b9434e89b08e0b48740a2444f869e0c040a8844f0e0a2b7c385c375069e164409980a528b2004495780c88e0b1c140e189510e16257e31888da8e0b05c4382870b8ea22592382c5570af2236c32a87f3092208dc4548627113e22844ae877110321a3c2cd860d09fe256c4af86db09261c12227c34f0b2a259c3a880a90aae27cc248898d0e1615dc227859a931b20f48c081031be22632385c70b15bf05142b88cb920912b2e42b859a8a0f05bc834430d864e0084249830c889f141c27f89e68767197c20f84ad136e18e41d9844e846b0dec13182f51b45089e113823494f71fcc525873914f52b062ab84ff0a0a257c37a895a93bf124424389de903f02bc3728739103e1bc22d7c303013e33ec29d86d50b5d2a4e1168a2d85ca1f8a41bc6db106d286e328839481ab1bec06a4a05836a194493549ed937227c437289e88fa7160405b86e50575070613083430fbe07043e1827e8ebf15b43af41c18fba1f7c3e99181038117f600885fc850b215436780910509255e1a393908c0722243dd87d30b1e49ac1308651036a2f4a138c3470d9e15744f684a90a024d3a136c347230209c20dfc1b10c6206fa0e6c41b073a180a0dfc1cd04da06fc4ab44f9991e13e24f6c6cf19990736560826f255a07324cac9951d0641540ca900493d70e4481349e18c6a06424eecd3d1cfd273e3da8d38901b23a440649cd802e26ea4cfcebb01c63ed24cbc70f192d26564ca818903423a624cad0a1030e3bca4c0c981132a067c0c2909e932b414c0c990009303444c813818920f506464c08191032606a474a4191a13e06447774985930a26540ce819f1ddd265675d81a122252616813905303523a02474c98511d226f24c2c3e507e20fcc7644981a2263aec0ca907a92eb3b7ca0283df1d9d2036a178edc8f932a540b08ab885830a041cf850f0f922034160497185fa4a9a4abc22b268925565ca816f17dd20a61da84508bfb00644ff8456867b12042fe4095867a02523edc7db260112fe8e593ef0b12323c25f47e386c61f8a3a1c0bf020902c605882e5045a1f7491146cd85ca2b1a0dac37d271103561be8829245e1d0a045c4811a6100ce1a6826101161b2c13c86cd062e0ac40da803280e303543a9807091831264460493d846e32d2492d1b3119923061e3876ba4a249da3b2c347069a2552038c0710e9e0352272c39f008e0aaa173cddb26b901c606a807105ce27040a4933f12b90e6e306868e85cf0354038876505ce1d1c4e589c923aa275c4c942e781aa01c41738149267e2592173c76523aa0b9c244814912a615ac3779437007e26541a085dd073e1f544cc42e78eca4754460835f0ed60b9c32a848907350b9e3a384e5091215ac37783410ac224f4a1b803f112a17743ba8925071202a4173476b8e8e0dec9bc8e7b02e2015499f84e50caa15f465a830b27b91d9699f923c80e30354038876513be255c8ea899e8ecb1d944e0876b23aa264a3b5cc1d13051d961a0824b0ed62614318814912ba15ac3a389e106c647544cb86550eca50dc346848f13991dae3a3876b131a275c8ea89808ed70d0462d88910f6a18bc125876a903b12244e744e58292259a04ac09526c501c606a926700e227040a0897480e318bc4ee89830486011c244834b12e248f42b5935d18c60aac44488910e8e50dc8be881b0eee202c4e58377103a16043ac8d3507d60fbc1ea852b0dbe270c0428071024e13940b849dd8c5e15841a0824b127a22443da814112d21dae8ef804718c6067c31046a18caa1a8216ac3eb21b1025604a876a81ab03543a882d493ab00ec9f640d585aa27744e39203248a03544ea8233250d27564ea8989138e26e44f58df1135527ae1ae82df0ba21f544f140d5938e1d144f889d5131203544ce87d513c637c44d58233138e0d8c4edc2eb0ba1275660e928685ab277416a89d519020d444f789db133a0dcc0db824d0f0a475416e897b09d21d24a1e87c7135627c44dc818d13d1276e4eb874913e1275e2b0862f1022017c77e49d593ba27bc16a89890486011c31985ad0696316c63188910f6a25ac8ef89ab033e06841808ebb000e3ce216ac9d513ba2674922875713de4a2c44280550612194465d82d5192d27568ea924493a316049ee49c5808e18cc4e287b0939f1fe44e2c51d1df926f6894915507da3b7a4d2d12f2276137c7f44849a8320d2442448c1846e23044c948f3868e3292150c8f306560a824d0d1d527cd266e2b0893c9323285c3188a6c931700fc4bcc63102061c0e936896a83730bdc131811112f232840dc8d130daa1c0a3f5c73901661faa32ec2610cb914b629684e681ab093c1bd8359022206dc06a498786aa0bdc1318cc6846b08d450f49798222328417b816519a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa9c8348fe1215e0abc38890de931f0754874898e9347055451a498f856e1ce444d918123aa215406a498d8e72226c8c0866f82aa19bc509415b89fe056a4b7c85506ca09845b3490189fe32a2120c22704810b160a8814312ed031e2ab826b018e0b1424591d527e5213e1728a4c8653026c181832909b205aa162c5a70589213604d830326cd20de0a5815514a51c1604f83f883b715dc0ed82b6858b031c13586d910d50ade0aa8ff083ab052c0aa8a5a818f09ac0ea848b23aa031a081c2b70e71031e13581d509160dcc1a781430b2a2134902810f06021d243a89239106e495c111834b0c62040c444889122fa1ed438281710e72213c06382630e120b148f0484f82a225ba382c7052409075613586d903a91d6e0a58a828b7b052c50c41d58b7a0752375c34b24d107563a881430e9221244ac826b2886040c444917d0dd60754466875a8dd7050c4ac9443020622248be86310e920bfc1a7837324721dec11180250dd626342cc86950c1218341bb8901109e13fc57b8739158924061e3803912012636a2181031126206442484910b351bae13186eb18a6331a4acc14b13e925460a58a02909315e43ad46d9a3aa0352337c10314b119a62488a8287030c0c36386f9070219bc3348c930db24bcc38e45118a2249bc54747ed8cca1fb214bc29725ad0d266028739179d034620f80d0858b00a414d4293a83221241a482c5052525261ee9148928f3bb473584e11da123b60039322915b1bac629476d9b0e1db433d867f22bd1db68b3868522c11a7689a84e11fcd122e24582d101aa4fcc0a1874902a225fc90280a912ee155c27f85bb0ea225f22ddc577092216ec6bf44798e3e163c23c469b95ea040c548448b82e21a7416880d509161d440a181c30e921a6a3adc14b14151a6e60e8a9711522a62245c1430915168e20f84970b12168a2a1c6390a85122e34e82d101aa122c45646958eda040a245c1c30e92122c5478aef0ea2257c576448b8e923f6c34a875109150e36308869b0d4e0e342db448ba8861d6c1bb814b09151d6e0e1817b072a0154328814b141627d42bc8229048d122e2458a0b140615e43ad48ad8d3a0b4406a8751028a16540e1924b24ae21348e3803f107521360a88968907706c411588ad020520de0a8897e901305543f9c143159d1fa60e193f48e172a442858a8c8d3b1a740b846f1983a2a5a36dc14315ad1a760aa82d101aa050c34e46a18c620d2c350469d83862a2c9f9886b1fb64fda327c655048d0b4606a81d502862a6a0eac2d101aa050c3278749155a15e42358fdb01361afca2c8aa3154a00fc24386db0ea2070c0ea8aab154e2a7431784ff0d3a1ce236dcfdb1546121c04d9459007e1afc5528a850ea218d429082ab155616b425b824304ae3e9a34ec9491141193e0a18155153d181e2ab810309164c322cbc32305fe0d3c98a41d5a32e14e404d810f05fe0d3c1b882630ec60754957446b8286052c4fb42d181aa23b2024c04905a1090650682411461076e2dd873881ab11ac06a815503b6181c06a815508d6076c5a987fb02aa035423581db0b2e181e0a58a228b2f03540aa846b03b62d4c0fec7510db5076e3038597029616f40fe81db0ea21d243cf817105fe28a45188a25146618bc39c889b2302352491045978b4e165a303c60702961d443a4879f02e215dc7ed8a33146212442ab81fd03b6289441b87390fd228aa303cfdb0b2f052c513446b81aa181c23580d50602165c0a2815102961c2c4a9459782a2130c2cb460782a2263a235c0d502aa0e6e0a8899281ab11ac1cd80d502aa181c43b86f08c0f202406a8607029628fa303c46b03860e6c0aa80d50d3a193c0b88577060a20241a883750b22462402a860709221fe432a87f30c4e24f49f081af0016001c0f747f38fe6228440c85770aae166c27f814b147120261cd846b02aa03540e187fb0c9d1a7623581c3073603540aa87510c9f2eb45d393770aae193c8bb91d917462e9424384ff0b3643a441d8dd7172d11ae235815501aa1a74378c7490c9d1a76235839b01aa05543a48b0f183a4eec5d1446b873611ac06a869d0db6052c5078a3f12be28f236dc30504ae18da36ac04500862c4a34ec75108d703540aa8b0f045206c4235884d174511ae06a815507364eec327439b88d603540aa839a8c9f052c51a439b8e920e6a303c14b147911ae06a81550736181c32784c308d5193e0a889a7135e22a44d6463d8dda002c713463786ea1a62303c15501aa1d441cd45598b2247ec91788d488d705444a3439b82a2268a097c62711c903561cd812f0b5e03521cdc12f0e92035409781550736178c2d3877b02e2052c2ac857714b2284c5298469892213fc3eb439b8e8a04ba118c23107350356097874901a9113e256863c81ab04bc920928b06ae1f840a2859301920bdc06a432d8dca2f5213bd34119f504be0aa844f029604bc1ba879f02e246bc17f87510b7a09dc12b81db02f229340b78cfb02ca1b6c38a8a7709fe41dc7fe819f213109de2de83750f3e0bfc1a781110b2a07f40ed81790c6e164404f8cfb02ca462468486d50db61c2438a8299020e09dc2588573000e0cb42348c4f08d6181c31146378ea21e7c0ed8a7b1136460417f809f19f6059402786c9189e189c91041fd8ea20dd412b91ae825f169c52d85790606) (ReplayFast.packedGroup 6 0x1b3c00d827f0e92090c0cd855302e22bf4234419ba7760f1c96381610336477c56142bd84fe1d2418283530aa6006c0638abb157a257c24882430c6215e416886eb0d2a0af41b986510c1213fc34c93d3156e0e541e385ad258e260410684be855f050c063801b087e142c157926f0979142e3a4827e855f006c1d98553288a21242488243057a1bac50d82ae897b25e4a22448781124a021d9c01b076609fc3a8848704fe1d242a9801b018e0ddc2858143091a1b3c42a8ca9111e14942bc8815010212f4044839f209215c4577450b82862aec55e85790c0d121e24384f78ea209fa256c9351489121e13f801b0e9211c61bb94450c0e15ec424426984d232da21fc14b13f110de00a8cf68767142c1bb427f82aa006c25684710aaa05541d9801b26ba18d4448880b09ee09fc2f2809d10b6047c3f7839d064200fc4a6843e84ff006c1d9815508e218d49ae88911016224c40c84f7086e031c13f8143155e1fa454f86cf008e121c976841b0fd909fe00d815508e2031c0a1804704fd10de1bb83ab086e179227bc471003605549ae88910f6a18d41d980c70a42179404e87ef007e050c27b8aae8bcb050c56845218bca05c427f84870a4117962bb857b15a509fe557897915ad066e1a1816104fd06660cd81991dbd149e8e58e2c88ff19040e543ab813a12ac1d587ee886f11fc2aa839f1166149c21b447188e2006c404454586ba50ca27bd3f910b112b60a18a8a89431ce436492f884ff0b8413f415b82b605c2238d3bb076511b655e89db15ed0ece00d886a86fb183434a423986fa1bec95041d386ee189c068414d85d608e200dc01b0e92053200dc14d0e8a0ecc0e9846d08fa1a1c00d809d2616001c00981290bca041a00dc3b300a6074c2368687018e028401c801a88db074c1b081d3029a0ecc8ea82590e4e11b200dc3af09a6416c00d446d88da05c4029859508e2433c282940900723ad2238c885094a119c70f94388427084c104925b192d0ece0e9814d02a704442c984ad0dae0ada0a6c14d0766074c0a6817102a602fc6108471091a5022238c1d3029a05c40a984ab0b1a02fc27b92831842349c98384632812028407f800d27fa0954387890487671e7c0b843ab813a15bc00984ce829b05340e98361a6160274009800727c2076e38b84d283ab121c537414d8296076c0a5814d0ea207540aa8a51183a0d820eac14b03aa076e0a681550ea2284a0eac1d50ea205320eac14d03aa052c246847d03a605540888a4f0b22107c25683b308e20eac2a241d5818e1d7c0ea83430296074c0a6815521d2155c0ed82a70a0a226ca04918109421bd23afc14b13451cfe36482b6829b074c2ca814d0d7e1d5a229c62f164d05360a591d508a605345368a1f183a28c20a6c73f08a6475406a8591108e05343af88a914191d7e1a189c505ce28920a6c0d50aee285c5148a45048619540d8814d196a2474528473fa3aa114c5108a6f183a28ca229d3bb0296114c2bb873f06ea16448ea90e9231229345088a4b144a01543adc2430c9d1cfe22981d50b2247544238a251422257c52544538296114a260c1330a7a1d7a229c2a503a647542298305056e095c0bc87150c79114e4c681d4856f02841da84d2844f0b8439f414d86760adc0a6822683fb0cec15b41d383a607f49dd845323aa1d243eb84c1183a055459444c182aa2ff2229d1d501aa074c0fe93bb0bc61d240b8857709fe1d140aa88bb195107f68ea81d303fa074c229866f02e1114e22984c123aa1d6c3eb80d521d2206c5948b1f068208cc15b481b82aa30745fe47d782aa2dba3adcb45186230745c5452d8caa24f2229c1d30a5a13048ea845302e2074c337c0bf0132135c6654453a1d203540aa84530922121c42a888922fa1ce41a487510b91114e06a84ff08a516f642380bd05fa14cc04c93af023914b626081550a5a1e7c693892a8a5b055426081710aee13fc8ea80d5195212442438c3d0ea23012260d3bb03a5104e453873885b70d7c1b18a32854f296c39c8a4083a7052c8ea82a70b7a074c2098a66854f052c16d85e303a6503c15342db83a60b6c2de814b14ce4754209cc1d14550b6e0a581d302aa475406a82db08261e7c1578a6914fa121c229c5791951104e5288a13183a289a16dd1d502aa074ca0782db082615dc06a8451890e2402209c37514de16448748133103e291216dc4ff03aa29442438591108e076a15bc2df0fc5074e2ab814b03a60adc3a48836857b12443eb42b783a6178c153c2af0e8a1d242f18171095215dc94580af018e268c3378889111e1b3c654881b102a12f423e82bd073a0f441dd94090072104a0e9c0c703a628e450c8a77106e1e7c53882a714ea0adc2cc850514ba128422942b794321e7c53883750af2031c51c859123aa43a40998a2b148e02bc39c86e5113622743a0876f0a590a9e4af91d51455074e0e9879f055e1d4415342af89fe05c2153c1d30f3e05c4874857703a61e7c8ea80d5054e2154444917d14f61ce451242a7916a1d6a0e9c1d5131e05c415381d30a160b6ca0441d38a7e0d6c05f80c7134615e442a86cf19522224447847d22fa205439d86df24ea19140e984a7097a13041ce808909ae1142153c98f02e214fc1ad80bf1a4e4de40ea82590e4e19bc444917d173a194415383950a165022153c2b711e2)) (q (ReplayFast.packedGroup 6 0x88c1b883050e920dac02b857f068e12a4367855d10aa2224447879322fa1ee43e2812b015e097c0a1808901024bfc14184df0eb2312461d8145833e318a0a1c305020104ee0018057068e30543ab8c09046e215444487930cd62f4c8bb8c01091248243288238823f058459040d5800631043ad8b40818f45dc2dc80030e4e2b545b98b2d182a018602b864e803718d402d8f60800705540a5801b00c2031c00191d52409000e0a887510006259c2bc827f0eca254c2ab896513ae23344af849112ba226c4508931230220640e1859b02e21414560849312b5031e030801b2481018600d80c700c21d448ea81511296047c06a9177238e262c2ac411f8b3213a42bd40d5828a05c4189861301ae0b12030c0c723aa0182063c11f00361d440a884c30276031c0b880d5068e0d4c18986130286074c3b4899883a7031c0b8857706a61da44ec93dd13c9050e001876913cd04ee0a8894b24be15548bb850d13ae000c493411f8036047c0a8814308fa123409d89be8287054449f411f80c203540a181d502a2006c23c867503a6047c4e141d38036074c2bc84b30c2632a40b88d772861075600d81c302e2054430987d51385074e00181511395050e00d839b00c203541a382bd028645dc0a8801b129e257c4e441438af2006c0a889c113264f744e44061a7e6006e2a58607028647542a586070ea2074c0a180d5003607a4030848d092223645318a75009e127a030c14301aa074c0f4801b038605c40ea806114562894182826105c20ad405780a1020101860e981d5028603540f4801b038605c423480611496075e292873880c3006c0a181790aae070c0b880d50aee074c1a3826b06ea0d444eb8655046e16ec46688db0a0a226c44f862723021dc4396868f0d92182418293170e3a089c0888a451486107c2b683a900c2115c36181d688d329d42348a4683d3050c00d81c302e2184c42a8491111243a48be858883a7050c06a801b038605c40018a3303a6184c53b830503aa05e4526816f05c241dc282943914c90756874814283a7006c001847d03aa07a4321825311a5050e00d85ef0ea2050c27f8a0308d6179450080031416006c0e181710aae51142dd88db0a0a074a27fc46b0006050c505801b038605c42ab84ff0b7616522f2c0030286282c45485958ea251122c4c7391495152e30394350a9514f61bf81330a7a14cc468454b8c0e16549dc80d5144e000c52d801b038605c42c8884714820a9c292c6e5113a1f3c15942bd82a2000c30389ca83d3000c3344177821e199415e40b586b2043c332824f036e0de4418852502ee02d431d81e8857b162415e44858ada12122a1c59102220af2242c3b526b10af646a84970ae2107c2a583cb0a9e01342578542823f107c2b889c9092e013441440c78f3e0af2001c745000619043a481550b2a4ee406393f3216a00fc0e181710aee45dc1aa811f0aae026c36d85e50fe613fc31784850b360c0c41e880701160fe41bb46418c82000e00186d88c83000c3a4815502862aba238c35505ea027c0b292ae8007000c3a492410e8a05540a58749000650d42388a268c2715dc48044718e92000c52c84910c26006c2f181710aee19045288153009e294c2388ca88c83124400187490c26155c2f181710aee221402a93830612224c32888191c3e166c27f8505106e50e4a04461380061d244354451847e092c54b411f823e4fca001c1550e92000c0e18145003615c49f988851976013481a801708ce4842001c74902e2114430380030ed20e1c1ac804d08f305444d0894e80071d240b884510e8a221494586070706163c2bb810f0b2a215c309857122ee11e466784b10d8201340018531271d184e0a883131952270a228c5770e924fcc00d917723b21fcc22885e48c0f21dc00d4145828a070c00d45998036031c2bdc14312d9156600d894280670d9401945558036050c4b4897d1076307401f91c70a19154e9ff8b268a8b010c3574525849e222a159c2e10565148600880150239142e7a481151f8913de112816f1fe512fe8c08789069a217408b8627007e4b3a25ec16f0205122e3de8b7706ca2f5a116c33b045a4c9a238c50509fe293c24f8a5285bf18bc16f933288d31954113c261044d040e3728102887f0bd4309438d8c2a0e3219ec55b06790a161a28284876715f43f543978aba4d4a1cad445244d0df619d85448627277c03842d19a52156215ec35315bd0abe1688b5884ff09ac245419b8dfa0c4a0adc58f1195006e0cd815b04fe006c35f814312b1087e0238f18833709fc3a8827f0e9209fc0ad86bf00360c14a1c9445047a11c41bb859906f9056e00d815b287e050c27b815b00362a5c248827f03360d4c0638a87060a1d2454c857910aa32a444488910e1645f43b888cd150a4eec1b98a8f0b5a0e4c9e9862f04461a4430480391309066e00d895902b7050c13f875102b609fc0cd801b018e2ad41a98af50d36124412188910d2a1ed4306816115ba4f4c8ef80e109262b9a0cdc15b0036050c4a8415b89ee050c13f82af0766006c15e819b10aa22443da888f0f8a22248be86cf0e920d4c5818579043e2aac60e836d15da15c42499175072e02240ad421f86860c141a983730d32088c0b091df15da15c48e39175007e022410f81ca83370ecc15782bd10aa22443da888f0f8a) (ReplayFast.packedGroup 6 0x122463182ab112218241ce87b50c5606ec06387090bbe0ae20eac757191a006a0e1c3470ac218d441a83150e61031e0238633039d006e0ea875303aa4da400d80c716a61d1c5ae814115364c145a88739113646043a78b5b13364eec5aa40c783aa1d4c0ea93690036097c2be80c70e9e21dc3d2872708fa4eec1b6818f26262c6460e8bba818f097c2be81d50ad64da400d80c722ee47640e18aaf15660d049ee931f1575070e2be8141038609b2063c25f0afa07549b4801b018e16e411c40c7a6d21ba42b5826f17461d3c063426fa7ba09b698f8baa84bf07543a39369003621dc58d8c1d27762ef211cc1411566307454341d5803607542d382ae845b226c1a586311a0507562d381d483d3376c39641d58006006c9dd88771772307458b41358006330206ac00327a9006e00d80d50d4621dc3a787270e8e04d40ea9305277607a41b08b8b03fa2d8a0f4cb7503d24f8c5b641e996be1ce45bb413581aa006c43b86cf0966136404c813483ab035400d86a30e8e21dc0ea81e90e9e1c9c3d2847d0e9e4c149dd836103f208b42be81fd0ff22f9a116cc31183a2d120fcd4470c6218bc59c41e98d9e12a425981d510ee136400d80d50e8e1a8c98288ef0e9e04d4393808910aa466c04088890b9214048be8d7f17bd075643b80d50e8e0d1c0ea874f0d464eec1b08c0d1652302c4e28bfc83ab035400d8855111e2054444917d0aba1b3c25484b310ee13643a386a3260a4eec477813501120204262850111ce1ce45fd41358ad623bc01086a30e9e09643d293050b0e043c69f9175026a001c22e8011259605e42ed41d3826604ee18c8caa81ab000c06a813b16e60754651826b273a0d1c43b8b0b047e4eec5c185610c6a4cca09dc00301aa1afc5c38749172a07542098b6481ab074c09d81d510ee07e49dd823306be07a4001834717de30ec6218b4f04c2027406a41f990ee075409d81d30d9e4eec11981f903d307f40f441f9800630ec8d68b4e82771d1409d41e980062f8460e8b2083a704ec3a881d283ab43a400d41d3800621dc5968c1d012904ee00d813b070a1d5c001835f277633849458885015e015411981d323360df43ee87b90f961f9436f8c970ca249ac0ea8309188247645a641d5800630b48ec8b3c8297158416f413b868e006c08981d50eae1afc874813b03d215f439c889b230221549dd814a83d3000c43b8b4f183a4eec61d413b80062fbc525813b17c9075600193bb0e92300460e88771659074e0018be1183a21dc5904095a776300200dc09526b6006a0e6cae715b6055625481d281ab06c42b08635008e20d440791190d921edc29787db09a5006e001801b01aa2aa48ec8a95183a2bac026930a803703540e6801a812b035400d81d5013a02543a38d3f23b225049f88155155a07f454e82fd26cd05568ec81e9152e30740aa8aec83d31d1c8ec834703d235fc45187750f4e05540fc41e98b7207a204ac003013a0e141a38cd915522bfc11991d926162a5412c803f036218c4959809504f2339c0df41d581aa006c0e687471282075455288bf13b5075600d80d5039a1d1c0ea822c83f307a40fc86f115d907e66bf89d71136318454741e99532307457741d58fba1f7c8be918110aa2bdc6bf8af4839b000c66c8af315521b3c2ae823305d6175a0aac09d009a34fa06ac141003703549ad801a81ab006c3a880d4823f000c08f40d58006006c56a8b73021a15fc02b836b0e8a305c43b8b2d045206c406a8bd305fa05549858c0909521b3c41a8c010ae240d4090808906360c640ea855d0d9e204c1368667039a13120aac00300362b545b980570e8a305c43b8b2d045203545e982fd277605520eac7950f7649cc0954155800600fc5b98b2d036208a456a836b00ae04341a38c0100b618d441a91190d9e09bc1398c09013a3d520a8c55d0d9e10a421585fb102d03561b5810d068e02dc13086e50cd645fc3ca87990f2e0c5c3df87cf03f2317200dc0d5003605443a98a9e82a303543a9857f003603541a38b750e8e2ddc0638b6d091218bc9c18891101623bc5b581510e4e0964582892f0b5a318c16a82aa82a31bbc8ec803f01162dba00dc0d50ea6006c06a834715ae1d1c56c857d018e4f74567401b81aa1d4c02b857f01aa1d1c0aa872704b2054460c8b2f018e16b400d8c0282a316e40a841558ad60d648ec91750112055460584a911de2fe40e9c501010105568bb91d90afe09ac0e181551819070e4eb88cd23660ec20aac56b06b245d40449177180a18bc13888ef17f5054612c87270b5a016c7b081438c62114a06ac00301aa2b545548aff0d7e1d245798b01027721542be892481ab000c06a8b730d7e1d245c38b9510aa22248be873916ca1d8c3fd825681ab000c086805706d6035435f8c150eae08dc8ec8b2d036218c44ab87950f76163c335814281ab000c1b580570afe04341a3813b02a21d2418280d510aa22243c9917d0cd605545f788cd17d905561b887630446055206ac00301aa310a0aac00306d6043444488950f2645f43dc812b015e097c3ec81b1169a23345a7415180060d1c60a875718121c9c5968855036218c44ab8602828728145e9413b8006015c2bf834702761d248bb814b10aa22243c9866b02862fbc5f693dd17c1050e8bb81428297000c6208c4327ba30b20a1c0030ec6))) (q (q (ReplayFast.packedGroup 6 0x2f6a369c00317a51b0e0018bee8d6f000c616469b80062bca34ac00313c51a1e0018be48cd3000c604466780062e1a332c0031885193e0018c268c9b000c57c4641800629e2310c0031889184e0018ae08c0f000c503460380062baa2ffc003158d17ee0018ab88bcb000c56a45df80062bfa2edc003138d17460018c008b93000c5fb45bd800630522ddc003162d166e0018bb88b33000c4d5459580062f022c7c003175116260018bc88af7000c5e54579800627a22bbc0031371156600189f08aaf000c4f745558006258a2a5c00313a514be0018b208a57000c54a452580062cf2286c003165914160018b4c89ff000c5a044e580062872262c00314ad12460018a80891b000c5304479800629aa236c003147511ae0018a7288d3000c5c14453800628ba228c003171910ae0018b928853000c5b94413800630e21d5c00314fd0e6e0018c40872f000c5f643898006305a1bec00316010dae0018c4886c3000c61d435f80062e5219ec003169d0ca60018c2a8637000c5d9431380062df2188c003166d07560ea91868613000c3a98bc885bf000c52482df0ea6290216fc00314920b7c3a78a4a85bf000c4478a49133616e452242d5a21a062483b42c59416052456c42bd836e4e348d542b98ad6465c09d42ab80062dcc0a48a2e8507000c524814917a509fe00193c284df000c926426d80062a040a48c1684bf000c5808139150108e600193b2845b3c6c08a8f8a83771c4c80d41519112375c512413ba776049e00d8171075604ec2b5920f08fa21dc06a874f016a23bc1bb812715a22b3c5458ad7073e0d2c15c412790ee006c0b880b5027615ac907874f01aa23bc010837708fa049c5938ba3125a2ff4601855d0d9e18c43069318824f16b42b5847d021e049c5878b2f16520d1c137862f073e22442ee880b007e0cf469f852b01120542093c47d0696011c31a935d055622441cf87771816090c63183eb07de0f54042914b024e117c7f6413b800602d443b801b02e2043c5968ba9180206ec09d8c08837718d402388170376224209dc56f03aa341206ac01b02e204ec29f40b5803605c443b80d50ad6483c3a3847d0e9e0d042dc88ef0cde0eac0a0837708a202d454b8899151d02d605a8aed09ca2bd205ac0b506222acc4ed8ae681ab006c0b8866f2776000c43b814104be03520eac9110da507360018b2d180230745b9416b8956242a0a6c80d11d205344de83e9225d05361fa941a8297000c59681611751051600187c8813b000c11d8b2c812b000c5d48c01277a3052045c00319ad006e00d91d5065202543a980950b7202542b5931f013a022c14186e90506027400d91d502822aec5598a8708a202d611c814523dd022e04a856b263e027404a8ba301162c3c3748bab0486318c477860d1741022e5d1856b06b21bbc8ec9175007e2e94044826d0952158431788ef174214041cf87910115027604a8753012a15ac98f80950b72053438b80b5013a4c2c00984d2816b02540a6856b050602d429082dd02961d1c0e681d505be05aa0eac0950e8e052c141856b0a4202d40e688ef10060b520e6c25d039a2374122827e839b16b40ea416b91ba172412585d102822b120a6c09502961d1c00d84d9050608b48ea82c51006053416a833b02d6022416f85c906ee05042478a89039a0af456242df828211440fe42d58b5a09bc444917d0e720d242e488e7179a2f44317850122610b1604e816a829b006c04a822d23aa0a0c3a3856b058a148412e814102990b165fd8c0d18322cc4602848f068e0af61cf82b9808e1772141d33f012909fe0a0846c84e71b3c0f4426f876221549c18c0a845b23bc04a41d598322cc4602862f0bfd05360a68a98829702540a580991a7d052e17e80070132041a05ad1d500350256001801b012a02d43c08ba9012a006c8ea80d4816b000c04a801b1792475405a8b9b01aa2ea435f85ef0e922f0458b8bcb0aba08b439c40b58006025400d91d515722f24087837905fa075434c83530d7e17bc3a4822317822c5c5e5855d0c620d2c3978889112245f43bb87b50eb21b7c10284c3177216b402391df0912318c0c4819f034241ec6dc808510de049c7f24095812a1d4400180b5003602541a983730d7e052c9e983050e921a64111817304de15c48e39049007e022413882e115420e5c3188c4084e3000c5f285c910aa18c4381426f8006088c2d68cc502c247bc4f582e117c105ce001834716422d045a786cf0aba07a20a5c01b0bde025205ac01b012a0d4c35f86b70ec64f4c11182510e9216f405a93bb000605848f78cc50b5a2bac616800302c21b3c42a90591112224438487930f6a024c82691df10b2137c61d805f18d102d600183470ec6094411182f90d6e2d342618cc50b5a2cf463186090c1a261401c8b36812b02d404a801b02964eec43b81410e8a47540018ac7152a2bac1738b0082974eec00d91d500060d1c657814115fe2b1c575824b029502d600182fd003616f404a81d50e8a4f9405a877902822a549fc82eb0ba22bcc852814d0d5605ca05ac003003616f404a81d5016a050412fca9515d60bac11c41c1868e0e242eb8523038108e611f8635008e18849ae4095800621dc5968239012905ce026817284731934023863503771ed44b040c780062cb460a82430eae30042d6804718b6) (ReplayFast.packedGroup 6 0x81e351843f0722046c126878b05ae1e2c12f824d044611a4236878b0c0e18c40128779071e09441268373044620fc05782070a3e0a6c02a8c690f2a460490b873f0f810a6e9bf829a8a3f0dbc11181af040a255c28f429b8b020dbc5f188970c1211f44ee4207840e0a6a3c5c0bd107d1a8e21f8251049a088c3c891ef0826130c351443f828a09441c8811b049a1e2c2ab834b0f2e1da47ed83ab072a010c693843f02e20e5c3ef874906d51f7e2b2873903d2226c3648789190a0a7a3cbc251028a155c1c8811b049a009414283970e9213e41b583ab072a217469388891bae05c23c5c39102361e2c3cb47dd8bfe04e437447d788d604e434d4797832218c405187c123aa1e5a3e0c34b0e5e46842ae846a8f2f088c44887710e0a4b6c1bb478b828a09441c8811b049a043c14284f90e97487403844f99fb6465c3f3801b0ed216b429a85330e2a1c240b884f9130105168ea824d04a2046c1c8838f027a00c4067924b0bbe14ac0878631028a0a142ff82e90e9601342d680071d751d2e29585df0c62471c2d688750c050516067924b006217ec0a282ef1bbe39d2358c309100a16522a0c46d027217ea26ac52b0272139216bc145027213940b0846c853721bc060854118ce312c2d6422184424dbc16b428586e60d3c13188ad053506468ea924a82370e44128824d0236004494f801500160e3c9e98191050a14141d5830900861354048839b214a1da2142d05b0016005494f815f0c621da427285bb214a13fc14286cf279602440d48fcc89ab3c1c78181a91c710646126811b00164a7c4ff819113fe002c008820d09a91aae1a587690d6e073c2ae930e88d311a409c86310a551a8e8ea83948cbb139409c91d50a5511fe301813908f111a609c84690a55046e1a780150022046c8ea800b020e492a234c043276a217222bc78d0f161ed43e2847e88a30e4432e86fd0d46114c354845704721e7c11a84510dd635243a48e1b06bd115e11183910cba1bf412986a3055e1ac4354845304721d2c01c800d000e10ac189848f0c1a0d146318469083e1d9c31384570ada199c04886aa8ecf460c42e474b8f3e114407e80af017a1bac1708261056a1d241af46b1855e1a8c35480890142199c11c86aba1d22f6437546a988a6051c37846a381ae1bec32e86fd0ff604f4378465d837a3f3a31bc56926b10cbe3728f2c857f18c450b42998c5e18c45474281928a2bb2112ca1f0c6a29b2014c32f00520a620e5c343036208940b093570395082e11b82290a09038e7d380e31d51035e3ed820b057e1e7c261807108664de435182810c6e0e4406b865d0ed216b43b380a500b21bac44082ae8cbb094435886ab08d21bf40bc89e08c6f0d4c1408cab0a6a1d4431b40d781ae1a8c8ea86668c6f18dc15f84c306ea163409993790d460d4c3b485ad0e364f4c6478cb085030afc26186a306a6012c08d82811d6a232400a86a9094a22c41e388ea8503082c15f879f098601c406b93790d4609343758667110237c4157420b857e10cc3cf84c300e20dd42c6813301ae4de435181f30fb60a043a58017002a19741058391006239fc6cb871511fe1a1a32ec2bf009610cc3ed84c30d460d4c0f58eb50d52118c458841509490a0615f837508661f6c3eb86a309860a04007858d01ae13fc9bc852f03e61e7c03881330f2e082c2dd803102de023c72942818d460afc2c680d709fe4de42978375026602bc3cf84c300e20d4c08d8933011216ec1718261068e1b3c14087c10f9619723edc009000e51623ebc22903e61f5c3a882bf0f3e130c03883750b1a04cc21986a306a61da42d68ea901de082c9e98eb88faf0afc1a9843306ea07cc2c681330722082c12b93d30d6239fa3cbc933000e1e5c18086368f2f0afc052879f098601c41c88ac8857f0afc0b8801b06ea0d4c064887102650afe1ba92d302e2006c44181710036130c03886a3057e5164025800705f61d443b485ad0ecf267c07680e51cc10afe17d875106a6003c3eb89330d46130c02a810f024214e415f874902e2006c004876700e238fc17787970b360abc408857a8faf1d9c00781710036130c03887d7005e03b471f47d78d46130c00787670b5a1da43eb80790012391a3ebc3531bbe3b823b3c3530ece1d4402c825728791d9e00787670d6a1aa4464476782e2006c004810f06a6003c0908539057e130c03886a3094a118c00a82fb0ece47dc387878f0fae03bc07884db1d651f5e07880ef1d811f568bb92028bdf17bc3e4d17724951ef687493b88f731da42d690d28f6f10a40b786d28c77181c2ef84c70c050bb69cb82ed0c751e9e280848d06521b5c1a681e8874f0d04999426584ca0c0c1d347a590aa11aa075c0eb0e6116261f591c325510c262c48309147a1a8c5d587a5029e26b23d2c5890f4a28f4184c30902922eaa3d2c6a30571000e00189ec8f33000c4aa46cd80061b32038c00300e10576001815c8f2f000c9ef479180064caa3c0c00326f51de600193c08ed3000c66242f180060bc23b2c0031c611d8e0018ffa8ebf000c8d3475b800632ba398c00311c51c2e001897a8e07000c4c446fd80062c2a37dc00315511bc6001899c8a27000c28945158006145228cc0030a311bbe001893a8a37000c28d46eb80062d92374c00314911b6e0018b9a8db3000c5f046d78006)) (q (ReplayFast.packedGroup 6 0x3cd47b183e507e63ac21c6c58d08c646221c3c4290cd2174406c850c866b4de40a9c21f029e163c33485d10da609841718152843f053c2e440a7814e059e9bc838d08660c0419a8387071a11ac255821f08f2059c05f858d03e630740a28d7704a6244c4ea848c866b087c1c68479066a0c0422787490921113e1d5938311221dc41db8433a3aa114a1dbc4890caa22f21c6c0bf043e0cc20b3c0bf02cd0e1e05f8335043e01c44408166843f0cd405f8111070e215444781670f8a0984440821f0aa90e1e1868695028e11aa19ac135017e16640a3846c860302fc90142ed808a011c0a24135826a1d2409a80bf012a053c3a59202826b02941ba834f23aa04d41808751239d04d605f80a501ae47543549379026a059e37481470aed04d6052937923aa05e42198165017e035c09a8055045e05bc180875102ce155c03885550caa08043dd91810ce22174364862711ed059e363816f02ca01540a3803105d20eac74488110caa00ec0038009001a11e483e849302ce0cd462741358922051c2ac403d8c6200f439740a5817e480c05280bf240626d43ab857100e2053c09a42c1876e2382151c4b70b11072e0a486e8817f072c05f883e83971e7c69382dd05fa0c0c05f858d0e224a0c3228c070cde233c29f83250cc213ec983846324ea12bc390876505820524214858f0da619a40008261012216f4151850d0086072a160c2fd08a61ba4235848d02de00d416090931d2201e40038f1e85830b04747908501f612dc7c942c1891e120c1f883e5075611e4844838d20c50a8e2c680bf0bee0bb446f8d6308524de429f89190da60c64192816f054602846bb8669260e163c05f85c9001200d43a186cf1d321c3438c801709f6118c0a642a381fe002c26b81ee82a70d1c367808f058104d66bb85c9240647546f88357026a10a428680d90fc2174206cc0470c6a34444074095812a1d142de4095a6f2036436940018da6036404a8153054605e42e48429046e1644063850d0cea044412d816f20d6419c83187150002122483685d1096a113c33442a38da610a411b867502f20e1a0a9c5c90da610a411b8591018e143433a81110c12104420c83c923a6054c24485d1089e0a8c1c3c42904b6141a151c03910ad054e2e486090822474c369842904b605bc83340958c1a123c06c8171085208dc33a82a307120e1c28485010bb619a40a9860f01290e1e12d90ce85471ce432a91b481b3036433a87570bc6480a06cc0c70a1a37c443b858f0bb623d44408668818f19d43ab80d90bb6164c44280c7048606f433a81b50696051c32884c5262217442338571009a1bdc8dc82a2818f03642ed81bd0cea1b4c1a58147098a0e1c33488810b1e487406381cc870f164c1c1871f02220e1c0e6841f19b6333a1c3c387009a031a06cc51f09f2178c0b8801b098a010c67086d3110a015412181b101b22ac43dd451fa3aa10a227cc6750ead0a861aa81eb0542079a272d26309ca445c341911489cb498c272867d2225139633c926289c311a41ed8ee4890f0384a1093a91d1d11a6228846507e20f64769446587ea0fcc4a4445192ea50141fb83e12285113629a92d888932c1ca014443a11a42742708fdc887f3e5c08a8f20887b0c646a0442fa1e6441c2178f38883705bc2bb44138e1e49ea0aacbf117fa2ffc0aa8ba2878314dc81043a98c8a483a14dc13d00e20bfc138829b26d2006c85a809b02e233b4025850509f208ec0af91ee853704e43a983aa84e30a6c5768271027a01c214dc29b1806035c53682710663051c038429b84e20a160a7807084e3104c138838505720524536427188261d4c60142518ea62722126c34f16210906120944b1d4909061e083ed07c242da10fc2e115c5084e0a48144840f04e40a2c213142613941a0874f143e081c510814513ea13948ea8a0d048219542dc9311142d084e3a984e4840f1d1c272414589ca1d4c0a08a12823711441268391028a0214381811b040e1afc2dd84ff0d9e157400d8171041214bc170932101121f6c08342098fb625c2103c145049a0214381838f07220dcc103878b09a9081e27285650b7614bc170826126a213fc26a85bb0a5e09841a381111a4e05c40e7833d0e3e084c44241cf83d20ad436480af0a79046e228824d010a051438182510722046c0e78fdb0cb9073e3b48025050a13e432e4085828a09441c8811b049a10fc3518207010a073c236813923aa17ea0e7c631004a0e3c1b9822302c247bc0e7805f00f2010c07086e908f20b8463289eb1eb2110c2248209066e1b1423241cf8c620d2c4b588230f6a219c44892db242e1cbc8d087c1091a1b2419886e90752134c0448aa0810b021403885990aee18c48e3803f039d02161118084839f0b840b08223154227ac04485ad089a4122042c6bf043e006c0b8834b0c6209c42ca86b10aba22443bb87b51016073c9dd859b09124c44631843d0ca2068420d934d00aa0212138c16104e22a84243829a843f00fc02391c728b2166c35b86d901122f62103c6a3087e0514128824d0446081c06b821f0d7e006c261817108d200fc04c945888d30d2c14d81610b36165424485dd073e22e41bb429ba3de1aaa10fc38f0fc201c2103c6a3087e051410385550bd21662103c43f04a20e4408d824d0e92081c3c587690b5a014c23f82d7043d) (q (ReplayFast.packedGroup 6 0x5bc24b809f05a23e4a07ec735095214cc42386d3069a15443a283890afa1ce437281e91136227436787890ede163c08b8303011212e43ef84e7015e002c07e4167812a4ee42999203108e1b4c10f8735098a00042a8856d02ce0a243a2838885130d3439c86e503d2227436487cf23aa10a4159858f050f0c0c67d421f812a0c049dc4095812a073609d884d01c5070e04d80c10c9102562ed8095014e490a04ac5db0ade19a42b887350a06163c9228df102cd000600081c3012a49120e1c757000202ac2b8813b01c6026c0258381039902ae90185e3277100063ab85bd0e6a00042c780ab0ae2480c9dc81b9818e16bc28640ab8e6a00042c787570156006c922928b02ce06e406440aba4064ee42b983030156059a000c7570b7a09ac1a381c3027613149dc888519c21b4c0e585d10ae6122402285dd23aa0e74050800109a6119c3a641cb84c215b433482e126a1070e2ed85030cd215bc901418f88a211a423284e11da106062dd86310611059e8ea81cc825b04ec13f81c302ce058411f91df027604b40b3814902c20d0c3d9818f0f8a11ac0c0827d04c21ef4374418182c210940de8053008e06020e1c12d02ce058411f81c2831f04b40b38161047e070c3d787cb027604b40b38161047e10940de8053008e1b242758f0b1e1a097412a82fd03964ee4693853d0e8a05c4057923104d9060625d84b91e2a00647a14167837a04ec096804702960274262856302a6024433484eb0276131402381bd0296027421280531e16095409c91d50bc9054e1a18457022d04b602381bd025a04ec0b3834302a6052c04e84c50ac6060408b878d0f6a477a0c0c279139e477a0a9c12d0276054a0b3c12d027609fa0a9c2eb04fd04b609685a702a60b940c0828282a704b42d38167025a054c0c0c0bd026e08d20a9c1bd025a169c06385bd084a014c0238153257a169c141809d00a62ccc67487450e6a0e24383832e82a706f404e804723aa095431a8f28825b109416e81bd2772038c029809b26cd038e85a813a815b011c02184788103029c07184750932370c2c6847b01020c6419180bf19be01c4655891f25821c240618cc7015a087a071c0e3014e0204460812d017e337c038803b1375038e0538081118204b41ba83190012005c007916f09f60874387829281730bb42a9804314a10206053876b26f2475407181810222029c05c83210b1a39ec22e849d1182054c05f8cdf031e1d4c143856b267e153c12c85ad094e020438a87170c790a1e05388c1043b02fc0fa418f814e1d4c0c780bf014e230401d418f814e02fc66f8071031e1c5c38a8ac9002e0a4a0c7d37923aa038c0c08111014e02e4190858d026639ec22e849d1182054c66f80bf0b3e153c277818f0772186c149418f80e2063c38d82930032005c224418f95921c7400b800f04b6243c393824081c7044405380b90642163473d845d093a23048ea8153017e337c03885ab07720874481854f094e1d4c2a480810076096c14982410e361c9c564835506b202b2040c07103ea0d5c99f872704b2038c044800901023aa407790d88103063c0fc86cf010203bc75640e39a7e001c071818f050e023c0fc42879caa03bc7d2421d9206054c05388c119be16ac08880b90642163473d845d063a02fc03886bd052e0a4410f415381720c840538111050a39ec22e9278818731c400b943a8173029c73d821d0172054c08880a7066611741428cdf0cda016424c80c3017e1d4c143818123b616ac1dc81f500760a4a143c7530932337c143849900750a1e19581f500e20a1c564871b052600642244287802e02b414987150e36331a142c56724b908763b580a683bf08dc1258b6e82a7054ca0e80a7093200820a9c0a70cda1d4c053876b014e16340a988c126f247540888337017e337c03881df043a13d42a3932f03ea087c145828d00121c748ed89290f1d087e01d8ac883bf0444053858d026639ec22e84ef051d054e05388c126f24754088833719be02fc0fa803b060e0a1c144943b24a6127412d871b05264e642ec8726823b120c2478270814f475405380bf03be01c404a8d7702ce035c09a856f0669029e0538167043e04740ef8013017e02546bb8167014e0a14061807101ae04d42678152850b16340b380a710e5087e0538167118e02fc0ef807102ce035c04a8d770956087c0a7838683bf025424b81670ae2107c6bb858d022200842a1854f0cb6197c2578639058216da04ac1df02ce035c3ab886302ce035c3ab86f9014e163427a85352742059c06b8757012a02fc14241df82ce035c3ab8095017e077c14240a7817e04d405382f1055a0dec18c816701ae1f840a9807085e30ab41c1816701ae35dc3ab42ad82ce035c2c68009002e0ab41e38d77116e1bcc30b875709e2265a156c2ad017e059c06b821f0a950ab600b8009055a05341c68292855b002400b82ad05e2059c06b89231ee50bc6387871b02ce035c05f84fb018600d41788eb31d6e0f4c75842ad802e00240b380d70b1a0ab437982930c2218542db89b7084611ec8b880590d661d9412042ad8012003c1c68035055a391403c8edc855b059c06b8009002e02fc1c6814d026a003c15680590eca029c21983e5120e390c35382551af63b8403884350a1e1ada219c00f002e002476280791c810ab6156830705e2) (ReplayFast.packedGroup 6 0xbe410181630c9e1d443a4810d065246843188889112245f43da8d7f0626046c91c831b00862582101c203014a172411382d306ed089e052822704061722113c753014a2fc40528227014a307499f8b2484a702949814231903a089e58e8b6a8407035c1bb40a586ee080c05f838503ea053c052822706ed080e1bb80a5070a080c0fa814f044f0b4c038420382e2006c0a48162814b0e141bb81490406058c00d813b0c9e178c0524203829e152a0ffc2ed146d06b64dd807082c7058c52787530919058e1c28163043a0dda0b1ca5f02c629943a3848c82c70e140fa848d06ee161c42380a306820b941c281f5091a0ddc2c38847014609143f140a381462f343a986d681470e140a781491366290c15c86d6810704941bb406d89aa492c024c06d21d2020c01c806d23aa1d24051808300da1e7c0b8837502221fec02483510b2204cc8c480af00aa07fc13082e1035a0ad41b0835f09221e64022856306ca0d1415887cd0fa21e243df811725e2058c0448665035e0ebc2698f811ea507fe37582630f3e05c4361857d119a226c8c0830527c2215434341ad8926013c0afceb5072238fa051c74900921b6c036879f02e20dd42bd87390dca227444f87cf0f7e028c068d1d5055d028e117816f0b2204cc8c480af00aa3172041c06d0f3e05c41ba8049010643a436d91d50b220abc099918902de02bc02a87490af615f439c86e50576227c18a86628107028c036407d810601f403f90d481073abc0418ee281470dd42c88133015e4754874879f02e20d443a88749262e0434111811b01a20b8436b86c30c1a028a068c0d10c1a1b5c25e832881a31d7c05186c30f320ca413082b1006a030637387d0814719541138d7f1b261b5a036c7fb0092033c2a083050ea21d243c2810d04be08e432a806d0fba0b84113816f02e2246483e907701460ddc34b860d20f1028e1e783c70a3241cc412921f077a179c37190790e1e4202036c751021a1fec182878504720d443a4825f0caa0924024854117d605c42be8d7f1136227444f87890f8646043d487bf0ee2028c036868f0d16123c24480790c4e0ddc23f80d1018204e43d240c18c0e4bc434d406d821a08e432a836d049218340c98377040207fc036805f00ae0c2c3fc86070c76124c0af40a3821a092411c8541014618341bb80c100da017c02b87f90c0e18ec249834502bf4bc433887250dea1a6a060c65510a608041858315031209f404483f881471954124868f0d1601b4244807f0c4e214c23f81ad035e057c02781ee80931fec21382ff06a2080c05192b9046a012408d8253018204340b88d7f04ed028e3a482310f3e05c43fd903f0236080c129810d1afe124421381790aca1e6417f816519f6028c36487150cca1c143d383290c1a4262118c7fb046209de3a4825e846308c43fd87dd0406109c3fd823902de08bc17f8751021a19549b282010c0e1eec8c082768463109c3fd82390fba05e4118874904be1954131c751021908c63fd8427047208c48d78253021a1d243fd84270472015c303806d06ca08bc10182ff04be1cf428e89d7069a11fc8c28627013e059442f88e48463017c032816f045e0e2c7438215800e3c6a101c7fb084e0bfc1a8889b113e46043df87710ea21d24086821502f2080c1918375071608e43ee825f045e05bc32a823104021c2414e806d00ae41b4044868d0c0e1c9425f4203842a227c3b887bf1136460417f91af04c6046c1118751021a1fec3a482ff0462436c101865504ee1242101c7fb0e92046c3af82230ea20434213820104061e640d7881102de1ba436c812f10b908c63ee825f02de1954100806d00ae1a3c30386090a2e19c210ac751021a1fec3a4889f0ee21efc44d9181084e0bfc1a88371257208d4111811b04be1954131821502da47ec443820100aa01b402b8475046218ec249861284c71c2467d404984c60dc4024429b869e0bca14bd27d02350a460038d3e851f1ba40b78452851b480c1468071029e0004628428da43a480a145c22f08a50a26144858f067e11b2144c33b068a1312137c0bf02e1084e109850c823f047c36d421f88d6052433442098ba2052423c41f1814e05c20e7c245013902b617680ad0a49072e29580d70289059e2fd80d708d9011e056804701ae180a086c1f1021a0c140b3410d821a1d240b3c20902cd043608686210036087c137811b06d60434310801b072a087c215837f03960e5c39c889b23021e241d592390f0a0e4c18485050672098402192f10aca1cb41cd811704f2073a10fc36b021a188400d839503960e5c39c889b0756042c3ab828903960e5c98b903f06a2087a144c10d0c42006c1d58565069a072c1cb836b0e72226c8c0872d0d921d5c44e87cf0dca0e3c1448505056633ec18442898f12042c1b481b100861d0418b8117142a0c22086c10d014e177c21581410b7a046c1b98699072904363ab80a70bbe04341ca8fdb0535043605385df021a0e54184834703960e5c35f8877073625bc282421f86121d0428241cb839607c62ab8147029e495c1d580d70b79072e0f881cb0413169c13741f182ce072e8748395003608240b84167827609ba07ec37f0981025690188472771000604a93b90a66480c42386d3043e131400081670ae619a407e803f022a01e4021850d0396190c2c781f10852))))) (q (q (q (ReplayFast.packedGroup 6 0x75c7b38a09049e016a1d5c00d07560eb41b5874f14110eb6285830125ce3d0a1d5c13907470dac0a0874f14b10e7e07d800d03b50d6e00680fd089a03ec8d180f901fa113422c812d02a60d6c38b832486b70c0c0b882dd0e8e0bf41ad818d06ff05244fc86cf14050d6e0c681bd13f90c96192835b225a0bcc8ac435b86220bc48994325a29a4494055914684db412c81c82f3206508b62dc80fc842b05040ffc249046107f60a48ad083cf42f486382f321ad075e85d8317216d070634e911e831b050409c8a351482063452d41bd82922b4455f83ad155d054e15c80fc825b03f407c858702660c64336812d01f203f42c3813306fe0c9418c800b000e06f40f393fd02a506f612d8ce504a9054e181800b01f203f42c381330632001c19281e706fe02fc0b885b9260a05e40ff8152825b03ec07c80fd260a161c099837f02f20d6c192831905ba1d3c12d812d0016001c0f385b9017e09142d6817102a606f47d39015022a09ec0a281c10959054e7928f0902a6137426f871322ba43320dec14905da26420a9cf1b162a3c2a096c0fd260a03e42c3813306fe05e494580fb025a2f5c52d8b770fe205bc3a7825b000e08b2096c0fd01f2161c099837f064a0c6401c800b000e16e43a7825b03ce4ff41a3825b03ce04b40a985451609054e2a28b27165e0d0c9a1412d94a2289c52c89c5028903f617e80b481c741a483282f320c502d605a80e3060a06f428680fd02f210a412a83030296002c27b40fd837a0c1407e80d91fb611ca07ec305016a06f4286839f01f20b7409d858f029604b42e884c5008615940a980910cd203f49dc41bd860a07f40de824f0e2218ac3ab41bd8606038c05a83050b1e10a407c8877037a01b49458389014e075c0b841fd873e0c1405a80fb03fa05e43db8f8b060604ec2628115042907f618281fd037a04ec136439f860a02d43b2809d047621dc136d1d500d907f60db867281c702d418286d2816b0e1405a81fd050502d61c280e3016a3f6c02580d883fb0e149dc8245070a03e4945826d073e07c60fe81f0873f0524181846c87370f3c2894397879e14621cac3cf07450e361e7851a870f0f3c1e14381879e0ef21bdc3cf077d020e1fe808286ef0fec041436d87da020a1b5c60d01050d861f78082869f0fac0414035806a020a1a1c48301050cfe247808286770fa4041433587ce020a199c3f301050cbe284808286571404041432987c6020a18dc3e101050c5e1ef8082862b0f74041431387b6020a188c3d901050c2e1eb808286030f5404142f387a6020a178c3d101050bae1fb808285cf0fd404142e187e2020a155c60b010509f613e82aa8407035c101425184a20432036c06d27710ad606782b485831a4c951429996d2122a014c321005106fe1a581be8483020c1209201273102ae1f2808281371d1c05387490156026c3a482978276491209ac55d0aca11aa04dc7470e92026c05589b50ae200040a785a700e1026e3a48747013604d4922409b8e8e1d2404d80aa8503143c041423194b204e456b4213959e04e452841c38292050439b8a0082c746bc925411d85320a0206cc0d9013626d408e816305fe070c34c811b03e6016c109869f0d6a3f52109c0d902c60bfc0e182970d31070e06c859702c7036408e809b136a00040a0852b047e070a08ec01b026a05c206cc0d9042603649dc823101b2307410440d985fe1c143bd83030582020c08e81632772082410f80d90461058e81f847f05c2058a08ed32f058202b4029811d0106082410f8483073e18d47a086ad1e8d04763a8811c85c303643eb411d810602b402985ad0ed2129408e8f4c8583020c0568053028a135429282c10292120c28682ff207e4cbc7a086b509490b06292839f09fd0aee082807083ff1b540ff42b1848a0ac215ac10f022248f2158c249045e2dd2156c107159201c20d6c0ff03590aae88a91050d0242c20a6c14d0832020a14ec481010509f614e827d21590a76344867f22110a4e2188d2484fb19f485942778ea6050a131c01903d500de01b8082831f105c0c780828207124437481030c81097e2178f2f085a3cca129c293010508c68ea82aa844f0e7c04141c3844e3f6c00d864d03860d2c3018635232e15442f2875b0d9a4cca113c52b0092089c02580e2844f14ac02485e5070a4ee20f4c52b069606c4115804703d221143a485ff0f5e2e641be420384061bec08d83730b15080e29582030bfe08ac054869b0696157401e821d8e920df2101d24922f507a61a981e9036207d608d943c83d318c4121834b008e0d4c42287b511221cbc28e943d0e92046c3d8837c808f00fc8e3804682c7046c91c8238814b0124051c11b03e63f3a041c227014a1724041874717f5020e05282270b92020c2b38377247e1d3c5fc8495014a080c11385f117e2094c1184083844e02942e4820302c62fcc2af8083159a08745fa834d03ea4c1405181e9014a089c0fa8bf30d921b3c5d0830304be33ec592425f814a089c2e4825f014a089c2e48083159a07d498280a3043a0b9c5fa41f5844e080c0fa421d844e02940418acd0406087212fc5b917e1089e3a9820302c6089c0a3854a844f1d441bb87530406058c3cf82270146043412f864f234222248be87390e920ca212fc0490621089e113937906ed089e3a980490622) (ReplayFast.packedGroup 6 0x156217acea5061642ea163c31b05e63a7a0f3c1e703af075c180834f21890a7618c92be852b166403887030bfa093e11e8161003d02360d580311c7a00240058f010d5e0232122c283068228b2118c0d9240508be0a79203000233aa103c14f240600044da41cf83764fe411d81cf046208bc4c182b9040d08c60dd813d27f108be0dd814127f106ee04591d50eca4ff499f89150376051c117407b80f607e2117c22f132508b61ab866c8437294c1138a5083ff07fc91e4215850208520ffc1f903fe01ee15c808b0e9e01ea10ac2271d8d084e23191cb08c2086a0ffc75303f307fc0fc420b847605120ffc751017507f604d875683f3092408641eb803605c203ac231028201d20e1c13b03833f6c06c41bb845e289a05dc08b2772091405d813a82bb07f41d5408b82ba1d3c045415d82ba4754158419594b208dc513415d8ea6022e8ea819502ba012404541958ea247543b2408b8116043411b842882bb043410582430df9034e1c486e50da502d604f810101fe0bd405a40bb8002465a03fd2f1237a2b8a03dc21503fe092c03ac1491411007e03d8e7300fe402400f81a92025007e03f900900f639cc0dd8fd1003e404406f870f203645cc0ae900d01a60e5c202882501c21e0c05d8f7900ea003c78540d3a02201ec739833306360db4070900d058e402a03fc07b1ce6404403f82eb0e36404a03fc1bb1fa201ec73981c3201a404406f81eb00f6070c80681bb1fa201fc14e917280ff01ec739807f1ef2070c80681bb1fa2404406f8397104a1e0c0fc80d280ff070c806807b1ce606ec7e8901101be070480982eb00fe0ffc80585bf032a3fcc302821322e60e5c41391cd072a1094416807084270704809901100f639cc0dd8fd101be070c80682eb00fe0ffc80581cb0e1a40620fcc2a50a4d0706808807b1ce607040e1900d00f639cc0dd8fd12022037c0f5c4012016072c66141c380f639cc0dd8fd1003e404406f831b09ba05741cb901b104a487c1c385e7045906ee03d8e732022070c07981bb2011070e03d8e7304264034808824f202605740fc41bb80f639cc109900d0046404414a900b06da093c80992931fe617cc0dd83870fee070c0f541bb8426403412790132022136c0dd4213a02201ec739829520160db41279013080a084a14ac07b1ce6404414a83330636038480682c78026118c785805d1ead0a5603d8e73049e404c2058212849f01ec73990110c1238b40d489a90386402480d887902ba40320e1c07b049e39ca03fc0e100f601fc739407b80f6001c785407b838601ea0f5d1e7072d070e80881eb081e404c0e19009081a402c0758294838707ac203900d0386103c80985e7081a402c80883810fea4734954829580123de20e1c0412022136426e82952022136c26e81c320350a560648fd083d740440f5900d05e60b1a0fcc70f203507ae808835b01c20a5424e800d20160d3c80985f90c360d6c070845b1a5a0a541879011092a0034805834f20264574142849d0b96173480a9019096a001c0f581f8852b0d6c0708461202e40441878d2d06fe0f3423184d9014e3d5c1ae9013001a402c14a8d0f064e043438a9019096a171437780fb0e1e026c02b901b0cca199c2f586b90ca6086c3ff91f910664ad214ac30f06ba404c006900b06b603841bf845b079a404425286a5000e002480a81eb1e163de421a80ad096e0a5435b435d86ba40421bfd0110bf2404c1aec34f058d0d6e80880ab058f0034805429d90fe38b2127c0ef202108b63899012842701fc07041db8e1e063a0e5c4b509fa47041c641c3858e3f420e0c36d002e402a0c6c567095650ec2678717031906f62ac813d06f9023604681ca8357051c0b3418d802e242c1564153827a180a096c499078e104207dc0fb0d3604b44bb82b903fa280a096c0fb029e2b4207dc7530d35024614e836b0d21020e1a6834b028901de21f81851e6d0106182802b81fa03e401580410cae50da020c153025a010411680fd00ee27f41228a0105ba158417e874f13f6070c1ae83a680ef05c416e82fd06061d1c0c64041805604b407e83a102720b7417e8303037900ae116812d02a603ec006800700560efc1cf81fd0272089c1818041008a3c12020c09102922aba015c00d01f6076c07e8153025a03e4116802b00820eac195817101360c0c17e83bb05ba00bc03b81410426290451a8a5b06860d9c2c086cf044e0d1c2b0872d1112223c8be87fd0e760ddc36f836b0752127452c4077875627f4500837f048a23742ad85d680830eac003800d008228041a18227224e3d0c02f84631ed101061d5800d0282084c1a18227224e3f9c23186dc805708b4096815301f203ec1ad8007073e003412783a3079e0eac1e1800708fa0b7401783d10282084c46182271f823f9c88f80831e8600ac043880100ee01043d6875d03561c3c3fa85f303820f121e8ca01044e1c3c49081c102e10f0e1e183aa879f0efc0fe8227008a3d0c1e1c32b124205c21d1c3a3077a0efc11381fd827207f21dfc14904250ef67e181151e890e8e1d1912f0756089c1d6c213028228021d5ca530282280a1d1c3ab124205c419583a287572804501822706563f0c0b884b909f61c3489c43a38282294a127c22d001a054c003812d01fa03ec1d5834f062e3ef479f81150746144403b805f06d6)) (q (ReplayFast.packedGroup 6 0x3e06b80cf0022003c103401181ae083c04e814b0022086695e801e842f035c0009324841f4cfc8bb80d710ee01c4025822e84173a7407790ae82f7051c0a78a50812b082c0bd8095062e448a105d13122be0c048a54201867e0d0c1384085810a04e408e40dd81ba01c20fad10f21e60db475d41ef88be0f320f4c31d06320864233829c83c30c6497d41dba1ba432c17990c0839342a485582f3215d06fe54f8139144d06d60e48e3c83630bd486241a98b3e20ba0cdc2e7016248048af419183b613d20b6cdf905ce382a0afcee7062a452a0a2cfd91cda061c7ef41358b06063425580f7123504be0978135062e0ca477341359daa0bac8a541338b06472c6478458825f3bbc8af831b229d040e38d814c81cf02dc7738ecb069e3bba05bc0b722620bac89b40b786c20db48af40b381663b5477382f31d9502ce05991310636448a059c36d0616452a058c33b066644c204ac17b226d0236217829304bd021611281450c660afa03cc143165e18c431a827080db19a411385d0807b0524019c033098a480c9dc91d508a600f4144806d19c24a2c44280790dd101b6019806d006602ec15284910066131405382450c8100f601984c524064ee48ea80bb046a0d0437482e5010a00f424840858066480c9dc91d5046a1ba4262834108a64a2c4428079815e0154058406d8dd201862c88094807b1f8c04240338e9200f43a8810d04460234229849100c200cc0a281b1014e164432091bb0afa0154429403389220184046806d00661ba40248555051e0ba4053810280db00f43a8838b021a088c046845300661ba40578749092219540309045026601542ba858d048e19040a280b300921552030c03d0ea20434111808d08a6181c036858100c100f63a480b705ba1244046845300661ba43a8810d007a181c9b2889b22fa039c236824d00f20124174855481cf00cc374808d08a60d941718c610aaa01240a2403d816e0b743a8810d092200cc374808d08a60d941ba8393049a0ce41a8846d046e05140df8523007902de046845300661ba40bc828b051e41841828555006238040048f8b01ce41a203cc319064605140418078811b1d2424880b700661ba4097846d04c247543bc808d112a181c1b387d9035e22248be879303e6046c1b985810e721cf432086510432066c0bf412f83e6046c27140b7868e020c274846c811b02340a28049032102363a8810d0c62316c395872f08f21b2428e813503e6046c27180330dd24754303836708da09840f9811b021a18c401283732496090c18287490726083c248831d064e190405b87390fa622840b6879b26da085a042c0a70c8100ce019804f107100ce019855480f318c43d78889185e353439540338ea201240a28033010a095a019c04f0ea204340248145047a0be41b8816308da058412780330032005482d86cf09a611aa027c04f22f60494874855500f204bc21c80ad00a60232097c2490516082c6b1810c80f301e4124828b1a52043203cc04f22f611b4874855505de00c4053864105f63a74281803b08d6001c24f404f8e921d4408d81f304ae01242aa93790c8204341118371092219546bf857d1136227c8c087bf0ee20edc23c8591231201542968201035e013c177819308da04bc345404f8ea2046c0f98257009e01242aa8031072201e4233815f0ea2046c0f98257009e0124004803b001623b424f829b0c4e11ac40b846c80f33cec75e80790076124c884417b869e0bcc8a740cb8ea214ac08d810d03d21d4408d810d06ba181a023c52b0486032c6598043008e181a09bc11b019714ac008824e809b0d1c1be80490e1601342f786fb046e1d8c32a88a5067e127c0bd80fb10f605c2026c3510cea180c62d88910ee20edc08d86fb057a110201ec22b007900ce00f929f0016416c6148ead03524392001c0030ea601c43e483750b221d440198132800701c4001856d0ea61c0c2bc841f009a15f41a58751036a00cc31893ab249602a40268703238a00fc3d8811b0529000e3a9870300e21a54065857101ae1c2c3a88753009a1ccc3818071083e06d4019834b0aba18c439786a111121bc408d917d0eb21b7c00181e10529032e3a98555070a1d44128803306ba1bc409b924a80671d4c2bc81b500e200cc065870b0afe045c2aa857122ee0d4c8e28703007e0d2c31880c90f6207d208bc1390e1500ce3a9857906ea47542c886f12312015401980c9036a035c2aa835d0e0608dc6bf86551136227c8c087bf0ce20804364830e8067035c2aa86f100aa1664019803f019216640da835d0e060d4411b80710afa35fc429889b035e460442e88550c4e1a540f7856d0032128a019c1b501ae1554378835d0e06015411b8565069a042c0578071019215f46bf865510a6226c44e81b30f1246043e792f1022e217433886950066189c13c8577090a0bec233804f1e750d76021835a861f261c20d41b5821a1d4c086807124ce486c169896482b71ccc064c30f0e8e0136026830f0e1605043a485da809b0c3c038804d0e8e1d243ea404d8e8e0d743a288850192119c02640c98706164c099809b036a0322026c0710ae22214026853126b2004c9c7404d80e215c4442846f009a056a1aec74924050c3e0388559061e272c1ae897f02920b4c4b3435d861e05044e5435b836208ac457430f8ea6) (ReplayFast.packedGroup 6 0x5c40268345007a1d2409c804300524754375835f056e15942504043807a046c02481f9009a043437d852b008e0dcc02188af0c6204dc79181af0ece127c22291e303ad0146026803d098600cc3a48051071e016c0368139007a01240fc804d04d60434295804701f6010c9b881370d9e3caa036c3450e9204943cf91d5022205c41af86670aca09ca02dc033007a0124086806d00fa1e7c02d817080fb012403e4051807a130c019830500920434028931707260dcc11c806d00fb14ac021835a80db04e4019405b809a0434014835d02e50146052803c809f013c387803d060a012405189a90c79013e01e84c3007a01341358749009e043419f847d060a01240fc84370146007c08f809d00a21e7c0b880390dca01f2028c03d0092013413582d6809f00f402480a3007a02640148305009207e4026826b086e0b5c00f403d807a013c0368428809f036402783830ead013e3ab81f3005235142c9803d0da600442ed80bb009a09ac3c093ad02de41849e487170e3638048368e2d20d200d400c81cb20c5013601e8011021a013402785db01b206e43ab404f809a0044027800300a21bc408d837301aa029c0b14051809e00440288703009a04341ae80d500650146008804f00e2000c05387c8809f013402481c1006604e4027810d06ba14ac051903e809f0bfc08d903f24721bea026c03d002204342c78599009216ec02680330a820d74068404d807a163c0088599009206042dd80310d7e1ac444887b5009a0abc1b983050d31013602485bb069630740e880430b3500f600883850eae07f439980c903d600f2008c1470066004404c813d028e00cc00880d7009a05c42ff821d01ae47fc63a80fb015217ea008c1470066053c08680d9009e0d64008404d814e033c925810f0226026c09e810d0eae00c4011804d0a56080c12181ab019616b402885ff0e0203ec9b8808f0d9e3ea40048eac80a304f4440830d01f5013604d8757006204f4067810d016a06ac062812300a217bc02d804d0c4e2322062c0cf027a026c3ab8031016a06ac1be810d0c064e0c4488771076e1bec0db809b0eae0dcc01880b506a6043c04c87c70f0902d60e187c90c050266018897280c3018473540318ea61d4408d810d01ae028c024917700e21d240a989d70379008e01181eb0062000a011c031013201540118753005e035c0b380710e1602d48bb8751018a046a04cc0230ea600bc06b809902ce01c43859177016a1d4408d8207018b04343a48208816b01c48bb87030ae2048429080b48133008c4b9839101dd008e261802300e200dc1e3809901ae031204cc0711242082a011c09909b21d4c1a980cf03f201243a884a50ed216b41e380a3005e436486485a500460dec3fb8cab0026479c08c90bf073612dc7d340998ea600bc1a98751041e07e402480990402028c3dc40999aa6026490c420f805e035c03880371aa603144e640ef81de01940768f64841703bc49b416783d60be495340cb82ce032c0234209846e06f409e85810caa091c38142078236015c06541d3817e05c40e98c0d0afa19a48ea8b6f0572294c1038c0b181a19a41a693dd0b722ff2103c74f0cd100fe01f8207181500fe4e18669007e0b4c104403f93862ff48ea8b6f0cd218bc0a38a530ad61d1c6758c0d007e2072103c9c3040e08260a38a52840f4d6c33441d38e8e19a20e3c2eb05c23a8a0d3c22702db0efc1d6416592e201040d3416182c205946fe82eb18e5059619982e118f905860b68c78824300a48bd80d88103119c2318080808700fc02191c70065044637d80290dd5036e0e38e3a818f3e841798f9e817b02f4055834f21a102f685c82e1217902d60b0823b003d027e053800280ff125c242406181b63ada014c00f0051013e063850c805343a490180d7009e051c9bc90e90005000600080d9001e480a000c0290276036410f800102760182000c13b0066052413f82830f020984000807f007e011402185d10a9a1432014c1210066052401482310002480c0fc874501b2044404f80a702e2034c03687b704aa1644168841f20de3564360854e813f02f405a40298242480c06c802900da08d2014c02900db475406c40298242480c01980d90292029c1818355000204442c8809f0052099429d81790c4a12c4308854f083e08240b2804510be39fc01c8007001a01b41a18bc51e81048600780d981b20a5c9dc40d9a772035606a812110ee0362090c0d5001e4914038813d0c0604843a881c3a48a04343a4824d037a0dcc4eb9260824304f49228751023604344eb821c81ab003c7ed9177248a028c1ab8571024200fc0078fdb248a45dc05480d5021a080c09e87030d2a18c41a5855d0e5e22443da81d109c6498206ac7512489003e06a800e82c316640b0870281ab0b4c0e1800f0ad603520e1c00f045a083c06b81c323aa4ff20e1c20f001e074c0a5856b0a4201c406b820703860c1c161874f0415081e007814b0e36070a0e9c56b0b0e074a0e1c00f041e081c0e1420b84ba38b2103c0d7193e09720e1c20b01da03c4752414b80120a4204ec33d02c215ea007c00f041e035c0dd81c3029e0a3406b81c300e215c438185210b32058410c401181ae000410b8120801f083c06b809d001e00040088120801f035c10781c3001e176a008c35723aa14840a58255003d))) (q (q (ReplayFast.packedGroup 6 0x15e3048056805f01a4304806101fa0034069811b021a045c0b58041005e059400480bf0266001c0058033017605741008fbf21da449c07081350e1212e4896406980c203f400680d3023601a4046912900ae02ec100408d80c203f400680d30236045c0b5808d0812002405f80330e2a02ec1008fbf224e44b425c815c811b0324030810d011901a60648061001a043403480570812023638784f480d3018407e800d01a6046c08681170082059400480bf0266002c0348163011a0804216813702d9023607088fd220901a608b80fd01a6046c003810d02ca04cc05f816b008200cc38a80bb053e080407080691f5e440c885808d022101a6070818511f205cc7c94061801a05ac02084d9019e00e4003800b001205946ab810100d2018404b8115203a0a8c81140619f5a3eac7d884f300c20d3c7d9411589b2025c3048179239604540c49070822b182415182d4812f025c279870f21f5025e04b90eb00c243c204bc0d5012e01840c690f880c313b4030409781aa06348864069808200240808d57000e035401c8165001611f4006816b005e033c04b84ed239613cc0308069022a04d40cf8185031a426209ac19f01aa44ec1bb83bd21121ff415482de822b067c0c28f9680d303540c580691efa3e141a78f8280d304d408a806883173c5478b834f1e1d04d67fb8ffd0e623ffa034c069026a064c8194135869e12dc82b82a9148d01a60c9904a80c303242fc806100fe01b4034813500660c7c0fb86ff04b9025e004800701aa0594005800d02d6025c8fc818b032e40dc7bf8f111ff212dc08a8a4705521c3c81e41978012059404b91f9032e06147c84197808200340b58007001600240b28d57012e47e40c580d5030a42340c6c4b7006605720c5d02d030a420a04bc009000e00e4005800d09b2033c04b818b069e067c816418b833e40da04bd121229209b47e38f4b04ea12dc04b877d104e14520bcd0eb21f243ec1518fac82d703040b5417782f20b840bb417982f20c44055912082f305e48944183a1de0c5c875415383be2e241198152830344141a7910282f30bcc8a1417782960c5c1a7911c82e712dc0ae412189560482088c4b904f62eda069c0d3002e0444004814c82df243486841118e1e044406980f50176034404d80171aa6360a069c1730e2a05dc08680c902e61c2427a85d301a605bc0208d5701a2026c0068117006602ec36385ad0f0e01d402b8c59067e001c15091fd11f505de005816e82e7034c0b7804119c5034e0b780d10136032408680bb01a61c3c27a84091b05034e06980d1013602ec9eb803302de01046ab8101001a045c0b9815d0e3a0e940a58325097212d47de8fbf06263f0a0b9c0bb02de010408080d10136034c006841109e61c7402d935482df034404d80d302de10849c2871b020d05be081810682cf04bc3b686850cf6454418d8ef082c7457c89b80ab22b5056e05e90d682a7302c11382708297052c893911f062644ba0a5c14b22820c048aa414b85e20cd48a4413b832e069413640018c6e000209bc755000104d60d48000826704cc000412d826a0002091c18d000104868d18000823f09dc000411ba326000208cd2530001045e92780008187030c0004113850a0002088c3a900010436226800081fb0f0400040f190060002077c63f0001038e638800081b3223400040d59a7e0002069d2790001034690780008197192c00040c98b060002062c585000103062b3800081771d3c00040b58b0e0002056c499000102a624a8000814f1d1c00040a58b420002051c59f0001027e2ce8000813b15ac000409b8ad2000204cc09921760d84752409985d60d3c74f408f8666457a03fc5b9000101f622a800080db1274000406188b64b0202dc5cb0ba61c7201ec03d00e1015e096800080a32b3c3178ad6809f052c000404d88be220a024c41504a5011e99f8000807b00f41058060807b03c401e4043a86e000201ec20b1ccd00ce3a98000805306c401482c7216d008e019801f00462c8a019c1830346062a014c1b1058e0db47504023830a0674743401183920614071400180221d44000400385d6431a000c0110002000c01185e50052003c90180330ef61e048ea87b7007a000c01185e5002200040079203006603f4021849b075e1062021c003004617948ea802902f2000c01a80230bca003c90180fd005200448ea87b7085200cc3698e011d263a4417086b51d1d00f60bc907720f250e401a834f1d12003483840338022000c01185e50e8a186401a8609001e480c01486d30376000405391d502e210a43db80d30ef6163c3c080c10565008e09280d88007008c0a78149000604ec0194023851a05242d380328007000c385809f00061c2c014815b0ab215dc2ed80230e0608fc14681f10b31008e008800100e2190c03f400382b6156409280230006492c0388581024a00440bb93fb0de2168c381822900ae19441234023824a4912008c03d009a09ac008810d0046000c03880a7083e010c01980310ae21f2414a40438022045a011c023007a0c1441f4023807a01240fc80430b5a1da402380330062008c3ed8ea8808f00f402487690b5a07e408980ad00a6028c7944043809e00f4261803300a2010c09c839902e201341a2803d00921d24086807d005215941ae82b7067a128429740438732) (ReplayFast.packedGroup 6 0x439c83590b121c20aa40ac802703f605d43d087a310c20132046c0bb0a9101362e1861f10421b8432c402fa17a064c831401b802200bc00683bb03cd00460508033008200440b8802f1aae00341dd812100360134207804f011a0572026c033022e433c85c81731f45006e05d807f08fa0804086841280230034071801b014200cc00890bb009a01fc0738056809b038c26c915d00360284026808d8e2a0232026d0e900661c5426981d30e1e029c86f814900990046071832b00360284019801121d20574073c71509a500468fc84d922ba0104071800b0022007a071c4d922ba103c07190cf2186136c38790d481c700e405d807f0401037686790b921a242b40758fa2814303d405b4035a15242c43988f9c802b0dac05b8033006a041407f80c9124225c48e5891b0e2e12ac0ae88cf002a500c4ca84b5023500d605b80ff014200d2068d403028a137c77a90a3030e415a055c0ab006b02dc08282fd01fe00d4068801501ba037e056818e81bb472c019807f015a05b4244848681a302dc38d8104806b00cc0ae8171065600d4389801523e2212c4a38187167e110a01ac32b06d600d477240c3806602ec52c8141141102de020882a816700cc05d80c70b4e049a042c5ad00a602147a640b181360292055c0c10085026663f8c6d069e31ea048c263039d023e5288a5914b627445134069a80601a41758144810f03f42fa407d801a041a03bc32d183101be0cc8ea303424342034ce6b1cd20d3c736406580ca01a4705836d1ba501a617583611b9d019663e8c79069e31aa02ec25d17ba096a026c04d14ed0006002805d00020c5418d9156800301740008005228a0ccc0af405d8002001476a8ee10622057a00ec0a900e10016000812f0e36000405980a9002e0ab2000c001000a0e7407340058bf200041ce8063000a007402e8065190607bc737871b1dce041406e4065800201742fc801d073a0014031871b004207d40f780ed05750176051801d8002007477080ab1dcd0076000836d0676455a002c09b01524d62000c005015201f40098000800b01740028e1d1bb2173c167400580d20174031807700ca00741e58005014607ba00ec01910d247c4658400580c601bc00c846308b6044c00980172402457c7a88fcb20a63dc48b58fef010e03a40ab801d04f60012032c07708c601a40328f6a80ef01dc03480b1225501de034805d00c601dc04781132402456c199819a80ef01a402e8077011f47c404740778a6e01a402e806300ee023e047915a80ef480400b81d480d301740318ecb1dde320c2e78069077203048f8925d08b60342034c01300f90176031805d1d96320c77382e11dc201a477b80a900df01bc062845b099101a677382e11dc202a477382e11dc2320c3048063003201a40609453196101a600c8e811dce0b847708c830c12018c00980170772391c73085ab04f601b41b58cb104e20c2477c92e305d9017603482eb05ce455c0098f4f08c601747b640698c1202da016c15b066a42ea001c0030059019e900800d02ce090202dc0f3063603a406f82eb21f63f1c4218fea8007016c18d800280b73a8418b8ea6809b29c43728a46800f02ec003402da1ae3a9419490c48057026485e90d706da3a9a004c4630099001e019802d000e038c004802b0201001e01686bb005a001c01d403da436053c52c4007805a030c0068033000e47546c1825b00f6079a003c0f7005a030c01e809f0066029c2d68877001200342a480211b06001c066800b00c201d40b6806706d609b402d817d05920b340db833703c6079c09d806921f5016e1b58d83015e16b431380210dda01dc11181d903c6096c04892af06f2219443383370f264604165805b0e3a191c3648cd500aa31a490b89f881ef00b4004800d0a9216b4019812301c6355c43b802f02ca360c0bf8069001601d40b6815d044e0dac81981852111038e01d802c818700b42a483bb079a01ce017803a807b00b401e8549079a034c01d403d805a003408a402d805a0ab400b803d1b06053201ec0a3013e00b41568017004200f40398463018501ce15680170a92189c039804919aa0422061cd83009100f6082803c805b1524010871b0232028c01680490186005438d8119013e1524016804908c6008401980a30b5a030c07b81310e22038c0b88869023a07ac675807103ca0cbc035411d80ea0dac4d29403028a0db426f8ef481c7028c38b871b0066038c3d5923d02ba01d40b6882d044e0dac08dcec92112061c81940f781ee07bc15a80708187189c0d68073804a07ba016c71b02321c5c38885490066006401680170baa004c25980c3035a191c3c38171079a187408d811d065e01c417e80cd23aa096c03984db06363bd2039ced31e9601cc863411da29245947e4916322c2412c2f686b902ae171c09a411b823a046c19481a1206d046e7748eeb1dda39f408d8e5c826b09ec368411d85d60c5c76b8edb1cf23b6472d811b8bd6055c2e0827b127104660a680fd0841045608882c1023104460bb814a81fb03040684079823a04fc03c4051829e04f402840c780ea18bc0b64097829229d2034c069221a0bcc878408d83b6235c25c80c680d30eec180818280c30b140a0813914b5015e0d3815c805f0104006806100d218240178057066a002c0c0819f01c100be034800d005e)) (q (ReplayFast.packedGroup 6 0x1405480ca800b008c01d8009018a02ec01180710066032c0038005001e0142004c04f018a02ec00e804300fe001c052802300e203c4002803300a2031405280430042008c08791d50102112c0988009009600a200ec07f003a010c05d802300e205c40788037065e04f407d80d7009e47547638153029e3a9401f8258803b0314011804300fe029403880f1006e04f4018801d006a00ec10a4035814e2bba00ec02300e200dc06b804f042a053c00e40318176008c03f8071006e03c40188271009e0852018c171004601fc038832b09520ecc01b80f10066000c0278035042a00c475b8ec70e2a053c07288e7023e261c0aa4047815a001c03180010126117c006870f012900d6003804f000100a605d872704b200a2016c565108100ae05d825a804700cc0e6401b82d2008a005c1250272030c09c879d028209242c084890c5e225c328800b068e020c51a84710e66109452082a70cd6226c02a805f100e1dec06c843b015a086a005c4890c5e160444b86510e66049462d888922fa0a9c631836b18b622248be86090912109433a80a7011e296c2c0836f0eb21b7c056800b247a006c17e84e50e3a152410280c506f219d4272827d04424b94311820d08ed002e304819f01c20064005814c804b18bc2b0842504960d044cd8c63112a1dd412581410cea00940a780710036096c12e80a714160d8c1d3885105ca27e461289fa804f47540b6401f802a00760538c04802b07340b681cd14a215941a690e9179e0da400a889b23021cb436480bb04e21cbc314862d113e1dc404580b50216245c8ea8b6d0caa0074065877b08fa2e8c34786cb11e606cc30480c1017e010c0b88003055615f438e841d0ec2129c26880170999007605d8271039a29442b2834d002a226c8c0872d0d921cbc0a18287076100568748733069209ba009c0410066000c05d801323aa096c0948eb48027045c0198013000602ec05580748027000c1e3892080071c6c0138003031e0034088400380d200ac01980a900061c6c0138013009203bc078923c8027009c38d80490006014c09780ef0165000e38d8027002a02a401a801d000601ec024802d00e2004c0db83590efd004e140806d00b2119c22e8049003201bc00988c5064207a408985ad00b6019c097801f16850076036825d003a011c016401d80da02a4013871b04ba084402c804900de0bf41818065003a031c097403581520164013871b009200540b8832f00e20bf400b80cd0359007603685d50c8e078c2da87230b6209a200ac035006607340348035003a01b48ea871b004e012400c82fd006601d400a9403099616ac03f83b9025a033201ac01d006a0134019808c809b00cc013871b00d20124035801d23aa009c38d8069009200d40298047009a01c2029c06d018a33548f5404d80da01e40974035804e1c6c0348035006602a40368047009216b4009804c806b00cc00e802d80b248f200ec02d003a00ae03680270e3600cc015402d8066033c01d806d004e1c6c015c25b0562000a013c03502e200ac013803b00e61c6c0548071065e00dc018402b8e3600d40398027007605c443480a900e200641979402804f00d40b8804105fa07ac019807300da21a438d80a9004e014c1e68601002600ac12d81dd23aa0334016402780e602a401a804105fa00cc036871b004e00ac12d91d5012100ae019807b0055009e054801908c200cc231806d10d2009c109825d00ba10f42a483cc804f00cc12d807b004e099a039c0350e3601a40a6816100e61c6c01a8069010e0532039c0c50136107c41783b50b6500d61dd8073006a01fc05f8091800e02cc0004035806a1c441dd80730146008405d803300fe118c230800700e2000415a85291eb648f43d58078806b0324058871b077601cc0a680bb040200641e58035105a121a01ac3bb00e602ec38d814d00320804019803505ee472c24340358e360c1c01a825d04b64e7c023923c806b053400c820100690236077923c803b010400e407d81420532035c447002e0352032c03310ee0972018c0a3013e3b9404c8065009201b4003846308c201ac2d480010cee00c401981cd275a01d2018c46300da002409892070062499a037c07d00de0c5c1948c7880fb382c63e831b1bd901be6f482eb18dd01a6020803a803f007c0e281b4803f036c00f404d809209740488002806b01bc070402f806602ec12d82b1002100b6034940301a2137c1a782eb1d99006e0088609005a053400d80190342007a00dc0110c1200b40a6801b0c120064716401b805a0044013801b079218240a68019105a007c0cf8e9c805b02b4013c07f00360044304802708c200b4755802f0cee001c754402f80660734008802b0176118c7248019000e017c03a8e3d10fa0784029402d8022009c00d846305d601aa013c1c71d4a0b9c867401b8022182406f8002802300e400d8011001a11f405e802c8037028401380110036010405680dc804f006c2068403218601048568011016e00bc0138170805f043402090ad00220284676813302dd009e86784db21aa26a40b7401b803602a402080110142009a00dc0410022028400d8027801a037200dc01b014201f200dc01103ce1184231801b0022079c1e685e110d20b640b880a1019e02dc07c808d004e242401a834f005d009e85e90e31ebe) (q (ReplayFast.packedGroup 5 0x4002809d00ea001c00180bb013a026c01e8070800f02ec060809d012e302a001c0bb23aa43a405f81710116026c1388003015a00240058007014201f48ed802b0035002e02081028013022c00c800900821c6c0098ca7005638b2004c017000f026c01782ac800702ec04d82010006089c19580a3224e005c00682ac800300142a8809d013600040038149029e092c03880a714de01848ea90e90c5e009a003c001000a030404e809b000e029c004848914b6504460680610c5e0d342ee808b0ece0e741138609015a22aa004c071028e029c52d4007813a026c0bd801f00e10006002809d013600040a48007004a05b2003c005013600040a78071029202748ea80bf21d205c41a080070022008a003c1491336275c0a84001800a026c00091d5000e00240384007813a026c0bd8147000d002600091d5000a026c00a80bf21d205c401a8007813a00b2000c0050182154429c809d013648f40b689d7037e001c4fe800900ae028c001862f0912002c000800d2255002604e809b0182001c4fe816d13ae06fc244923d015a007400480410e36106420b8013003221e424340098a6a00240078170803b02ec04e809b01720212007c0c5015a0f1c01c819080130dbc31784890e66154429c809d0011002e05d836f0c5e122439985ad01a605c4004c00b1146225400482a72706088c0f68a34800f05b4244815d247a011409c834d098e177444980570ee64bc455783030e09001605d80c5000a01fc01980a70086000c05280070042080400e80290062003c91e806100ea031c41f8063006e27f41b58766806f02bc2b0803306de160444b865100121e74005812b02e2015429486df008d0026451889510da1d6439480090d21003e05d8029003a029c019800523aa003c52c8a5b005b275c513400f817647540188029003a01fc02180070006029c0198045028e01c405f90e902e20a6401b8c1900ee15f439d889b0f1200b4044800f055900de317800f000100d64eb84c71bb62d7a018c0bb005201fc019800503fe47540458331032900a605d807f000a05240a0814f00e200a4125808b141100a605d807f0282052400e80a700660014014803123aa00945044031817605040a4803113ee275c50440318176053c0388149017e43a40b88031146228946ed899a806302ec0a78071017e05c4874814913ae292c1a08a92805302ec0a78071028205241628a8323aa43a43178561004f0b6c42783a6803b00cc03f8005003a008e0138a2902922db200ec0a7006605ec0b68071017e43a400f817102920d04537801195262912007c02b0021002636f86090a2d001606280090086) (ReplayFast.packedGroup 0 0x330176)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32807 : (runProg 6 (evenMask 217) (s32807,get4 s32807 0) p32807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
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
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h16 h20 h62 h66 h72 h80 h84 h103 h108 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s32807 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3660,Z7496,(R u1 Z9 1)⟩,⟨Z1171,Z5064,Z1171,Z1171⟩,⟨Z1847,Z5720,Z1847,Z1847⟩,⟨(R u113 Z2615 113),Z6610,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3857,Z7586,(R u8 Z372 8)⟩,⟨Z1330,Z5186,Z1330,Z1330⟩,⟨Z2042,Z6010,Z2042,Z2042⟩,⟨Z2850,Z6801,Z2850,Z2850⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4427,Z7703,(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1452 124),Z5306,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2244,Z6212,Z2244,Z2244⟩,⟨(R u124 Z3035 124),Z6905,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4952,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u93 Z1594 93),Z5553,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2398 45),Z6452,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3420,Z7207,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3721,Z7514,(R u1 Z91 1)⟩,⟨Z1200,Z5101,Z1200,Z1200⟩,⟨(R u109 Z1905 109),Z5768,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),Z6660,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u66 Z500 66),Z3885,Z7620,(R u66 Z500 66)⟩,⟨Z1358,Z5225,Z1358,Z1358⟩,⟨Z2068,Z6060,Z2068,Z2068⟩,⟨Z2876,Z6820,Z2876,Z2876⟩⟩,⟨⟨(R Z721 u80 80),Z4539,Z7735,(R Z721 u80 80)⟩,⟨(R u93 Z1488 93),Z5449,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2299 45),Z6274,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6965,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u20 Z1005 20),Z4978,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1734 u2 2),Z5598,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6488,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3500,Z7229,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u8 Z251 8),Z3761,Z7540,(R u8 Z251 8)⟩,⟨Z1216,Z5127,Z1216,Z1216⟩,⟨Z1950,Z5843,Z1950,Z1950⟩,⟨Z2773,Z6721,Z2773,Z2773⟩⟩,⟨⟨Z548,Z4143,Z7649,Z548⟩,⟨Z1391,Z5248,Z1391,Z1391⟩,⟨Z2159,Z6118,Z2159,Z2159⟩,⟨(R u113 Z2933 113),Z6837,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4671,(R Z7769 u108 108),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5489,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2320 109),(R Z6374 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3242 128),Z6993,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z1102,Z5003,Z1102,Z1102⟩,⟨(R Z1788 u39 39),Z5633,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2526 49),Z6533,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3563,(R Z7250 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3821,Z7567,(R u8 Z356 8)⟩,⟨(R u29 Z1255 29),Z5152,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2009 103),Z5980,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2820,Z6759,Z2820,Z2820⟩⟩,⟨⟨Z575,Z4227,Z7673,Z575⟩,⟨(R u20 Z1415 20),Z5272,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2209,Z6178,Z2209,Z2209⟩,⟨Z3011,Z6858,Z3011,Z3011⟩⟩,⟨⟨(R u20 Z894 20),Z4915,(R Z7819 u108 108),(R u20 Z894 20)⟩,⟨(R u29 Z1556 29),Z5522,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6412,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3323,Z7113,Z3323,Z3323⟩⟩,⟨⟨Z1135,Z5028,Z1135,Z1135⟩,⟨Z1827,Z5675,Z1827,Z1827⟩,⟨Z2575,Z6564,Z2575,Z2575⟩,⟨Z3617,(R Z7336 u108 108),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3674,Z7501,(R u66 (R u65 Z63 65) 66)⟩,⟨Z1177,Z5069,Z1177,Z1177⟩,⟨Z1854,Z5733,Z1854,Z1854⟩,⟨Z2628,Z6624,Z2628,Z2628⟩⟩,⟨⟨Z459,Z3873,Z7591,Z459⟩,⟨Z1337,Z5210,Z1337,Z1337⟩,⟨(R u8 Z2046 8),Z6018,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2859,Z6807,Z2859,Z2859⟩⟩,⟨⟨Z618,Z4451,Z7708,Z618⟩,⟨(R u29 Z1468 29),Z5425,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2251,Z6222,Z2251,Z2251⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6920,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u20 Z993 20),Z4961,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1628 u64 64),Z5568,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6460,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3452,Z7213,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3729,Z7519,(R u1 Z101 1)⟩,⟨(R u8 Z1204 8),Z5106,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1931,Z5779,Z1931,Z1931⟩,⟨(R u62 Z2736 62),Z6668,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z504,Z4063,Z7633,Z504⟩,⟨Z1369,Z5230,Z1369,Z1369⟩,⟨(R u45 Z2084 45),Z6072,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u128 Z2880 128),Z6824,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z741,Z4573,Z7742,Z741⟩,⟨(R u93 Z1492 93),Z5457,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2305 45),Z6350,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z6977,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u20 Z1009 20),Z4984,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1749,Z5603,Z1749,Z1749⟩,⟨(R u49 Z2505 49),Z6500,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3510,Z7235,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z267,Z3767,Z7544,Z267⟩,⟨(R u20 (R u8 Z1220 8) 20),Z5133,(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨Z1964,Z5865,Z1964,Z1964⟩,⟨(R Z2782 u126 126),Z6736,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4155,Z7655,(R (R Z562 u67 67) u73 73)⟩,⟨Z1400,Z5254,Z1400,Z1400⟩,⟨Z2170,Z6132,Z2170,Z2170⟩,⟨Z2946,Z6842,Z2946,Z2946⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4695,(R Z7776 u108 108),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1508 29),Z5495,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2324 109),Z6382,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R Z7002 u108 108),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z1114,Z5008,Z1114,Z1114⟩,⟨(R u103 Z1797 103),Z5643,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2532 49),Z6538,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3569,(R Z7272 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u8 Z360 8),Z3829,(R Z7571 u108 108),(R u8 Z360 8)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5159,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u103 Z2016 103),Z5988,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2828,Z6769,Z2828,Z2828⟩⟩,⟨⟨Z580,Z4251,Z7680,Z580⟩,⟨(R u20 Z1421 20),Z5279,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2213,Z6186,Z2213,Z2213⟩,⟨(R Z3021 u60 60),(R Z6865 u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u66 Z928 66),Z4922,(R Z7825 u108 108),(R u66 Z928 66)⟩,⟨(R u29 Z1566 29),Z5531,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2357 109),Z6420,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3327,(R Z7130 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z1143,Z5042,Z1143,Z1143⟩,⟨Z1831,Z5693,Z1831,Z1831⟩,⟨(R u49 Z2579 49),(R Z6574 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3633,Z7356,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3707,(R Z7505 u108 108),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1182,Z5090,Z1182,Z1182⟩,⟨(R Z1865 u108 108),Z5739,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z2659 124),(R Z6636 u108 108),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z478,Z3877,Z7603,Z478⟩,⟨Z1346,Z5215,Z1346,Z1346⟩,⟨(R u8 Z2050 8),Z6030,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2866 u64 64),(R Z6811 u108 108),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4479,(R Z7715 u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1474 29),Z5433,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2260,Z6246,Z2260,Z2260⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6950,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u20 Z997 20),Z4967,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u128 Z1650 128),Z5576,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6468 u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3458,Z7218,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z3735,(R Z7524 u108 108),(R u20 (R u8 Z158 8) 20)⟩,⟨(R u20 Z1208 20),Z5111,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1940,Z5801,Z1940,Z1940⟩,⟨(R u62 Z2749 62),Z6682,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z519,Z4083,Z7637,Z519⟩,⟨Z1381,Z5237,Z1381,Z1381⟩,⟨(R (R Z2133 u73 73) u97 97),Z6080,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u128 Z2884 128),Z6829,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R Z772 u80 80),Z4603,(R Z7749 u108 108),(R Z772 u80 80)⟩,⟨(R u93 Z1496 93),Z5463,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6358,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6983,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u29 Z1044 29),Z4991,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u66 Z1754 66),Z5611,(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨(R u113 Z2511 113),(R Z6508 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3528,(R Z7241 u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z293,Z3794,(R Z7550 u108 108),Z293⟩,⟨Z1236,Z5139,Z1236,Z1236⟩,⟨Z1972,Z5956,Z1972,Z1972⟩,⟨Z2787,Z6750,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z566 16),Z4171,Z7661,(R u16 Z566 16)⟩,⟨Z1407,Z5261,Z1407,Z1407⟩,⟨(R Z2185 u108 108),(R Z6144 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2970 u60 60),(R Z6849 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4906,Z7783,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1528 93),Z5509,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,Z6392,Z2329,Z2329⟩,⟨(R u128 (R u124 Z3308 124) 128),Z7022,(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩,⟨⟨Z1119,Z5015,Z1119,Z1119⟩,⟨Z1819,Z5656,Z1819,Z1819⟩,⟨(R u113 Z2552 113),(R Z6544 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3577,Z7308,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u16 (R u8 Z364 8) 16),Z3847,Z7578,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1316,Z5172,Z1316,Z1316⟩,⟨(R u103 Z2024 103),Z5996,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u103 Z2833 103),Z6793,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 Z584 16),Z4347,Z7691,(R u16 Z584 16)⟩,⟨(R u20 Z1430 20),Z5292,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2233,Z6193,Z2233,Z2233⟩,⟨(R u124 Z3026 124),Z6870,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z953,Z4926,Z953,Z953⟩,⟨(R u93 Z1580 93),Z5536,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2364 109),Z6428,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3335,Z7158,Z3335,Z3335⟩⟩,⟨⟨Z1147,Z5050,Z1147,Z1147⟩,⟨Z1835,Z5708,Z1835,Z1835⟩,⟨(R u49 Z2590 49),Z6582,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3641,Z7390,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3713,Z7509,(R u66 (R u65 Z71 65) 66)⟩,⟨Z1196,Z5095,Z1196,Z1196⟩,⟨(R Z1870 u108 108),Z5749,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u124 Z2671 124),(R Z6648 u108 108),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u66 Z496 66),Z3881,(R Z7612 u108 108),(R u66 Z496 66)⟩,⟨Z1354,Z5221,Z1354,Z1354⟩,⟨(R u103 Z2061 103),Z6052,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2872,Z6815,Z2872,Z2872⟩⟩,⟨⟨Z715,Z4519,Z7725,Z715⟩,⟨(R u93 Z1484 93),Z5439,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2267 u60 60),(R Z6266 u108 108),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3093 124),Z6954,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u20 Z1001 20),Z4972,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5591,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u16 Z2453 16),Z6476,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3464,Z7224,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3756,Z7533,(R u66 Z182 66)⟩,⟨(R u20 Z1212 20),Z5120,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1946,Z5807,Z1946,Z1946⟩,⟨Z2763,Z6714,Z2763,Z2763⟩⟩,⟨⟨Z533,Z4103,Z7644,Z533⟩,⟨Z1385,Z5242,Z1385,Z1385⟩,⟨Z2152,Z6090,Z2152,Z2152⟩,⟨(R u49 Z2895 49),Z6833,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4651,Z7756,(R u16 (R u8 Z779 8) 16)⟩,⟨Z1500,Z5474,Z1500,Z1500⟩,⟨(R u109 Z2316 109),Z6366,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6987,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),Z4997,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1759 u97 97),Z5620,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2522,Z6516,Z2522,Z2522⟩,⟨Z3536,Z7245,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u103 Z346 103),Z3813,Z7558,(R u103 Z346 103)⟩,⟨(R Z1251 u72 72),Z5144,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1976,Z5966,Z1976,Z1976⟩,⟨(R Z2813 u39 39),Z6754,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u16 Z570 16),Z4203,(R Z7668 u108 108),(R u16 Z570 16)⟩,⟨Z1411,Z5267,Z1411,Z1411⟩,⟨Z2189,Z6154,Z2189,Z2189⟩,⟨(R u124 Z2987 124),Z6853,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4910,(R Z7800 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1534 93),Z5516,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2333 45),Z6404,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3317,Z7084,Z3317,Z3317⟩⟩,⟨⟨Z1125,Z5022,Z1125,Z1125⟩,⟨Z1823,Z5663,Z1823,Z1823⟩,⟨(R u113 Z2556 113),Z6552,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3596,Z7314,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u16 (R u8 Z368 8) 16),Z3852,Z7582,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1323,Z5178,Z1323,Z1323⟩,⟨(R u103 Z2028 103),(R Z6002 u108 108),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2843,Z6797,Z2843,Z2843⟩⟩,⟨⟨Z599,Z4379,(R Z7698 u108 108),Z599⟩,⟨Z1445,Z5298,Z1445,Z1445⟩,⟨(R Z2238 u108 108),Z6204,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3031 124),Z6876,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R (R Z983 u67 67) u81 81) u84 84),Z4931,(R (R (R Z983 u67 67) u81 81) u84 84),(R (R (R Z983 u67 67) u81 81) u84 84)⟩,⟨(R u93 Z1590 93),Z5544,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2385 45),Z6436,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3399,Z7203,Z3399,Z3399⟩⟩,⟨⟨Z1161,Z5060,Z1161,Z1161⟩,⟨Z1840,Z5713,Z1840,Z1840⟩,⟨(R u113 Z2604 113),(R Z6602 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3649,Z7492,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3668,Z7497,(R u1 Z11 1)⟩,⟨Z1172,Z5066,Z1172,Z1172⟩,⟨Z1848,Z5721,Z1848,Z1848⟩,⟨(R u113 Z2616 113),Z6612,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3861,Z7588,(R u16 (R u8 Z373 8) 16)⟩,⟨Z1332,Z5189,Z1332,Z1332⟩,⟨(R u8 Z2043 8),Z6012,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2852,Z6803,Z2852,Z2852⟩⟩,⟨⟨(R Z615 u108 108),Z4431,(R Z7705 u108 108),(R Z615 u108 108)⟩,⟨(R u124 Z1455 124),Z5309,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2246,Z6214,Z2246,Z2246⟩,⟨Z3038,Z6906,Z3038,Z3038⟩⟩,⟨⟨(R u20 Z990 20),Z4955,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1595 93),Z5554,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2409 109),Z6454,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3422,(R Z7208 u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,(R Z7515 u108 108),(R u1 Z92 1)⟩,⟨Z1201,Z5102,Z1201,Z1201⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5769,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2713 113),Z6662,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z501,Z3886,Z7621,Z501⟩,⟨Z1359,Z5226,Z1359,Z1359⟩,⟨Z2070,Z6062,Z2070,Z2070⟩,⟨(R u128 Z2877 128),Z6821,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z722,Z4551,Z7736,Z722⟩,⟨(R u93 Z1489 93),Z5450,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2301 45),Z6276,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6974,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u20 Z1006 20),Z4980,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1735 u2 2),Z5599,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R u49 Z2492 49),Z6494,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3501,Z7230,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3762,Z7541,(R u8 Z261 8)⟩,⟨(R u8 Z1217 8),Z5128,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1953,Z5846,Z1953,Z1953⟩,⟨Z2776,Z6723,Z2776,Z2776⟩⟩,⟨⟨Z557,Z4145,Z7652,Z557⟩,⟨Z1394,Z5249,Z1394,Z1394⟩,⟨Z2160,Z6122,Z2160,Z2160⟩,⟨(R u113 Z2934 113),Z6839,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4675,Z7770,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1505 29),Z5490,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2321 109),(R Z6376 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3263,(R Z6994 u108 108),Z3263,Z3263⟩⟩,⟨⟨Z1107,Z5005,Z1107,Z1107⟩,⟨Z1789,Z5634,Z1789,Z1789⟩,⟨(R u49 Z2528 49),Z6534,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3564,Z7251,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3823,Z7568,(R u8 Z357 8)⟩,⟨(R u93 Z1281 93),Z5153,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2010 103),Z5982,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2821 103),Z6761,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 Z576 16),Z4229,Z7674,(R u16 Z576 16)⟩,⟨Z1416,Z5273,Z1416,Z1416⟩,⟨Z2210,Z6180,Z2210,Z2210⟩,⟨Z3017,Z6861,Z3017,Z3017⟩⟩,⟨⟨(R Z908 u2 2),Z4916,(R Z7820 u108 108),(R Z908 u2 2)⟩,⟨(R u29 Z1557 29),Z5525,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2338 45),Z6414,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3324,Z7120,Z3324,Z3324⟩⟩,⟨⟨Z1136,Z5037,Z1136,Z1136⟩,⟨Z1828,Z5676,Z1828,Z1828⟩,⟨(R u49 Z2576 49),Z6569,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3619,(R Z7346 u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3675,Z7502,(R u66 (R u65 Z64 65) 66)⟩,⟨Z1179,Z5072,Z1179,Z1179⟩,⟨Z1856,Z5734,Z1856,Z1856⟩,⟨Z2634,(R Z6630 u108 108),Z2634,Z2634⟩⟩,⟨⟨Z465,Z3874,Z7594,Z465⟩,⟨Z1341,Z5211,Z1341,Z1341⟩,⟨Z2047,Z6020,Z2047,Z2047⟩,⟨(R Z2862 u64 64),Z6808,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4455,Z7709,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1470 29),Z5426,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2253,Z6224,Z2253,Z2253⟩,⟨(R u124 Z3080 124),Z6947,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u20 Z994 20),Z4962,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u128 Z1641 128),Z5571,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u109 Z2420 109),Z6462,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3454,Z7215,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3730,Z7520,(R u1 Z103 1)⟩,⟨Z1205,Z5108,Z1205,Z1205⟩,⟨Z1934,Z5782,Z1934,Z1934⟩,⟨(R u62 Z2742 62),Z6676,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u66 Z505 66),Z4071,Z7634,(R u66 Z505 66)⟩,⟨Z1370,Z5231,Z1370,Z1370⟩,⟨(R u109 Z2110 109),(R Z6074 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u128 Z2881 128),Z6825,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z750,Z4575,Z7743,Z750⟩,⟨(R u93 Z1493 93),Z5458,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),Z6352,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6979,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u20 Z1014 20),Z4986,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1750,Z5604,Z1750,Z1750⟩,⟨(R u113 Z2506 113),Z6502,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3512,Z7238,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3771,(R Z7546 u108 108),(R u66 Z290 66)⟩,⟨(R u8 Z1221 8),Z5134,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1966,Z5922,Z1966,Z1966⟩,⟨(R Z2784 u126 126),(R Z6741 u108 108),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z563 u67 67),Z4163,Z7657,(R Z563 u67 67)⟩,⟨Z1402,Z5257,Z1402,Z1402⟩,⟨Z2179,Z6136,Z2179,Z2179⟩,⟨(R u62 Z2953 62),Z6843,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4707,(R Z7777 u108 108),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5498,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2325 109),Z6384,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3299 128),Z7003,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨Z1116,Z5011,Z1116,Z1116⟩,⟨(R u103 Z1808 103),Z5646,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2549 113),Z6540,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3572,Z7278,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u16 (R u8 Z361 8) 16),Z3830,Z7572,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1307,Z5160,Z1307,Z1307⟩,⟨(R u103 Z2019 103),Z5990,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2829 103),(R Z6772 u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z581,Z4327,Z7688,Z581⟩,⟨(R u20 Z1424 20),Z5280,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2215,Z6188,Z2215,Z2215⟩,⟨(R Z3022 u60 60),(R Z6866 u108 108),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z4923,Z7834,(R (R Z931 u81 81) u84 84)⟩,⟨(R u29 Z1567 29),Z5532,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2359 109),(R Z6422 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3328,Z7132,Z3328,Z3328⟩⟩,⟨⟨Z1144,Z5043,Z1144,Z1144⟩,⟨Z1832,Z5694,Z1832,Z1832⟩,⟨(R u49 Z2586 49),(R Z6576 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3635,Z7364,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3708,Z7506,(R u66 (R u65 Z68 65) 66)⟩,⟨Z1184,Z5091,Z1184,Z1184⟩,⟨(R Z1866 u108 108),Z5742,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u124 Z2662 124),(R Z6640 u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z481 u2 2),Z3878,(R Z7605 u108 108),(R Z481 u2 2)⟩,⟨Z1348,Z5216,Z1348,Z1348⟩,⟨(R u103 Z2057 103),Z6034,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2867,Z6812,Z2867,Z2867⟩⟩,⟨⟨Z671,Z4495,Z7718,Z671⟩,⟨(R u29 Z1475 29),Z5434,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2264,Z6254,Z2264,Z2264⟩,⟨(R u124 Z3087 124),Z6951,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u20 Z998 20),Z4968,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1653 u80 80),Z5577,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2424 109),Z6470,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3460,Z7219,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3737,Z7525,(R u8 Z159 8)⟩,⟨(R u8 Z1209 8),Z5114,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1941,Z5802,Z1941,Z1941⟩,⟨Z2750,Z6684,Z2750,Z2750⟩⟩,⟨⟨Z522,Z4087,Z7639,Z522⟩,⟨Z1382,Z5238,Z1382,Z1382⟩,⟨Z2136,Z6082,Z2136,Z2136⟩,⟨Z2885,Z6830,Z2885,Z2885⟩⟩,⟨⟨(R Z773 u80 80),Z4607,(R Z7751 u108 108),(R Z773 u80 80)⟩,⟨(R u93 Z1497 93),Z5464,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2313 109),Z6360,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,Z6984,Z3211,Z3211⟩⟩,⟨⟨(R u29 Z1056 29),Z4992,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1755,Z5612,Z1755,Z1755⟩,⟨(R u113 Z2512 113),Z6510,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3530,Z7242,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3799,Z7552,(R (R Z297 u69 69) u72 72)⟩,⟨Z1242,Z5141,Z1242,Z1242⟩,⟨Z1973,Z5958,Z1973,Z1973⟩,⟨Z2789,Z6751,Z2789,Z2789⟩⟩,⟨⟨Z567,Z4175,Z7662,Z567⟩,⟨Z1408,Z5262,Z1408,Z1408⟩,⟨(R Z2186 u108 108),Z6146,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z2975 124),Z6850,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z796 16),Z4907,Z7789,(R u16 Z796 16)⟩,⟨(R u93 Z1529 93),Z5510,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2330 45),Z6394,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z7029,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨Z1121,Z5016,Z1121,Z1121⟩,⟨Z1820,Z5658,Z1820,Z1820⟩,⟨(R u113 Z2553 113),Z6546,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3589,Z7311,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u8 Z365 8),Z3848,Z7579,(R u8 Z365 8)⟩,⟨Z1317,Z5173,Z1317,Z1317⟩,⟨(R u103 Z2025 103),Z5998,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2835,Z6794,Z2835,Z2835⟩⟩,⟨⟨Z585,Z4351,Z7692,Z585⟩,⟨Z1440,Z5293,Z1440,Z1440⟩,⟨Z2235,Z6194,Z2235,Z2235⟩,⟨(R u124 Z3028 124),Z6871,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z954,Z4927,Z954,Z954⟩,⟨(R u93 Z1581 93),Z5537,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2381 u126 126),Z6430,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3337,Z7165,Z3337,Z3337⟩⟩,⟨⟨Z1148,Z5053,Z1148,Z1148⟩,⟨Z1836,Z5710,Z1836,Z1836⟩,⟨(R u49 Z2591 49),Z6584,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3642,Z7489,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3716,Z7510,(R u66 Z87 66)⟩,⟨Z1197,Z5096,Z1197,Z1197⟩,⟨Z1871,Z5754,Z1871,Z1871⟩,⟨(R Z2677 u84 84),Z6654,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z497,Z3882,(R Z7615 u108 108),Z497⟩,⟨Z1355,Z5222,Z1355,Z1355⟩,⟨(R u103 Z2062 103),Z6054,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2873,Z6816,Z2873,Z2873⟩⟩,⟨⟨(R Z718 u80 80),Z4527,Z7730,(R Z718 u80 80)⟩,⟨(R u93 Z1485 93),Z5442,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2268 u60 60),(R Z6268 u108 108),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6959,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u20 Z1002 20),Z4973,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5593,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2456 u64 64),Z6480,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3465,Z7225,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),Z3758,Z7536,(R (R (R Z192 u67 67) u72 72) u84 84)⟩,⟨(R u20 (R u8 Z1213 8) 20),Z5122,(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨Z1947,Z5810,Z1947,Z1947⟩,⟨Z2764,Z6717,Z2764,Z2764⟩⟩,⟨⟨Z536,Z4107,(R Z7645 u108 108),Z536⟩,⟨Z1386,Z5243,Z1386,Z1386⟩,⟨Z2156,Z6094,Z2156,Z2156⟩,⟨(R u113 Z2921 113),Z6834,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z780 16),Z4653,Z7757,(R u16 Z780 16)⟩,⟨(R u29 Z1501 29),Z5475,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),Z6368,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6988,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z1083 93),Z4998,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1765,Z5621,Z1765,Z1765⟩,⟨(R u49 Z2523 49),Z6520,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3538,Z7246,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),Z3816,Z7559,(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5147,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u103 Z2004 103),Z5974,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2816 103),Z6755,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u16 Z571 16),Z4211,(R Z7669 u108 108),(R u16 Z571 16)⟩,⟨Z1412,Z5268,Z1412,Z1412⟩,⟨Z2197,Z6156,Z2197,Z2197⟩,⟨(R u124 Z2988 124),Z6854,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4911,Z7803,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1553,Z5517,Z1553,Z1553⟩,⟨(R u45 Z2334 45),Z6406,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3318,Z7087,Z3318,Z3318⟩⟩,⟨⟨Z1132,Z5023,Z1132,Z1132⟩,⟨Z1824,Z5667,Z1824,Z1824⟩,⟨(R u113 Z2557 113),Z6554,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3613,Z7318,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u8 Z369 8),Z3854,Z7583,(R u8 Z369 8)⟩,⟨Z1327,Z5179,Z1327,Z1327⟩,⟨(R u103 Z2029 103),(R Z6004 u108 108),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2844,Z6798,Z2844,Z2844⟩⟩,⟨⟨Z605,Z4387,Z7699,Z605⟩,⟨(R u124 Z1446 124),Z5299,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2239 u108 108),(R Z6206 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3032 124),Z6881,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z4932,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u93 Z1591 93),Z5545,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2386 45),Z6438,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3412,Z7204,Z3412,Z3412⟩⟩,⟨⟨Z1167,Z5061,Z1167,Z1167⟩,⟨Z1841,Z5716,Z1841,Z1841⟩,⟨(R u113 Z2605 113),(R Z6604 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3651,Z7493,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3671,Z7498,(R (R u1 Z18 1) u2 2)⟩,⟨Z1173,Z5067,Z1173,Z1173⟩,⟨Z1850,Z5724,Z1850,Z1850⟩,⟨(R u113 Z2617 113),Z6616,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z376 8),Z3866,Z7589,(R u8 Z376 8)⟩,⟨Z1333,Z5208,Z1333,Z1333⟩,⟨Z2044,Z6014,Z2044,Z2044⟩,⟨Z2853,Z6804,Z2853,Z2853⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4435,Z7706,(R (R Z616 u80 80) u108 108)⟩,⟨(R u124 Z1458 124),Z5420,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2247,Z6218,Z2247,Z2247⟩,⟨Z3043,Z6907,Z3043,Z3043⟩⟩,⟨⟨(R u20 Z991 20),Z4957,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1606,Z5566,Z1606,Z1606⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6456,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3427,Z7209,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3725,Z7516,(R u1 Z99 1)⟩,⟨(R u20 Z1202 20),Z5103,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1924,Z5770,Z1924,Z1924⟩,⟨Z2731,Z6664,Z2731,Z2731⟩⟩,⟨⟨(R u66 Z502 66),Z4051,Z7625,(R u66 Z502 66)⟩,⟨Z1360,Z5228,Z1360,Z1360⟩,⟨(R Z2082 u72 72),Z6068,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2878,(R Z6822 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z724,Z4561,Z7738,Z724⟩,⟨(R u93 Z1490 93),Z5454,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2302 45),Z6282,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u62 Z3175 62),(R Z6975 u108 108),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨(R u20 Z1007 20),Z4981,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1736 u2 2),Z5601,(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨(R u49 Z2495 49),Z6496,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3505,(R Z7231 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u8 Z262 8),Z3763,Z7542,(R u8 Z262 8)⟩,⟨(R u20 (R u8 Z1218 8) 20),Z5129,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨Z1962,Z5853,Z1962,Z1962⟩,⟨Z2779,(R Z6724 u108 108),Z2779,Z2779⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4147,(R Z7653 u108 108),(R (R Z559 u67 67) u73 73)⟩,⟨Z1395,Z5251,Z1395,Z1395⟩,⟨Z2161,Z6126,Z2161,Z2161⟩,⟨(R u113 Z2939 113),Z6840,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z787 16),Z4679,Z7771,(R u16 Z787 16)⟩,⟨(R u29 Z1506 29),Z5493,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2322 109),Z6378,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 (R u124 Z3295 124) 128),Z6995,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨Z1108,Z5006,Z1108,Z1108⟩,⟨(R Z1791 u39 39),Z5637,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2530 49),Z6536,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3566,(R Z7258 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u16 (R u8 Z358 8) 16),Z3826,Z7569,(R u16 (R u8 Z358 8) 16)⟩,⟨(R u93 Z1287 93),Z5156,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2012 103),Z5984,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u103 Z2823 103),Z6762,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 Z577 16),Z4235,Z7675,(R u16 Z577 16)⟩,⟨(R u20 Z1418 20),Z5276,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2211,Z6182,Z2211,Z2211⟩,⟨Z3018,(R Z6863 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u66 Z926 66),Z4917,(R Z7821 u108 108),(R u66 Z926 66)⟩,⟨(R u29 Z1564 29),Z5527,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6416,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3325,(R Z7121 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z1137,Z5038,Z1137,Z1137⟩,⟨Z1829,Z5688,Z1829,Z1829⟩,⟨(R u49 Z2577 49),Z6572,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3620,Z7348,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3677,Z7503,(R u66 (R u65 Z65 65) 66)⟩,⟨Z1180,Z5088,Z1180,Z1180⟩,⟨Z1857,Z5737,Z1857,Z1857⟩,⟨(R u20 Z2647 20),(R Z6632 u108 108),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z471,Z3875,(R Z7598 u108 108),Z471⟩,⟨Z1343,Z5212,Z1343,Z1343⟩,⟨(R u8 Z2048 8),Z6022,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2864 u64 64),Z6809,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4467,(R Z7712 u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1471 29),Z5427,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2255,Z6226,Z2255,Z2255⟩,⟨(R u124 Z3082 124),Z6948,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u20 Z995 20),Z4965,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1643,Z5572,Z1643,Z1643⟩,⟨(R u109 Z2421 109),Z6464,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3455,Z7216,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3732,Z7522,(R u1 Z104 1)⟩,⟨(R u20 Z1206 20),Z5109,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1936,Z5797,Z1936,Z1936⟩,⟨(R u62 Z2745 62),Z6678,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R Z508 u73 73),Z4075,Z7635,(R Z508 u73 73)⟩,⟨Z1375,Z5234,Z1375,Z1375⟩,⟨(R u109 Z2115 109),(R Z6076 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2882,Z6826,Z2882,Z2882⟩⟩,⟨⟨Z767,Z4595,Z7745,Z767⟩,⟨(R u93 Z1494 93),Z5459,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2308 45),Z6354,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6980,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u20 Z1015 20),Z4987,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u66 Z1751 66),Z5607,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u113 Z2507 113),Z6504,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3515,Z7239,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3773,(R Z7547 u108 108),(R u66 Z291 66)⟩,⟨Z1229,Z5137,Z1229,Z1229⟩,⟨Z1970,(R Z5926 u108 108),Z1970,Z1970⟩,⟨(R Z2785 u126 126),Z6743,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4165,Z7658,(R (R Z564 u67 67) u73 73)⟩,⟨Z1403,Z5258,Z1403,Z1403⟩,⟨(R Z2183 u108 108),Z6138,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u62 Z2964 62),Z6846,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u16 Z793 16),Z4719,(R Z7779 u108 108),(R u16 Z793 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5499,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2326 109),Z6386,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3300 128),Z7011,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z1117,Z5012,Z1117,Z1117⟩,⟨(R (R Z1815 u67 67) u97 97),Z5653,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2550 113),(R Z6541 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3574,Z7280,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u16 (R u8 Z362 8) 16),Z3832,Z7575,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1309,Z5161,Z1309,Z1309⟩,⟨(R u103 Z2021 103),Z5992,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2830 103),Z6773,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 Z582 16),Z4343,Z7689,(R u16 Z582 16)⟩,⟨Z1425,Z5281,Z1425,Z1425⟩,⟨Z2230,Z6190,Z2230,Z2230⟩,⟨(R Z3023 u60 60),(R Z6867 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z936,Z4924,Z7835,Z936⟩,⟨(R u29 Z1568 29),Z5533,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2360 109),(R Z6424 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3331,(R Z7153 u108 108),Z3331,Z3331⟩⟩,⟨⟨Z1145,Z5046,Z1145,Z1145⟩,⟨Z1833,Z5698,Z1833,Z1833⟩,⟨(R u49 Z2587 49),Z6578,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3637,(R Z7378 u108 108),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3710,Z7507,(R u66 (R u65 Z69 65) 66)⟩,⟨Z1193,Z5092,Z1193,Z1193⟩,⟨(R Z1868 u108 108),Z5743,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u124 Z2665 124),(R Z6644 u108 108),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z483 u2 2),Z3879,Z7606,(R Z483 u2 2)⟩,⟨Z1350,Z5217,Z1350,Z1350⟩,⟨(R u103 Z2058 103),Z6046,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2869,Z6813,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z682 16),Z4515,Z7719,(R u16 Z682 16)⟩,⟨(R u29 Z1477 29),Z5436,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2265 u60 60),Z6256,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6952 u108 108),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u20 Z999 20),Z4969,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5580,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2435,Z6472,Z2435,Z2435⟩,⟨Z3462,(R Z7220 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z3738,Z7531,(R u20 (R u8 Z160 8) 20)⟩,⟨Z1210,Z5116,Z1210,Z1210⟩,⟨Z1943,Z5803,Z1943,Z1943⟩,⟨(R u62 Z2754 62),Z6692,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z524,Z4095,Z7640,Z524⟩,⟨Z1383,Z5240,Z1383,Z1383⟩,⟨Z2150,Z6084,Z2150,Z2150⟩,⟨(R u128 Z2886 128),Z6831,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R Z774 u80 80),Z4619,(R Z7752 u108 108),(R Z774 u80 80)⟩,⟨(R u93 Z1498 93),Z5466,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2314 109),Z6362,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3228,(R Z6985 u108 108),Z3228,Z3228⟩⟩,⟨⟨(R u29 Z1057 29),Z4995,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u66 Z1756 66),Z5613,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u113 Z2515 113),Z6512,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3531,Z7243,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z300,Z3810,Z7554,Z300⟩,⟨(R (R Z1248 u72 72) u84 84),Z5142,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1974,Z5962,Z1974,Z1974⟩,⟨Z2796,Z6752,Z2796,Z2796⟩⟩,⟨⟨Z568,Z4187,Z7665,Z568⟩,⟨Z1409,Z5263,Z1409,Z1409⟩,⟨Z2187,Z6148,Z2187,Z2187⟩,⟨(R u124 Z2976 124),Z6851,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4908,(R Z7797 u108 108),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1531 93),Z5512,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2331 45),Z6396,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3310 128),Z7042,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨Z1122,Z5017,Z1122,Z1122⟩,⟨Z1821,Z5659,Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z6548,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3591,Z7312,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u8 Z366 8),Z3849,Z7580,(R u8 Z366 8)⟩,⟨Z1321,Z5174,Z1321,Z1321⟩,⟨(R u103 Z2026 103),Z6000,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2840,Z6795,Z2840,Z2840⟩⟩,⟨⟨Z593,Z4355,Z7694,Z593⟩,⟨Z1442,Z5294,Z1442,Z1442⟩,⟨(R Z2236 u108 108),Z6198,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3029 124),Z6872,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z962,Z4928,Z962,Z962⟩,⟨(R u93 Z1582 93),Z5538,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2382,Z6432,Z2382,Z2382⟩,⟨Z3339,(R Z7181 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z1155,Z5058,Z1155,Z1155⟩,⟨Z1837,Z5711,Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z6588,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3644,Z7490,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3718,Z7512,(R u1 Z89 1)⟩,⟨Z1198,Z5097,Z1198,Z1198⟩,⟨(R Z1894 u39 39),Z5756,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2681,Z6656,Z2681,Z2681⟩⟩,⟨⟨Z498,Z3883,(R Z7616 u108 108),Z498⟩,⟨Z1356,Z5223,Z1356,Z1356⟩,⟨(R u103 Z2064 103),Z6056,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u128 Z2874 128),Z6818,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z719 u80 80),Z4531,Z7733,(R Z719 u80 80)⟩,⟨(R u93 Z1486 93),Z5444,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),Z6270,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6962,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u20 Z1003 20),Z4974,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1712,Z5594,Z1712,Z1712⟩,⟨(R u128 Z2469 128),Z6484,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3467,Z7227,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3759,Z7537,(R u1 Z195 1)⟩,⟨(R u20 Z1214 20),Z5123,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1948,Z5813,Z1948,Z1948⟩,⟨Z2770,Z6719,Z2770,Z2770⟩⟩,⟨⟨Z544,Z4119,Z7646,Z544⟩,⟨Z1388,Z5246,Z1388,Z1388⟩,⟨Z2157,Z6102,Z2157,Z2157⟩,⟨(R u113 Z2927 113),Z6835,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4655,Z7761,(R u16 (R u8 Z782 8) 16)⟩,⟨(R u29 Z1502 29),Z5476,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),Z6370,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6990,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z1095,Z5001,Z1095,Z1095⟩,⟨(R Z1786 u39 39),Z5624,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2524 49),Z6524,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3539,Z7248,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u8 Z354 8),Z3817,Z7561,(R u8 Z354 8)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5150,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u103 Z2007 103),Z5976,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2817,(R Z6757 u108 108),Z2817,Z2817⟩⟩,⟨⟨(R u16 Z572 16),Z4215,(R Z7670 u108 108),(R u16 Z572 16)⟩,⟨Z1413,Z5270,Z1413,Z1413⟩,⟨Z2198,Z6158,Z2198,Z2198⟩,⟨(R Z2997 u126 126),(R Z6856 u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4912,Z7810,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1554 29),Z5520,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6408,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3319,(R Z7111 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z1133,Z5024,Z1133,Z1133⟩,⟨Z1825,Z5668,Z1825,Z1825⟩,⟨(R u113 Z2558 113),Z6556,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3614,(R Z7325 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u16 (R u8 Z370 8) 16),Z3855,Z7584,(R u16 (R u8 Z370 8) 16)⟩,⟨Z1328,Z5182,Z1328,Z1328⟩,⟨Z2030,Z6006,Z2030,Z2030⟩,⟨Z2846,(R Z6799 u108 108),Z2846,Z2846⟩⟩,⟨⟨(R Z612 u80 80),Z4403,Z7701,(R Z612 u80 80)⟩,⟨(R u124 Z1449 124),Z5302,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2240 u108 108),(R Z6208 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3033 124),Z6887,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u84 84),Z4933,(R (R (R Z985 u67 67) u81 81) u84 84),(R (R (R Z985 u67 67) u81 81) u84 84)⟩,⟨(R u93 Z1592 93),Z5546,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2394 45),Z6440,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3413,Z7205,Z3413,Z3413⟩⟩,⟨⟨Z1169,Z5062,Z1169,Z1169⟩,⟨Z1844,Z5718,Z1844,Z1844⟩,⟨(R u113 Z2613 113),Z6606,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3654,(R Z7494 u108 108),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3672,Z7499,(R u66 (R u65 Z62 65) 66)⟩,⟨Z1175,Z5068,Z1175,Z1175⟩,⟨Z1851,Z5732,Z1851,Z1851⟩,⟨Z2626,Z6620,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z408 1),Z3868,(R Z7590 u108 108),(R u1 Z408 1)⟩,⟨Z1336,Z5209,Z1336,Z1336⟩,⟨(R u8 Z2045 8),Z6016,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2856,Z6806,Z2856,Z2856⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4447,Z7707,(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1460 u84 84),Z5422,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2249,Z6220,Z2249,Z2249⟩,⟨Z3051,Z6911,Z3051,Z3051⟩⟩,⟨⟨(R u20 Z992 20),Z4960,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u16 Z1623 16),Z5567,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2412 109),Z6458,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3430,Z7212,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3726,Z7517,(R u1 Z100 1)⟩,⟨Z1203,Z5104,Z1203,Z1203⟩,⟨Z1930,Z5774,Z1930,Z1930⟩,⟨Z2734,Z6666,Z2734,Z2734⟩⟩,⟨⟨(R u66 Z503 66),Z4055,Z7630,(R u66 Z503 66)⟩,⟨Z1368,Z5229,Z1368,Z1368⟩,⟨Z2083,Z6070,Z2083,Z2083⟩,⟨Z2879,Z6823,Z2879,Z2879⟩⟩,⟨⟨(R u16 Z729 16),Z4571,(R Z7741 u108 108),(R u16 Z729 16)⟩,⟨(R u93 Z1491 93),Z5455,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2303 45),Z6286,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u62 Z3176 62),Z6976,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u20 Z1008 20),Z4982,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1737 u2 2),Z5602,(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨(R u49 Z2496 49),Z6498,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3506,Z7233,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u8 Z263 8),Z3765,Z7543,(R u8 Z263 8)⟩,⟨(R u20 Z1219 20),Z5131,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1963,Z5856,Z1963,Z1963⟩,⟨(R Z2781 u126 126),Z6726,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4151,Z7654,(R (R Z560 u67 67) u73 73)⟩,⟨Z1396,Z5253,Z1396,Z1396⟩,⟨Z2162,Z6130,Z2162,Z2162⟩,⟨Z2942,(R Z6841 u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4691,Z7773,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5494,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2323 109),Z6380,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z6996,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z1111,Z5007,Z1111,Z1111⟩,⟨(R u103 Z1796 103),Z5638,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2531 49),Z6537,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3568,Z7259,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u8 Z359 8),Z3827,Z7570,(R u8 Z359 8)⟩,⟨(R u93 Z1293 93),Z5158,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2013 103),Z5986,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2827 103),Z6768,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 Z578 16),Z4239,Z7676,(R u16 Z578 16)⟩,⟨Z1419,Z5278,Z1419,Z1419⟩,⟨Z2212,Z6185,Z2212,Z2212⟩,⟨(R Z3020 u60 60),(R Z6864 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z927,Z4920,(R Z7823 u108 108),Z927⟩,⟨(R u29 Z1565 29),Z5528,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2356 109),Z6418,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3326,Z7128,Z3326,Z3326⟩⟩,⟨⟨Z1142,Z5041,Z1142,Z1142⟩,⟨Z1830,Z5689,Z1830,Z1830⟩,⟨(R u49 Z2578 49),(R Z6573 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3632,(R Z7355 u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3679,Z7504,(R u66 (R u65 Z66 65) 66)⟩,⟨Z1181,Z5089,Z1181,Z1181⟩,⟨Z1863,Z5738,Z1863,Z1863⟩,⟨(R Z2649 u60 60),(R Z6634 u108 108),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z475,Z3876,Z7602,Z475⟩,⟨Z1345,Z5213,Z1345,Z1345⟩,⟨(R u8 Z2049 8),Z6024,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2865 u64 64),Z6810,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4471,(R Z7713 u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1473 29),Z5432,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2257,Z6238,Z2257,Z2257⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6949,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u20 Z996 20),Z4966,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u128 Z1647 128),Z5573,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6466 u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3456,Z7217,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3733,Z7523,Z141⟩,⟨(R u20 (R u8 Z1207 8) 20),Z5110,(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨Z1937,Z5798,Z1937,Z1937⟩,⟨(R u62 Z2748 62),Z6680,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z512,Z4079,(R Z7636 u108 108),Z512⟩,⟨Z1380,Z5236,Z1380,Z1380⟩,⟨(R u109 Z2121 109),Z6078,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 Z2883 128),Z6827,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R Z771 u80 80),Z4599,(R Z7748 u108 108),(R Z771 u80 80)⟩,⟨(R u93 Z1495 93),Z5460,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2310 45),Z6356,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6982,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z1042,Z4990,Z1042,Z1042⟩,⟨(R u66 Z1753 66),Z5610,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u113 Z2508 113),(R Z6506 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3527,Z7240,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3793,(R Z7549 u108 108),(R u66 Z292 66)⟩,⟨Z1231,Z5138,Z1231,Z1231⟩,⟨Z1971,Z5954,Z1971,Z1971⟩,⟨(R Z2786 u126 126),Z6748,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z565,Z4167,(R Z7660 u108 108),Z565⟩,⟨Z1406,Z5259,Z1406,Z1406⟩,⟨(R Z2184 u108 108),(R Z6142 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u62 Z2965 62),Z6848,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4904,Z7782,(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1527 93),Z5502,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2328 109),Z6388,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R Z7017 u108 108),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨Z1118,Z5014,Z1118,Z1118⟩,⟨Z1818,Z5654,Z1818,Z1818⟩,⟨(R u113 Z2551 113),(R Z6542 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3575,Z7285,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3843,Z7576,(R u8 Z363 8)⟩,⟨Z1311,Z5164,Z1311,Z1311⟩,⟨(R u103 Z2022 103),Z5994,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2831,Z6774,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z583 16),Z4345,(R Z7690 u108 108),(R u16 Z583 16)⟩,⟨(R u20 Z1427 20),Z5284,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2231,Z6192,Z2231,Z2231⟩,⟨(R Z3024 u60 60),Z6869,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u20 Z941 20),Z4925,Z7844,(R u20 Z941 20)⟩,⟨(R u29 Z1569 29),Z5535,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2362 109),Z6426,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3333,(R Z7154 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z1146,Z5047,Z1146,Z1146⟩,⟨Z1834,Z5701,Z1834,Z1834⟩,⟨(R u49 Z2589 49),Z6580,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3639,Z7383,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3712,Z7508,(R u66 (R u65 Z70 65) 66)⟩,⟨Z1195,Z5093,Z1195,Z1195⟩,⟨(R Z1869 u108 108),Z5746,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u124 Z2668 124),(R Z6645 u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z485 u2 2),Z3880,Z7609,(R Z485 u2 2)⟩,⟨Z1352,Z5218,Z1352,Z1352⟩,⟨(R u103 Z2059 103),Z6050,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u128 Z2871 128),Z6814,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z696,Z4517,Z7723,Z696⟩,⟨(R (R u29 Z1483 29) u61 61),Z5438,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2266 u60 60),Z6264,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6953,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u20 Z1000 20),Z4970,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5587,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u16 Z2442 16),Z6474,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3463,Z7221,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3739,(R Z7532 u108 108),(R u20 Z161 20)⟩,⟨(R u8 Z1211 8),Z5118,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1945,Z5806,Z1945,Z1945⟩,⟨Z2757,Z6696,Z2757,Z2757⟩⟩,⟨⟨Z531,Z4099,Z7643,Z531⟩,⟨Z1384,Z5241,Z1384,Z1384⟩,⟨Z2151,Z6086,Z2151,Z2151⟩,⟨Z2889,(R Z6832 u108 108),Z2889,Z2889⟩⟩,⟨⟨Z776,Z4649,Z7754,Z776⟩,⟨(R u93 Z1499 93),Z5468,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),Z6364,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3229,Z6986,Z3229,Z3229⟩⟩,⟨⟨(R u93 Z1070 93),Z4996,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u66 Z1757 66),Z5618,(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6514,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3533,Z7244,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3811,Z7555,(R u8 Z308 8)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5143,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1975,Z5964,Z1975,Z1975⟩,⟨(R Z2810 u39 39),Z6753,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z569,Z4195,(R Z7667 u108 108),Z569⟩,⟨Z1410,Z5264,Z1410,Z1410⟩,⟨(R Z2188 u108 108),Z6150,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z2986 124),Z6852,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4909,(R Z7798 u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1532 93),Z5514,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6402,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u128 (R Z3314 u126 126) 128),Z7083,(R u128 (R Z3314 u126 126) 128),(R u128 (R Z3314 u126 126) 128)⟩⟩,⟨⟨Z1124,Z5020,Z1124,Z1124⟩,⟨Z1822,Z5662,Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z6550,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3595,(R Z7313 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u16 (R u8 Z367 8) 16),Z3850,(R Z7581 u108 108),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1322,Z5177,Z1322,Z1322⟩,⟨(R u103 Z2027 103),(R Z6001 u108 108),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2841,Z6796,Z2841,Z2841⟩⟩,⟨⟨Z594,Z4367,Z7695,Z594⟩,⟨(R u124 Z1443 124),Z5297,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2237 u108 108),Z6202,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3030 124),Z6875,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z980,Z4930,Z980,Z980⟩,⟨(R u93 Z1583 93),Z5541,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2383 45),Z6434,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3395,Z7202,Z3395,Z3395⟩⟩,⟨⟨Z1158,Z5059,Z1158,Z1158⟩,⟨Z1838,Z5712,Z1838,Z1838⟩,⟨(R u113 Z2603 113),Z6592,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3647,Z7491,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3719,Z7513,(R u1 Z90 1)⟩,⟨Z1199,Z5098,Z1199,Z1199⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5757,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2682 49),Z6658,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u66 Z499 66),Z3884,Z7618,(R u66 Z499 66)⟩,⟨Z1357,Z5224,Z1357,Z1357⟩,⟨Z2067,Z6058,Z2067,Z2067⟩,⟨(R u128 Z2875 128),Z6819,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R Z720 u80 80),Z4535,(R Z7734 u108 108),(R Z720 u80 80)⟩,⟨(R u93 Z1487 93),Z5447,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2298 45),Z6272,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6964 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u20 Z1004 20),Z4975,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1723,Z5597,Z1723,Z1723⟩,⟨(R u128 Z2475 128),Z6486,(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3496,Z7228,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z247,Z3760,(R Z7539 u108 108),Z247⟩,⟨(R u8 Z1215 8),Z5126,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1949,Z5838,Z1949,Z1949⟩,⟨Z2772,Z6720,Z2772,Z2772⟩⟩,⟨⟨Z545,Z4123,Z7647,Z545⟩,⟨Z1389,Z5247,Z1389,Z1389⟩,⟨Z2158,Z6114,Z2158,Z2158⟩,⟨(R u113 Z2928 113),Z6836,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z783 16),Z4659,Z7763,(R u16 Z783 16)⟩,⟨(R u29 Z1503 29),Z5477,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2319 109),Z6372,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3237 u61 61),Z6992,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z1101,Z5002,Z1101,Z1101⟩,⟨(R Z1787 u39 39),Z5632,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2525 49),Z6528,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3540,Z7249,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u16 (R u8 Z355 8) 16),Z3818,Z7564,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1254,Z5151,Z1254,Z1254⟩,⟨(R u103 Z2008 103),Z5978,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2819 103),Z6758,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z574,Z4219,(R Z7671 u108 108),Z574⟩,⟨Z1414,Z5271,Z1414,Z1414⟩,⟨Z2199,Z6170,Z2199,Z2199⟩,⟨Z2999,Z6857,Z2999,Z2999⟩⟩,⟨⟨Z883,Z4914,(R Z7818 u108 108),Z883⟩,⟨(R u29 Z1555 29),Z5521,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2336 45),Z6410,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3320,Z7112,Z3320,Z3320⟩⟩,⟨⟨Z1134,Z5025,Z1134,Z1134⟩,⟨Z1826,Z5671,Z1826,Z1826⟩,⟨Z2574,Z6562,Z2574,Z2574⟩,⟨Z3615,Z7326,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u16 (R u8 Z371 8) 16),Z3856,Z7585,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1329,Z5183,Z1329,Z1329⟩,⟨Z2041,Z6008,Z2041,Z2041⟩,⟨Z2847,Z6800,Z2847,Z2847⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4407,Z7702,(R (R Z613 u80 80) u108 108)⟩,⟨Z1451,Z5303,Z1451,Z1451⟩,⟨Z2243,Z6210,Z2243,Z2243⟩,⟨(R u124 Z3034 124),Z6896,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u84 84),Z4936,(R (R (R Z986 u67 67) u81 81) u84 84),(R (R (R Z986 u67 67) u81 81) u84 84)⟩,⟨(R u93 Z1593 93),Z5547,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2395 45),Z6450,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3417,Z7206,Z3417,Z3417⟩⟩,⟨⟨Z1170,Z5063,Z1170,Z1170⟩,⟨Z1845,Z5719,Z1845,Z1845⟩,⟨(R u113 Z2614 113),Z6608,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3656,Z7495,Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32807 ok32807)
