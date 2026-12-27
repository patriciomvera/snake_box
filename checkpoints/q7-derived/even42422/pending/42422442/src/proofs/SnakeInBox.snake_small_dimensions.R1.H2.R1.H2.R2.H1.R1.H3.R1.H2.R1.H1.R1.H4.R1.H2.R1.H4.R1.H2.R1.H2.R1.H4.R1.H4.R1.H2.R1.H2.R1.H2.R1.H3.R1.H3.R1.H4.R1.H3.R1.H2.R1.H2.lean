import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s21038 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95667980976156) (lf 57349) (lf 57349)) (node (lf 8707709976289488437388) (lf 1130511270421233712) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430150857) (lf 1071953475720052784) (lf 14430150857) (lf 14430150857)) (lf 3473717)) (node (node (lf 13490004101) (lf 116560447045686) (lf 13490004101) (lf 13490004101)) (node (lf 11437512784544503480342) (lf 675614718815289352) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 15101313244) (lf 3375473)) (node (node (lf 117108525670547) (lf 9371954894725486215220) (lf 117108525670547) (lf 117108525670547)) (node (lf 17114325175) (lf 738668409583337486) (lf 17114325175) (lf 17114325175)) (lf 1080994218401956012) (lf 13087719478)) (node (node (lf 1400995) (lf 137998105378828) (lf 1400995) (lf 1400995)) (node (lf 59928820162573) (lf 747687706687225892) (lf 59928820162573) (lf 59928820162573)) (lf 70927023792239) (lf 954875284275494988))) (node (node (node (lf 1335435) (lf 8264925057125391384604) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651726) (lf 107762542051396) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 761931) (lf 107760730423364) (lf 761931) (lf 761931)) (lf 3547567)) (node (node (lf 10537246853) (lf 139651399532616) (lf 10537246853) (lf 10537246853)) (node (lf 499739) (lf 747672312719130632) (lf 499739) (lf 499739)) (lf 1925283) (lf 3375485)) (node (node (lf 10256777027746147745798) (lf 9371954905720602493000) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1613893) (lf 747678908983590932) (lf 1613893) (lf 1613893)) (lf 17114718439) (lf 14362894422)) (node (node (lf 1035923583015338118) (lf 137998642053140) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062970472097464460) (lf 882795695508586532) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 8657969249) (lf 85772107743256))) (node (node (node (lf 13221568645) (lf 98967589650476) (lf 13221568645) (lf 13221568645)) (node (lf 12953460911) (lf 129752774836304) (lf 12953460911) (lf 12953460911)) (node (lf 2056403) (lf 129750291873900) (lf 2056403) (lf 2056403)) (lf 3490125)) (node (node (lf 11745222795) (lf 7527055302971760164908) (lf 11745222795) (lf 11745222795)) (node (lf 1400987) (lf 1062924286098538504) (lf 1400987) (lf 1400987)) (lf 7986815079) (lf 13087473688)) (node (node (lf 10268893333) (lf 792718755695558664) (lf 10268893333) (lf 10268893333)) (node (lf 12027736542807803314182) (lf 1062930884510711828) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 70926084153393) (lf 1080971124496269356)) (node (node (lf 3020251147) (lf 747687708499165220) (lf 3020251147) (lf 3020251147)) (node (lf 1513271052884082760) (lf 90167873175588) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 3211529) (lf 112160387203096))) (node (node (node (lf 9597689991) (lf 117659421818926) (lf 9597689991) (lf 9597689991)) (node (lf 64324987297813) (lf 138004547944556) (lf 64324987297813) (lf 64324987297813)) (lf 15101305037) (lf 3490139)) (node (node (lf 1543675923) (lf 9372026947921477763116) (lf 1543675923) (lf 1543675923)) (node (lf 12953559213) (lf 738667310071709708) (lf 12953559213) (lf 12953559213)) (lf 1941613) (lf 864780749122306076)) (node (node (lf 846763051944411276) (lf 137997837058056) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57729259970569) (lf 882787997316579350) (lf 57729259970569) (lf 57729259970569)) (lf 7852433461) (lf 954863187500105782)) (node (node (lf 97318390292645) (lf 882796796832153638) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308438262509764628) (lf 1062940778772955174) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3375389) (lf 9371756720948718764056)))) (node (node (node (node (lf 90119) (lf 109961632350236) (lf 90119) (lf 90119)) (node (lf 61026049777679) (lf 138000521101360) (lf 61026049777679) (lf 61026049777679)) (node (lf 1843415) (lf 96765614030896) (lf 1843415) (lf 1843415)) (lf 3424567)) (node (node (lf 1138699) (lf 109964048269376) (lf 1138699) (lf 1138699)) (node (lf 855784546461073558) (lf 7231862342004387381256) (lf 855784546461073558) (lf 855784546461073558)) (lf 942115) (lf 3178869)) (node (node (lf 99516339626117) (lf 9371846814931498893376) (lf 99516339626117) (lf 99516339626117)) (node (lf 11806492703664705601584) (lf 1062927584633421838) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 62129856929839) (lf 13087801408)) (node (node (lf 99517413499013) (lf 698140415144149006) (lf 99517413499013) (lf 99517413499013)) (node (lf 100344237589254090412032012) (lf 792723701350400036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 14093889002892771967038) (lf 1080976073842098252))) (node (node (node (lf 7158066364012550996100) (lf 9371756723147742019612) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416622125) (lf 1062957274601717828) (lf 35737416622125) (lf 35737416622125)) (node (lf 778267) (lf 1062958371630317638) (lf 778267) (lf 778267)) (lf 3293509)) (node (node (lf 13758603405) (lf 131955086458956) (lf 13758603405) (lf 13758603405)) (node (lf 352283) (lf 792708308187611144) (lf 352283) (lf 352283)) (lf 1876069) (lf 3473789)) (node (node (lf 819738705199775878) (lf 8855446073854818779212) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 97926681115941660810297348) (lf 792714906867990548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129856946281) (lf 16107462768)) (node (node (lf 2617548809) (lf 1130533258775068692) (lf 2617548809) (lf 2617548809)) (node (lf 130856783528134) (lf 8781541981979301953572) (lf 130856783528134) (lf 130856783528134)) (lf 3162371) (lf 6715317487938654404632))) (node (node (node (lf 13221666949) (lf 112161729380396) (lf 13221666949) (lf 13221666949)) (node (lf 132504104607917) (lf 16845291600) (lf 132504104607917) (lf 132504104607917)) (lf 9224371956932425629850) (lf 3375445)) (node (node (lf 1433743) (lf 7084360466799689891884) (lf 1433743) (lf 1433743)) (node (lf 1548349) (lf 74774576168968) (lf 1548349) (lf 1548349)) (lf 7449927751) (lf 819738699561877528)) (node (node (lf 10268876937) (lf 1130511267736879112) (lf 10268876937) (lf 10268876937)) (node (lf 15503909063) (lf 7305649325995941199894) (lf 15503909063) (lf 15503909063)) (lf 111225898279995991730552880) (lf 1080959579020197934)) (node (node (lf 11745452171) (lf 891802896575283236) (lf 11745452171) (lf 11745452171)) (node (lf 5839167571) (lf 1062939680603734052) (lf 5839167571) (lf 5839167571)) (lf 3195149) (lf 131951596797976))) (node (node (node (lf 10134610055) (lf 100067638165556) (lf 10134610055) (lf 10134610055)) (node (lf 11363716799950764670996) (lf 7231790284410349322248) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 14832738461) (lf 3490145)) (node (node (lf 14161207443) (lf 7527172397661583638574) (lf 14161207443) (lf 14161207443)) (node (lf 12684992669) (lf 747674512547692556) (lf 12684992669) (lf 12684992669)) (lf 7315497005) (lf 1008895937198424092)) (node (node (lf 8117414155484147122316) (lf 698140415009931276) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13490512009) (lf 82470352060438) (lf 13490512009) (lf 13490512009)) (lf 13798732086116386390070) (lf 900825489529700416)) (node (node (lf 97318390243469) (lf 137999850012710) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330671253) (lf 91268055892006) (lf 121510330671253) (lf 121510330671253)) (lf 3178785) (lf 8855301930079440338968)))) (node (node (node (node (lf 1106053) (lf 123155772080156) (lf 1106053) (lf 1106053)) (node (lf 97318524477583) (lf 1130533260654116912) (lf 97318524477583) (lf 97318524477583)) (node (lf 1843413) (lf 1071953476928258096) (lf 1843413) (lf 1843413)) (lf 3473723)) (node (node (lf 42334217805837) (lf 123158187999296) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499289) (lf 8707601867903835865096) (lf 1499289) (lf 1499289)) (lf 1990885) (lf 3162487)) (node (node (lf 7822122132367603810436) (lf 8265096213702441074752) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 565315) (lf 675621316556144660) (lf 565315) (lf 565315)) (lf 132507192090799) (lf 13423370312)) (node (node (lf 1026919682161262724) (lf 137998239399950) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344827939109294114897932) (lf 792723702289924132) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 140204511576254) (lf 1144030864524427348))) (node (node (node (lf 4630585349) (lf 8855301932278463594524) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446959) (lf 138001863589956) (lf 62126769446959) (lf 62126769446959)) (node (lf 1810643) (lf 1071986461069115472) (lf 1810643) (lf 1810643)) (lf 3227975)) (node (node (lf 112711552966797) (lf 131955623329876) (lf 112711552966797) (lf 112711552966797)) (node (lf 1548459) (lf 882780299124572168) (lf 1548459) (lf 1548459)) (lf 7315693637) (lf 3383707)) (node (node (lf 963870386017198214) (lf 698134917183275016) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8412670172896167502018) (lf 8707745989688981749780) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 62129856913489) (lf 17046683715)) (node (node (lf 7046750217) (lf 792718756635082774) (lf 7046750217) (lf 7046750217)) (node (lf 130856783495310) (lf 1062939679261327396) (lf 130856783495310) (lf 130856783495310)) (lf 3227907) (lf 8855139800492854706200))) (node (node (node (lf 2617319431) (lf 131952938975276) (lf 2617319431) (lf 2617319431)) (node (lf 3691421747) (lf 130852286480488) (lf 3691421747) (lf 3691421747)) (lf 794717) (lf 3539285)) (node (node (lf 11879440521) (lf 9371810775139363586092) (lf 11879440521) (lf 11879440521)) (node (lf 532541) (lf 1062924287440945160) (lf 532541) (lf 532541)) (lf 16040911015) (lf 963853888912908312)) (node (node (lf 237595) (lf 137997836746760) (lf 237595) (lf 237595)) (node (lf 44535120453701) (lf 738672810851074070) (lf 44535120453701) (lf 44535120453701)) (lf 132507124990128) (lf 900818892459933748)) (node (node (lf 59926672416805) (lf 1062939682415673380) (lf 59926672416805) (lf 59926672416805)) (node (lf 16309215443) (lf 792724800862027814) (lf 16309215443) (lf 16309215443)) (lf 3244303) (lf 7527046284777389129752))) (node (node (node (lf 13355901063) (lf 116560312827956) (lf 13355901063) (lf 13355901063)) (node (lf 12148056213) (lf 8707529810309797806088) (lf 12148056213) (lf 12148056213)) (lf 1843423) (lf 3342691)) (node (node (lf 29139004497941) (lf 9371954891426951331886) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523358271) (lf 76974404730892) (lf 8523358271) (lf 8523358271)) (lf 130307900154029) (lf 13087637548)) (node (node (lf 6510092313) (lf 792718755963994124) (lf 6510092313) (lf 6510092313)) (node (lf 13758980235) (lf 1062931984022339606) (lf 13758980235) (lf 13758980235)) (lf 2056427) (lf 1080969474624847936)) (node (node (lf 130304812884133) (lf 1130533259983028262) (lf 130304812884133) (lf 130304812884133)) (node (lf 12618104422856248672326) (lf 7305793455477668479024) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3391789) (lf 9371846792941266337816)))) (node (node (node (node (lf 1138823) (lf 7527046286976412385308) (lf 1138823) (lf 1138823)) (node (lf 131403384938639) (lf 96765613572123) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843353) (lf 1062957271447371844) (lf 1843353) (lf 1843353)) (lf 3408193)) (node (node (lf 10537246859) (lf 116561655005256) (lf 10537246859) (lf 10537246859)) (node (lf 1581209) (lf 738665114269679624) (lf 1581209) (lf 1581209)) (lf 1990887) (lf 3342711)) (node (node (lf 7822230220957885309060) (lf 8855446067257749012544) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1614019) (lf 738671708118220820) (lf 1614019) (lf 1614019)) (lf 17114734831) (lf 14228414548)) (node (node (lf 88859811120685952352403462) (lf 747682760227078164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306960629901) (lf 882795693897973796) (lf 130306960629901) (lf 130306960629901)) (lf 8658083937) (lf 1144037461594194016))) (node (node (node (lf 4630814725) (lf 8855392004271011168284) (lf 4630814725) (lf 4630814725)) (node (lf 7583834161) (lf 1130534361642156102) (lf 7583834161) (lf 7583834161)) (node (lf 1827019) (lf 1071986461069115496) (lf 1827019) (lf 1827019)) (lf 3375437)) (node (node (lf 148435076464646) (lf 139652339056726) (lf 148435076464646) (lf 148435076464646)) (node (lf 1564843) (lf 882780302345797640) (lf 1564843) (lf 1564843)) (lf 15906676901) (lf 3539327)) (node (node (lf 1677910025) (lf 698139315229851656) (lf 1677910025) (lf 1677910025)) (node (lf 8412670172895966150788) (lf 1062930883168305172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 62129722695729) (lf 918828892922937388)) (node (node (lf 7046832137) (lf 137998776270870) (lf 7046832137) (lf 7046832137)) (node (lf 62128917192781) (lf 90168544067620) (lf 62128917192781) (lf 62128917192781)) (lf 3482023) (lf 98966247473176))) (node (node (node (lf 4764852231) (lf 105564793733166) (lf 4764852231) (lf 4764852231)) (node (lf 16308953267) (lf 16845373544) (lf 16308953267) (lf 16308953267)) (lf 6241820701) (lf 3490135)) (node (node (lf 11812323468) (lf 9371864818334892130348) (lf 11812323468) (lf 11812323468)) (node (lf 4094009373) (lf 6125057699778824273932) (lf 4094009373) (lf 4094009373)) (lf 7449976939) (lf 10469531676)) (node (node (lf 1286173) (lf 1130533257969762312) (lf 1286173) (lf 1286173)) (node (lf 44535120453641) (lf 8707655918795945803798) (lf 44535120453641) (lf 44535120453641)) (lf 7986896947) (lf 1008905283517022260)) (node (node (lf 90673421238059478307651620) (lf 137999716188196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 64327135043605) (lf 882796794214907942) (lf 64327135043605) (lf 64327135043605)) (lf 3211543) (lf 7379481339386699038744))) (node (node (node (lf 9740205143286557491204) (lf 139650057355316) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11437260579116744491030) (lf 7305586267904576503816) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 2089183) (lf 3309929)) (node (node (lf 46732801187861) (lf 7822338320538517733428) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575607) (lf 6125057700878335901710) (lf 12953575607) (lf 12953575607)) (lf 130307497500845) (lf 12080144436)) (node (node (lf 352291) (lf 1130512367516958732) (lf 352291) (lf 352291)) (node (lf 44535388921869) (lf 747687703466000420) (lf 44535388921869) (lf 44535388921869)) (lf 1711438234930348092) (lf 918844288233209928)) (node (node (lf 8707709976289488486564) (lf 91268055351323) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134423) (lf 891809490222497840) (lf 14430134423) (lf 14430134423)) (lf 3457327) (lf 8855401009271242670104))))) (node (node (node (node (node (lf 90117) (lf 98966515908636) (lf 90117) (lf 90117)) (node (lf 1433647) (lf 891809493645049904) (lf 1433647) (lf 1433647)) (node (lf 1761493) (lf 96765613834288) (lf 1761493) (lf 1761493)) (lf 3506485)) (node (node (lf 110511187370117) (lf 123157516910646) (lf 110511187370117) (lf 110511187370117)) (node (lf 12282388647) (lf 675614719486377992) (lf 12282388647) (lf 12282388647)) (lf 843877) (lf 3408241)) (node (node (lf 86321931657349) (lf 8265006136212335362102) (lf 86321931657349) (lf 86321931657349)) (node (lf 17114325167) (lf 738668411193950222) (lf 17114325167) (lf 17114325167)) (lf 1067481769849749676) (lf 12885426211)) (node (node (lf 1466531) (lf 1062934733606715404) (lf 1466531) (lf 1466531)) (node (lf 59929625468997) (lf 7231916400593078714404) (lf 59929625468997) (lf 59929625468997)) (lf 69826975227999) (lf 1008918477656555596))) (node (node (node (lf 1597579) (lf 8855220867485170778140) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715618958) (lf 138001863278660) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 761883) (lf 108858631127110) (lf 761883) (lf 761883)) (lf 3178821)) (node (node (lf 11610988677) (lf 116561923440716) (lf 11610988677) (lf 11610988677)) (node (lf 516147) (lf 747672313524437000) (lf 516147) (lf 516147)) (lf 1990851) (lf 3391869)) (node (node (lf 84023517546404981246148614) (lf 8265096220299510841420) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 46734412161093) (lf 747678909788897300) (lf 46734412161093) (lf 46734412161093)) (lf 17114718383) (lf 15033720928)) (node (node (lf 1035927981061849222) (lf 85222084116500) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854107422429315212) (lf 891802891542118436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8657969217) (lf 6346382606463792283672))) (node (node (node (lf 11074117765) (lf 100067101294636) (lf 11074117765) (lf 11074117765)) (node (lf 132504104607919) (lf 138004547862608) (lf 132504104607919) (lf 132504104607919)) (lf 1728667) (lf 3178833)) (node (node (lf 1171595) (lf 8264925065921484406828) (lf 1171595) (lf 1171595)) (node (lf 2056363) (lf 74774575972360) (lf 2056363) (lf 2056363)) (lf 7047274567) (lf 774708756306296856)) (node (node (lf 10268893321) (lf 1130500272620437512) (lf 10268893321) (lf 10268893321)) (node (lf 98531217821732469624815622) (lf 6125057705276382412822) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129454063665) (lf 810743601377476654)) (node (node (lf 7181017131) (lf 792723697592205339) (lf 7181017131) (lf 7181017131)) (node (lf 1513271053890756684) (lf 90168544264228) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 3260681) (lf 116558433779736))) (node (node (node (lf 10134560903) (lf 123156980039726) (lf 10134560903) (lf 10134560903)) (node (lf 11363464594523139899412) (lf 6051198663690790535176) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15101304989) (lf 3318163)) (node (node (lf 10134659219) (lf 8264952088618760306734) (lf 10134659219) (lf 10134659219)) (node (lf 12953559197) (lf 738667311682322444) (lf 12953559197) (lf 12953559197)) (lf 7584194637) (lf 918841536836894748)) (node (node (lf 990878240020267148) (lf 85221279006728) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729796874249) (lf 8707745990788493377558) (lf 57729796874249) (lf 57729796874249)) (lf 13724904574675183108148) (lf 1008906383028650038)) (node (node (lf 130304007577771) (lf 1130511269750145062) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916741) (lf 91268055695398) (lf 14295916741) (lf 14295916741)) (lf 3440925) (lf 7822284261949826400280)))) (node (node (node (node (lf 286727) (lf 112160655638556) (lf 286727) (lf 286727)) (node (lf 91277957943850287122169894) (lf 96767425970224) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101255833) (lf 8781713125362212110384) (lf 15101255833) (lf 15101255833)) (lf 3359035)) (node (node (lf 1006739467) (lf 112163071557696) (lf 1006739467) (lf 1006739467)) (node (lf 12953510069) (lf 7305649318299359805448) (lf 12953510069) (lf 12953510069)) (lf 106994141370981130044981282) (lf 3195253)) (node (node (lf 117108525670533) (lf 7896125303430559924288) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953575601) (lf 1062927585304739854) (lf 12953575601) (lf 12953575601)) (lf 62129856897071) (lf 13422362659)) (node (node (lf 810742502000967812) (lf 1130494775464869902) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 100344827885064449117683724) (lf 8707655926492527198244) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 14093884494345342271550) (lf 963886879429279828))) (node (node (node (lf 1089541) (lf 7379562406379015110684) (lf 1089541) (lf 1089541)) (node (lf 62125695688749) (lf 1130533261996294212) (lf 62125695688749) (lf 62125695688749)) (node (lf 680011) (lf 129749620686928) (lf 680011) (lf 680011)) (lf 3342661)) (node (node (lf 13758734477) (lf 139651667968076) (lf 13758734477) (lf 13758734477)) (node (lf 11584834534455200006170) (lf 8707655911099364409352) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 7315726437) (lf 3506557)) (node (node (lf 963853893275631750) (lf 9372026965513663807564) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 117111747322053) (lf 7305793440084505690132) (lf 117111747322053) (lf 117111747322053)) (lf 62129856946257) (lf 16107044931)) (node (node (lf 7046750245) (lf 1071941933398343700) (lf 7046750245) (lf 7046750245)) (node (lf 122059348295822) (lf 891802894092255268) (lf 122059348295822) (lf 122059348295822)) (lf 3187075) (lf 7084252369413516525592))) (node (node (node (lf 13221798021) (lf 116559775957036) (lf 13221798021) (lf 13221798021)) (node (lf 16174686381) (lf 16845373520) (lf 16174686381) (lf 16174686381)) (lf 1810525) (lf 3391829)) (node (node (lf 11745222795) (lf 7527082324569524437036) (lf 11745222795) (lf 11745222795)) (node (lf 4362575925) (lf 74775381475336) (lf 4362575925) (lf 4362575925)) (lf 7986798663) (lf 900809545872900120)) (node (node (lf 10268876937) (lf 891787497707888648) (lf 10268876937) (lf 10268876937)) (node (lf 14430036103) (lf 738672807629848598) (lf 14430036103) (lf 14430036103)) (lf 132507192107185) (lf 1144009973803499566)) (node (node (lf 8633859947400709554314) (lf 1130512369127571492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430150867) (lf 90168544362532) (lf 14430150867) (lf 14430150867)) (lf 3244301) (lf 139648178307096))) (node (node (node (lf 11208351879) (lf 105565196386356) (lf 11208351879) (lf 11208351879)) (node (lf 12148170917) (lf 7305577260705321746440) (lf 12148170917) (lf 12148170917)) (lf 6510338135) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 8855392014166615818286) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 792710505600253964) (lf 1564735) (lf 1564735)) (lf 110016382146554406048989228) (lf 1080953531236483100)) (node (node (lf 4362313753) (lf 738675560435449868) (lf 4362313753) (lf 4362313753)) (node (lf 13490495625) (lf 1062931982679932950) (lf 13490495625) (lf 13490495625)) (lf 13798700558169410289718) (lf 918839888039215168)) (node (node (lf 130304007577765) (lf 91269867831334) (lf 130304007577765) (lf 130304007577765)) (node (lf 990909030104334484) (lf 1062940779310055462) (lf 990909030104334484) (lf 990909030104334484)) (lf 3227943) (lf 9371810764144247308312)))) (node (node (node (node (lf 1204357) (lf 131951865233436) (lf 1204357) (lf 1204357)) (node (lf 131403519221927) (lf 96767426068528) (lf 131403519221927) (lf 131403519221927)) (node (lf 1745097) (lf 891820483728162884) (lf 1745097) (lf 1745097)) (lf 3506491)) (node (node (lf 9887652997285959254020) (lf 131954281152576) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12953493657) (lf 8781388844198808289288) (lf 12953493657) (lf 12953493657)) (lf 1876163) (lf 3211639)) (node (node (lf 7822230220957885309074) (lf 9371900858127027437632) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 581699) (lf 6125057704176870785044) (lf 581699) (lf 581699)) (lf 140203907735783) (lf 13691543628)) (node (node (lf 8412526040113556504708) (lf 1062934733740933134) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713566560397) (lf 792723702961012772) (lf 112713566560397) (lf 112713566560397)) (lf 1148555359906676926) (lf 1080981569252753494))) (node (node (node (lf 1409392645) (lf 7822338307344378200092) (lf 1409392645) (lf 1409392645)) (node (lf 4362477613) (lf 138001997496390) (lf 4362477613) (lf 4362477613)) (node (lf 1810635) (lf 129750291808336) (lf 1810635) (lf 1810635)) (lf 3260743)) (node (node (lf 7527046286980775231620) (lf 139652204838996) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1548443) (lf 882780300735184904) (lf 1548443) (lf 1548443)) (lf 7852564549) (lf 3408255)) (node (node (lf 1253401) (lf 1130480481410842632) (lf 1253401) (lf 1253401)) (node (lf 7822338331541218279556) (lf 891794095449096212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 62129856913457) (lf 17047249022)) (node (node (lf 3288637449) (lf 882790749182656534) (lf 3288637449) (lf 3288637449)) (node (lf 1071978770662473870) (lf 1071946878650286116) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 3318163) (lf 9371648634557661675544))) (node (node (node (lf 4764803079) (lf 139649520484396) (lf 4764803079) (lf 4764803079)) (node (lf 12282405043) (lf 138004682096744) (lf 12282405043) (lf 12282405043)) (lf 6510321693) (lf 3359063)) (node (node (lf 11879424137) (lf 7822338316140471222316) (lf 11879424137) (lf 11879424137)) (node (lf 4094074925) (lf 6051171644292049518604) (lf 4094074925) (lf 4094074925)) (lf 15503777959) (lf 1008895936929988632)) (node (node (lf 1286299) (lf 85221278810120) (lf 1286299) (lf 1286299)) (node (lf 57729259987013) (lf 6494001593950499291158) (lf 57729259987013) (lf 57729259987013)) (lf 16175186096) (lf 918833290969448500)) (node (node (lf 59926672416781) (lf 1071946881670430756) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 8707655927592038826022) (lf 14430134419) (lf 14430134419)) (lf 3260687) (lf 8855211858086892765208))) (node (node (node (lf 13356032135) (lf 117659824472116) (lf 13356032135) (lf 13356032135)) (node (lf 846776247694688404) (lf 666607519426314248) (lf 846776247694688404) (lf 846776247694688404)) (lf 17114603743) (lf 3178857)) (node (node (lf 46731190542357) (lf 7822284277342989189172) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228309039) (lf 1062926485793112076) (lf 4228309039) (lf 4228309039)) (lf 132507057823949) (lf 11678277678)) (node (node (lf 158336117080088) (lf 1130500272888872972) (lf 158336117080088) (lf 158336117080088)) (node (lf 1663115) (lf 6494001601647080685604) (lf 1663115) (lf 1663115)) (lf 8658002029) (lf 1144019869408149568)) (node (node (lf 130303739076749) (lf 1071947981182058534) (lf 130303739076749) (lf 130303739076749)) (node (lf 12617996332616565440534) (lf 882802289357127728) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3457325) (lf 8855355973274968883224)))) (node (node (node (node (lf 1204359) (lf 8264916049926136627228) (lf 1204359) (lf 1204359)) (node (lf 7010555477762724118670) (lf 138000521494576) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1646745) (lf 107760730112068) (lf 1646745) (lf 1646745)) (lf 3473729)) (node (node (lf 11610988683) (lf 117661166649416) (lf 11610988683) (lf 11610988683)) (node (lf 105565331554456) (lf 6494001586253917896712) (lf 105565331554456) (lf 105565331554456)) (lf 1892547) (lf 3449251)) (node (node (lf 47830433718291) (lf 9371954901322555981888) (lf 47830433718291) (lf 47830433718291)) (node (lf 1630403) (lf 738671709728833556) (lf 1630403) (lf 1630403)) (lf 140203907735727) (lf 14227767363)) (node (node (lf 127005875364007) (lf 792718756500865044) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062970472097464516) (lf 8781532974780047196196) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 8658083905) (lf 1144037463741677664))) (node (node (node (lf 9463472261) (lf 8855401011470265925660) (lf 9463472261) (lf 9463472261)) (node (lf 106114751783085) (lf 138001997889606) (lf 106114751783085) (lf 106114751783085)) (node (lf 2056415) (lf 129750291808360) (lf 2056415) (lf 2056415)) (lf 3391821)) (node (node (lf 1215997189164187654) (lf 131956428636256) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1564827) (lf 891787498379329544) (lf 1564827) (lf 1564827)) (lf 15369543845) (lf 734172511369134104)) (node (node (lf 1677893641) (lf 738675560167014408) (lf 1677893641) (lf 1677893641)) (node (lf 1630279) (lf 1062930883168501780) (lf 1630279) (lf 1630279)) (lf 70926084186193) (lf 918841537910636588)) (node (node (lf 1333091880531165192) (lf 85222218334230) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 62128917192777) (lf 1062939679261524004) (lf 62128917192777) (lf 62128917192777)) (lf 3514795) (lf 100065759117336))) (node (node (node (lf 2617434119) (lf 109962840309806) (lf 2617434119) (lf 2617434119)) (node (lf 8929043885775664726162) (lf 1071986461069115419) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 761933) (lf 3359067)) (node (node (lf 11812323464) (lf 8265096202707324796972) (lf 11812323464) (lf 11812323464)) (node (lf 499757) (lf 6493992581253686394892) (lf 499757) (lf 499757)) (lf 16040960235) (lf 13087506460)) (node (node (lf 1946329101) (lf 1130534357481406472) (lf 1946329101) (lf 1946329101)) (node (lf 57729259986953) (lf 792716006379618326) (lf 57729259986953) (lf 57729259986953)) (lf 137455262646450) (lf 1008905279020490804)) (node (node (lf 90673421184014633310388236) (lf 792724797103849499) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12544308438262509879364) (lf 882796795020214310) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3277079) (lf 7527055291976643887128))) (node (node (node (lf 10268778631) (lf 105565330604086) (lf 10268778631) (lf 10268778631)) (node (lf 11437512784544503578662) (lf 675614716265152520) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1843297) (lf 3195245)) (node (node (lf 86321931657363) (lf 8265060178308352278580) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953575599) (lf 6493992582353198022670) (lf 12953575599) (lf 12953575599)) (lf 1080994218402152652) (lf 13087703092)) (node (node (lf 417827) (lf 85221547048972) (lf 417827) (lf 417827)) (node (lf 59928551710789) (lf 747687705076613156) (lf 59928551710789) (lf 59928551710789)) (lf 1711438234393477180) (lf 954873083104755784)) (node (node (lf 8707655931444491223180) (lf 137999850405926) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14967038151) (lf 891809491833110576) (lf 14967038151) (lf 14967038151)) (lf 3375413) (lf 9371954879332323426328))))) (node (node (node (node (node (lf 155653) (lf 100066027552796) (lf 155653) (lf 155653)) (node (lf 26941189316623) (lf 1130512369932877872) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150809) (lf 1062946276331290672) (lf 14430150809) (lf 14430150809)) (lf 3522869)) (node (node (lf 13490135177) (lf 131953610063926) (lf 13490135177) (lf 13490135177)) (node (lf 12819292327) (lf 6125057697579801018376) (lf 12819292327) (lf 12819292327)) (lf 876611) (lf 3457393)) (node (node (lf 99516339658901) (lf 9371954895824997842998) (lf 99516339658901) (lf 99516339658901)) (node (lf 1581121) (lf 738668412133474318) (lf 1581121) (lf 1581121)) (lf 1080994217999302828) (lf 12886237248)) (node (node (lf 1351717) (lf 1130533258238197772) (lf 1351717) (lf 1351717)) (node (lf 59928551661581) (lf 7305703376888051138596) (lf 59928551661581) (lf 59928551661581)) (lf 69826975227967) (lf 1008918473160097859))) (node (node (node (lf 1335443) (lf 7084360458003596869660) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 107762542248004) (lf 1450033) (lf 1450033)) (node (lf 778323) (lf 1062958370958999622) (lf 778323) (lf 778323)) (lf 3195205)) (node (node (lf 13758472325) (lf 117661435084876) (lf 13758472325) (lf 13758472325)) (node (lf 516139) (lf 7231916385199915925512) (lf 516139) (lf 516139)) (lf 1990819) (lf 3416479)) (node (node (lf 10256777044238822162438) (lf 9371900864724097204300) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 55531042086981) (lf 792714905257377812) (lf 55531042086981) (lf 55531042086981)) (lf 9372026984762366017710) (lf 15033172035)) (node (node (lf 8486322024707295297670) (lf 137998642249748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970472097415308) (lf 891802893152731172) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8657838145) (lf 6420169582758764707864))) (node (node (node (lf 13221601413) (lf 105564659515436) (lf 13221601413) (lf 13221601413)) (node (lf 16174686383) (lf 138004682096720) (lf 16174686383) (lf 16174686383)) (lf 2056395) (lf 3211601)) (node (node (lf 11745222791) (lf 8855220876281263800364) (lf 11745222791) (lf 11745222791)) (node (lf 2056347) (lf 74775381278728) (lf 2056347) (lf 2056347)) (lf 7047274535) (lf 810737553325326360)) (node (node (lf 10268893321) (lf 882780298318929928) (lf 10268893321) (lf 10268893321)) (node (lf 12027736550504384708614) (lf 6493992586751244533782) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 111225898279995991999184944) (lf 819750800632234030)) (node (node (lf 11745468587) (lf 792723704772952100) (lf 11745468587) (lf 11745468587)) (node (lf 1513271053890756680) (lf 1062939679798427684) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 3326217) (lf 117657945423896))) (node (node (node (lf 11208302727) (lf 131953073193006) (lf 11208302727) (lf 11208302727)) (node (lf 11363716799950764785700) (lf 6124985639985762959368) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 14832804045) (lf 3375457)) (node (node (lf 12013707411) (lf 8264961095818015064110) (lf 12013707411) (lf 12013707411)) (node (lf 12685058221) (lf 738667312621846540) (lf 12685058221) (lf 12685058221)) (lf 7584194605) (lf 954852741669879836)) (node (node (lf 990895282651873428) (lf 137997837139976) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13490512069) (lf 891795194960723990) (lf 13490512069) (lf 13490512069)) (lf 69826975031351) (lf 1080963977066709046)) (node (node (lf 130303739125925) (lf 1130512369261789222) (lf 130303739125925) (lf 130303739125925)) (node (lf 117112149942421) (lf 1062940778773151782) (lf 117112149942421) (lf 117112149942421)) (lf 3490077) (lf 7896071238244798824472)))) (node (node (node (node (lf 155659) (lf 116558702215196) (lf 155659) (lf 155659)) (node (lf 97318524510375) (lf 138000521297968) (lf 97318524510375) (lf 97318524510375)) (node (lf 1761481) (lf 1062946277002412080) (lf 1761481) (lf 1761481)) (lf 3391803)) (node (node (lf 7453250302387237781643) (lf 116561118134336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499317) (lf 738665111048454152) (lf 1499317) (lf 1499317)) (lf 1892581) (lf 3228021)) (node (node (lf 117110136348821) (lf 8265060184905422045248) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953559217) (lf 6051207677487115059220) (lf 12953559217) (lf 12953559217)) (lf 69826572574767) (lf 13423108168)) (node (node (lf 1026919682631049378) (lf 1130511268139532302) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 100344827939109294114947084) (lf 8781442902787499622436) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 140204511707358) (lf 1008922871206674499))) (node (node (node (lf 872488965) (lf 7527136358968959959068) (lf 872488965) (lf 872488965)) (node (lf 4362477615) (lf 1071964473856475204) (lf 4362477615) (lf 4362477615)) (node (lf 12765570287955020955674) (lf 130849266532432) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3162439)) (node (node (lf 95118293049477) (lf 117661971955796) (lf 95118293049477) (lf 95118293049477)) (node (lf 1564861) (lf 792708309798223880) (lf 1564861) (lf 1564861)) (lf 7852597349) (lf 3539325)) (node (node (lf 963870386017198226) (lf 9372026976508780085344) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 112713432342661) (lf 882786896194338836) (lf 112713432342661) (lf 112713432342661)) (lf 62129856946225) (lf 16107724912)) (node (node (lf 3288653833) (lf 738675561106538518) (lf 3288653833) (lf 3288653833)) (node (lf 130855441318030) (lf 891802894763343908) (lf 130855441318030) (lf 130855441318030)) (lf 3195139) (lf 7379400274593406222360))) (node (node (node (lf 1006706695) (lf 117659287601196) (lf 1006706695) (lf 1006706695)) (node (lf 16174817457) (lf 129752774836328) (lf 16174817457) (lf 16174817457)) (lf 6510321749) (lf 3424597)) (node (node (lf 9597722761) (lf 8264952087519248678956) (lf 9597722761) (lf 9597722761)) (node (lf 4362575917) (lf 1062924286635638792) (lf 4362575917) (lf 4362575917)) (lf 6912794663) (lf 918823944382414872)) (node (node (lf 1253525) (lf 1130512367248523272) (lf 1253525) (lf 1253525)) (node (lf 8486466154191170060422) (lf 738672809240461334) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175186156) (lf 819754099167117364)) (node (node (lf 1417261) (lf 90170356006948) (lf 1417261) (lf 1417261)) (node (lf 16309199059) (lf 90168544378916) (lf 16309199059) (lf 16309199059)) (lf 3162383) (lf 6420241640352802766872))) (node (node (node (lf 13355835527) (lf 109963242962996) (lf 13355835527) (lf 13355835527)) (node (lf 12685058213) (lf 666607517010395144) (lf 12685058213) (lf 12685058213)) (lf 8523620447) (lf 3162467)) (node (node (lf 1220629) (lf 8855401021365870575662) (lf 1220629) (lf 1220629)) (node (lf 4362592311) (lf 8707745985290935238668) (lf 4362592311) (lf 4362592311)) (lf 132507057873101) (lf 11544059948)) (node (node (lf 6509797401) (lf 747682759690207244) (lf 6509797401) (lf 6509797401)) (node (lf 110514207752328) (lf 1062931982680129558) (lf 110514207752328) (lf 110514207752328)) (lf 2089211) (lf 954868685058244672)) (node (node (lf 130304007577741) (lf 137999850209318) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761367) (lf 1062940779444273190) (lf 1761367) (lf 1761367)) (lf 3457321) (lf 7527172385566955733016)))) (node (node (node (node (lf 1335429) (lf 139648446742556) (lf 1335429) (lf 1335429)) (node (lf 131403384971431) (lf 96767426084912) (lf 131403384971431) (lf 131403384971431)) (node (lf 1745049) (lf 891820485338775620) (lf 1745049) (lf 1745049)) (lf 3522875)) (node (node (lf 9887797112474035109892) (lf 139650862661696) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1581237) (lf 738665113464373256) (lf 1581237) (lf 1581237)) (lf 1876131) (lf 3252619)) (node (node (lf 7822230218758660702340) (lf 8265105220901695832128) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 614467) (lf 6493992585651732906004) (lf 614467) (lf 614467)) (lf 16175194343) (lf 13690830915)) (node (node (lf 1368103) (lf 1130533258372415502) (lf 1368103) (lf 1368103)) (node (lf 130306960629957) (lf 7305793448880598712356) (lf 130306960629957) (lf 130306960629957)) (lf 1148555359906676926) (lf 1080987066810892384))) (node (node (node (lf 4630618117) (lf 8265060165114212745244) (lf 4630618117) (lf 4630618117)) (node (lf 7583703085) (lf 138001997692998) (lf 7583703085) (lf 7583703085)) (node (lf 2056413) (lf 129750962896976) (lf 2056413) (lf 2056413)) (lf 3293511)) (node (node (lf 1171471) (lf 123159664394326) (lf 1171471) (lf 1171471)) (node (lf 2056381) (lf 8707745983091911983112) (lf 2056381) (lf 2056381)) (lf 6778560549) (lf 3441023)) (node (node (lf 1677910037) (lf 698136016694919176) (lf 1677910037) (lf 1677910037)) (node (lf 8412634141899923931268) (lf 891794097059708948) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129856716849) (lf 819749701120606252)) (node (node (lf 7046832165) (lf 1130511268676403222) (lf 7046832165) (lf 7046832165)) (node (lf 53331750395977) (lf 90167738761252) (lf 53331750395977) (lf 53331750395977)) (lf 3326211) (lf 94568200896536))) (node (node (node (lf 1543626759) (lf 98967723868206) (lf 1543626759) (lf 1543626759)) (node (lf 12148170899) (lf 16845275240) (lf 12148170899) (lf 12148170899)) (lf 6241820749) (lf 3408215)) (node (node (lf 96766553849992) (lf 8265060173910305767468) (lf 96766553849992) (lf 96766553849992)) (node (lf 4094074909) (lf 6051198665889813790732) (lf 4094074909) (lf 4094074909)) (lf 7584161865) (lf 1080953530968047640)) (node (node (lf 1269907) (lf 137997836943368) (lf 1269907) (lf 1269907)) (node (lf 40136939708425) (lf 8707610882799672016918) (lf 40136939708425) (lf 40136939708425)) (lf 16175169712) (lf 954862087988478004)) (node (node (lf 59926403915789) (lf 90168543707163) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929188018558074372242) (lf 792724802472640550) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3326223) (lf 9371720692151699734552))) (node (node (node (lf 1122313) (lf 123157382692916) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 666607520231620616) (lf 1499191) (lf 1499191)) (lf 1827031) (lf 3211625)) (node (node (lf 29138736029701) (lf 8265006135112823734324) (lf 29138736029701) (lf 29138736029701)) (node (lf 8523341879) (lf 6051198666989325418510) (lf 8523341879) (lf 8523341879)) (lf 132507057823917) (lf 13087653934)) (node (node (lf 303139) (lf 882790748511567884) (lf 303139) (lf 303139)) (node (lf 1679437) (lf 7231871364596804927524) (lf 1679437) (lf 1679437)) (lf 7852630077) (lf 1144021520621748288)) (node (node (lf 130304812884109) (lf 91269867929638) (lf 130304812884109) (lf 130304812884109)) (node (lf 12618104422856248672278) (lf 882802290967740464) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3506477) (lf 9371900836136794882072)))) (node (node (node (node (lf 1335431) (lf 8855211860285916020764) (lf 1335431) (lf 1335431)) (node (lf 8781505959783715651750) (lf 891820483057057819) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008923978503880856) (lf 107760730308676) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3506497)) (node (node (lf 13758472331) (lf 123158724870216) (lf 13758472331) (lf 13758472331)) (node (lf 499763) (lf 747672311913824264) (lf 499763) (lf 499763)) (lf 1892515) (lf 3187075)) (node (node (lf 47832447000599) (lf 9372026958916594040896) (lf 47832447000599) (lf 47832447000599)) (node (lf 1663171) (lf 738671710534139924) (lf 1663171) (lf 1663171)) (lf 16175194287) (lf 14228676692)) (node (node (lf 819750800901554310) (lf 882790749048438804) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 990904631520952460) (lf 882795694703280164) (lf 990904631520952460) (lf 990904631520952460)) (lf 70927023743073) (lf 1144046257687216240))) (node (node (node (lf 10000343173) (lf 9371954881531346681884) (lf 10000343173) (lf 10000343173)) (node (lf 11879702701) (lf 10402725968) (lf 11879702701) (lf 11879702701)) (node (lf 1826971) (lf 129750962897000) (lf 1826971) (lf 1826971)) (lf 3440973)) (node (node (lf 148437156880394) (lf 139653010145376) (lf 148437156880394) (lf 148437156880394)) (node (lf 2056383) (lf 891787499989942280) (lf 2056383) (lf 2056383)) (lf 1892455) (lf 10939990040)) (node (node (lf 1261021641035644936) (lf 747682759421771784) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12027736550504451858498) (lf 81371645935636) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 62129722499121) (lf 1008900885470511148)) (node (node (lf 1333122667527831560) (lf 1071941933532561430) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 12396716473473078755400) (lf 1071946878650482724) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 3547567) (lf 105563317338136))) (node (node (node (lf 4764917767) (lf 112161863598126) (lf 4764917767) (lf 4764917767)) (node (lf 1482805) (lf 1130534364192292972) (lf 1482805) (lf 1482805)) (lf 761885) (lf 3391835)) (node (node (lf 11812307080) (lf 8855446056262632734764) (lf 11812307080) (lf 11812307080)) (node (lf 499741) (lf 7231862344203410636812) (lf 499741) (lf 499741)) (lf 15906726091) (lf 774708756574732316)) (node (node (lf 85837127663780156267462668) (lf 85221278908424) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729796874309) (lf 7305793441184017317910) (lf 57729796874309) (lf 57729796874309)) (lf 7852679221) (lf 1080962877555081268)) (node (node (lf 90673421238059478307651596) (lf 792724804284579878) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12544200348022960848916) (lf 891803992664358950) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3326231) (lf 8855220865286147522584))) (node (node (node (lf 13490004103) (lf 109963377180726) (lf 13490004103) (lf 13490004103)) (node (lf 11437512784544503578646) (lf 675614717875765256) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 8657838161) (lf 3244397)) (node (node (lf 117108257235091) (lf 8265096207105371308084) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114341567) (lf 7231862345302922264590) (lf 17114341567) (lf 17114341567)) (lf 1080994218402152620) (lf 12215148598)) (node (node (lf 1351843) (lf 137998105182220) (lf 1351843) (lf 1351843)) (node (lf 59928820162629) (lf 8707610890496253411364) (lf 59928820162629) (lf 59928820162629)) (lf 1711431637323710524) (lf 1080973874818842696)) (node (node (lf 8707709976289488486540) (lf 882802288551657499) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430036119) (lf 96764003221552) (lf 14430036119) (lf 14430036119)) (lf 3391797) (lf 9372026936926361485336))))) (node (node (node (node (node (lf 286725) (lf 105563585773596) (lf 286725) (lf 286725)) (node (lf 61026184060967) (lf 96767425773616) (lf 61026184060967) (lf 61026184060967)) (node (lf 15101255881) (lf 1071953475720249392) (lf 15101255881) (lf 15101255881)) (lf 3359031)) (node (node (lf 900803497552822404) (lf 139650191573046) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12282290327) (lf 6493992579054663139336) (lf 12282290327) (lf 12282290327)) (lf 942147) (lf 3482023)) (node (node (lf 117108525703317) (lf 8265042170506912530496) (lf 117108525703317) (lf 117108525703317)) (node (lf 8657575985) (lf 738668412804562958) (lf 8657575985) (lf 8657575985)) (lf 1957999) (lf 12885450816)) (node (node (lf 3557138469) (lf 1071941932861472780) (lf 3557138469) (lf 3557138469)) (node (lf 100344827939109294114947140) (lf 792723699739787300) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 14093889002893308837950) (lf 1080976071694614604))) (node (node (node (lf 1597587) (lf 8264952078723155656732) (lf 1597587) (lf 1597587)) (node (lf 3288719405) (lf 138001863475268) (lf 3288719405) (lf 3288719405)) (node (lf 778315) (lf 108860241739846) (lf 778315) (lf 778315)) (lf 3227973)) (node (node (lf 11611119757) (lf 123158993305676) (lf 11611119757) (lf 11611119757)) (node (lf 417835) (lf 7305703361494888349704) (lf 417835) (lf 417835)) (lf 8929278100447367282850) (lf 3441021)) (node (node (lf 100615582834835) (lf 8855401037858544992332) (lf 100615582834835) (lf 100615582834835)) (node (lf 97926681079912863791333380) (lf 792714906062684180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1974385) (lf 15033983072)) (node (node (lf 3288653861) (lf 1062934734143586324) (lf 3288653861) (lf 3288653861)) (node (lf 16040648847) (lf 8707755005684329529380) (lf 16040648847) (lf 16040648847)) (lf 70926084087873) (lf 6641530511643681980440))) (node (node (node (lf 11074183301) (lf 109962706092076) (lf 11074183301) (lf 11074183301)) (node (lf 12953460909) (lf 16845275216) (lf 12953460909) (lf 12953460909)) (lf 1663131) (lf 3244369)) (node (node (lf 1171591) (lf 9371729710346070769708) (lf 1171591) (lf 1171591)) (node (lf 9224227824150015983770) (lf 1062924286098735112) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7986864231) (lf 810731500307120152)) (node (node (lf 1253527) (lf 882790748243132424) (lf 1253527) (lf 1253527)) (node (lf 14430052551) (lf 7231862349700968775702) (lf 14430052551) (lf 14430052551)) (lf 111225898279995991998988336) (lf 1008901984982138926)) (node (node (lf 11611234443) (lf 882795697320525860) (lf 11611234443) (lf 11611234443)) (node (lf 12396716473473078755400) (lf 1062939679932645412) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 3178765) (lf 123155503644696))) (node (node (node (lf 13355786375) (lf 139649654702126) (lf 13355786375) (lf 13355786375)) (node (lf 11363716799950764785684) (lf 6493920521460625080328) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 14832803997) (lf 3408225)) (node (node (lf 14161191059) (lf 8265006131814288850990) (lf 14161191059) (lf 14161191059)) (node (lf 12685058205) (lf 738667313292935180) (lf 12685058205) (lf 12685058205)) (lf 62129722466349) (lf 954870333855924252)) (node (node (lf 990895282651873420) (lf 1130481581190922252) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 110514274869385) (lf 891795196571336726) (lf 110514274869385) (lf 110514274869385)) (lf 13798732086116386390102) (lf 1144014371850010678)) (node (node (lf 103915728511141) (lf 91269867634726) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295802005) (lf 91267250585638) (lf 14295802005) (lf 14295802005)) (lf 3522845) (lf 8265006119719660945432)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117658213859356) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015240155303) (lf 1062946279485440048) (lf 105015240155303) (lf 105015240155303)) (node (lf 1761433) (lf 1062946277673500720) (lf 1761433) (lf 1761433)) (lf 3440955)) (node (node (lf 1155085) (lf 117660629778496) (lf 1155085) (lf 1155085)) (node (lf 1581239) (lf 738665112659066888) (lf 1581239) (lf 1581239)) (lf 1925349) (lf 3309941)) (node (node (lf 6641530511650192507012) (lf 9371864829330008408128) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115624304816) (lf 8707538824106122330132) (lf 106115624304816) (lf 106115624304816)) (lf 16175194347) (lf 13422362691)) (node (node (lf 1026915284114751620) (lf 1130512367651176462) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939107644646129676) (lf 792723702155706404) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 140204511707326) (lf 1080980469741125716))) (node (node (node (lf 1409359877) (lf 7822284264148849655836) (lf 1409359877) (lf 1409359877)) (node (lf 7583703087) (lf 138001863573572) (lf 7583703087) (lf 7583703087)) (node (lf 1827037) (lf 8590786640) (lf 1827037) (lf 1827037)) (lf 3211591)) (node (node (lf 112710479093893) (lf 123159530176596) (lf 112710479093893) (lf 112710479093893)) (node (lf 1548467) (lf 7305793433487435923464) (lf 1548467) (lf 1548467)) (lf 7047258181) (lf 3359103)) (node (node (lf 7896026202252887867526) (lf 16844980251) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 117111747289221) (lf 882786897804951572) (lf 117111747289221) (lf 117111747289221)) (lf 70926084202601) (lf 17046986878)) (node (node (lf 7046832167) (lf 747682760361295894) (lf 7046832167) (lf 7046832167)) (node (lf 130856783528078) (lf 90166933454884) (lf 130856783528078) (lf 130856783528078)) (lf 3219847) (lf 7526974227183351070744))) (node (node (node (lf 1543577607) (lf 123156845821996) (lf 1543577607) (lf 1543577607)) (node (lf 1080969475564880044) (lf 138004547862632) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 6510321741) (lf 3473749)) (node (node (lf 11879440525) (lf 8265006130714777223212) (lf 11879440525) (lf 11879440525)) (node (lf 4362575901) (lf 1062924286769856520) (lf 4362575901) (lf 4362575901)) (lf 16040911047) (lf 954852741401444376)) (node (node (lf 1253513) (lf 85221278613512) (lf 1253513) (lf 1253513)) (node (lf 1646665) (lf 8707601875600417259542) (lf 1646665) (lf 1646665)) (lf 132507124990128) (lf 864790095440904244)) (node (node (lf 26941055082509) (lf 90170356203556) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 792724799251415078) (lf 14295916691) (lf 14295916691)) (lf 3211535) (lf 7084324427007554584600))) (node (node (node (lf 11208417415) (lf 112162266251316) (lf 11208417415) (lf 11208417415)) (node (lf 12685058197) (lf 666607518621007880) (lf 12685058197) (lf 12685058197)) (lf 8523604055) (lf 3195235)) (node (node (lf 29138736029715) (lf 8855446057362144362542) (lf 29138736029715) (lf 29138736029715)) (node (lf 4362592303) (lf 1062926485121794060) (lf 4362592303) (lf 4362592303)) (lf 132507057873069) (lf 11543273516)) (node (node (lf 6510092317) (lf 1130494775330652172) (lf 6510092317) (lf 6510092317)) (node (lf 1679563) (lf 1062931983351250966) (lf 1679563) (lf 1679563)) (lf 2056435) (lf 1008911880586788928)) (node (node (lf 103915460010125) (lf 1062940781927301158) (lf 103915460010125) (lf 103915460010125)) (node (lf 65426780905495) (lf 1062940780115361830) (lf 65426780905495) (lf 65426780905495)) (lf 3375405) (lf 7896107267041817853976)))) (node (node (node (node (lf 1597573) (lf 6420241642551826022428) (lf 1597573) (lf 1597573)) (node (lf 131404458746023) (lf 138000521412656) (lf 131404458746023) (lf 131404458746023)) (node (lf 1843401) (lf 107759119499332) (lf 1843401) (lf 1843401)) (lf 3350935)) (node (node (lf 9887797121270128132100) (lf 112163608428616) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1482905) (lf 738665113598590984) (lf 1482905) (lf 1482905)) (lf 1925351) (lf 3309943)) (node (node (lf 7822230220957683957892) (lf 9371909865326282195008) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 680003) (lf 7305649324896429572116) (lf 680003) (lf 680003)) (lf 132507192058031) (lf 13691805772)) (node (node (lf 3691372583) (lf 738675560972320788) (lf 3691372583) (lf 3691372583)) (node (lf 121509793800333) (lf 882795692287361060) (lf 121509793800333) (lf 121509793800333)) (lf 8658083953) (lf 1080987068958376032))) (node (node (node (lf 4630683653) (lf 8265096193911231774748) (lf 4630683653) (lf 4630683653)) (node (lf 62126769446957) (lf 1130533262130511942) (lf 62126769446957) (lf 62126769446957)) (node (lf 1810587) (lf 8590884944) (lf 1810587) (lf 1810587)) (lf 3342663)) (node (node (lf 1215997189164187654) (lf 131955757547606) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1564851) (lf 882780301540491272) (lf 1564851) (lf 1564851)) (lf 15906676933) (lf 3506559)) (node (node (lf 13745439023113) (lf 1130481580922486792) (lf 13745439023113) (lf 13745439023113)) (node (lf 8412670170696942895236) (lf 81370840432660) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 62129722695761) (lf 864785697394393132)) (node (node (lf 7046733833) (lf 891797948437413910) (lf 7046733833) (lf 7046733833)) (node (lf 62127843418185) (lf 90167872978980) (lf 62127843418185) (lf 62127843418185)) (lf 3449251) (lf 95667712540696))) (node (node (node (lf 2617368583) (lf 100067235512366) (lf 2617368583) (lf 2617368583)) (node (lf 12282388627) (lf 10402922600) (lf 12282388627) (lf 12282388627)) (lf 761941) (lf 3424599)) (node (node (lf 9530605704) (lf 8855355984270085161004) (lf 9530605704) (lf 9530605704)) (node (lf 499765) (lf 6051207673089068548108) (lf 499765) (lf 499765)) (lf 13282160193960349040712) (lf 10940022812)) (node (node (lf 1269899) (lf 1062934733338279944) (lf 1269899) (lf 1269899)) (node (lf 57729796874311) (lf 747680010105831446) (lf 57729796874311) (lf 57729796874311)) (lf 7986913395) (lf 963869287243235380)) (node (node (lf 90671650296583557193433100) (lf 90170356400164) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1744981) (lf 882796793409601574) (lf 1744981) (lf 1744981)) (lf 3162391) (lf 6641611576436974796824))) (node (node (node (lf 4899151881) (lf 131953475846196) (lf 4899151881) (lf 4899151881)) (node (lf 65424633159703) (lf 7231799291609604079624) (lf 65424633159703) (lf 65424633159703)) (lf 17114587351) (lf 3228009)) (node (node (lf 46732801155093) (lf 9371810779537410097204) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341871) (lf 6051207674188580175886) (lf 8523341871) (lf 8523341871)) (lf 132507057627309) (lf 12080930868)) (node (node (lf 319523) (lf 891789696731144204) (lf 319523) (lf 319523)) (node (lf 44535388921925) (lf 7305658340891777351716) (lf 44535388921925) (lf 44535388921925)) (lf 1711438234930479164) (lf 918844286085726280)) (node (node (lf 6936768500368374268044) (lf 137999850324006) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134471) (lf 891809488611885104) (lf 14430134471) (lf 14430134471)) (lf 3359023) (lf 8265105198911463276568)))) (node (node (node (node (lf 1597575) (lf 9371720694350722990108) (lf 1597575) (lf 1597575)) (node (lf 8781442908838841073806) (lf 1130512371275055172) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 778333) (lf 1062957272118689860) (lf 778333) (lf 778333)) (lf 3522881)) (node (node (lf 95118293049483) (lf 131954818023496) (lf 95118293049483) (lf 95118293049483)) (node (lf 499755) (lf 8707610875103090622472) (lf 499755) (lf 499755)) (lf 1925315) (lf 3219847)) (node (node (lf 10256632912558071889926) (lf 8855355999663247949896) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1728707) (lf 6494001592850987663380) (lf 1728707) (lf 1728707)) (lf 17114718443) (lf 14362001475)) (node (node (lf 1035927981531652258) (lf 85222083919892) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1062962225558880396) (lf 882795694837497892) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 70927023611969) (lf 1144046259834699888))) (node (node (node (lf 11074084997) (lf 95669054717996) (lf 11074084997) (lf 11074084997)) (node (lf 132503030849709) (lf 16845176912) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728715) (lf 1071986461606002796) (lf 1728715) (lf 1728715)) (lf 3457357)) (node (node (lf 148437156880390) (lf 139654083887216) (lf 148437156880390) (lf 148437156880390)) (node (lf 1466523) (lf 74773770665992) (lf 1466523) (lf 1466523)) (lf 7449944167) (lf 10201096216)) (node (node (lf 84122774184073) (lf 1130494775062216712) (lf 84122774184073) (lf 84122774184073)) (node (lf 12027664485213765386246) (lf 1062930883839623188) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 70926084153425) (lf 1080958479508570156)) (node (node (lf 3154485291) (lf 85222218448918) (lf 3154485291) (lf 3154485291)) (node (lf 1513262256791060552) (lf 90167738957860) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 3178761) (lf 109961363914776))) (node (node (node (lf 4765048839) (lf 116559910174766) (lf 4765048839) (lf 4765048839)) (node (lf 64324987412517) (lf 129752774918252) (lf 64324987412517) (lf 64324987412517)) (lf 15101305045) (lf 3440987)) (node (node (lf 1204243) (lf 9371954890327439704108) (lf 1204243) (lf 1204243)) (node (lf 12953559221) (lf 7305649320498383061004) (lf 12953559221) (lf 12953559221)) (lf 16040943787) (lf 810737553593761820)) (node (node (lf 103914386137229) (lf 137997837041672) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535120437257) (lf 882787995705966614) (lf 44535120437257) (lf 44535120437257)) (lf 7852564533) (lf 1144013272338382900)) (node (node (lf 90673421238059478307602444) (lf 1130500274633703462) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12544308438262509879316) (lf 91266445082662) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3424537) (lf 7084360455804573614104))) (node (node (node (lf 110511187370119) (lf 112162400469046) (lf 110511187370119) (lf 110511187370119)) (node (lf 11437512780695877238806) (lf 8707538817509052563464) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 12987084341976450695248) (lf 3285391)) (node (node (lf 99516339626131) (lf 8855446060660679245876) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819292335) (lf 7305649321597894688782) (lf 12819292335) (lf 12819292335)) (lf 8855504637150434525356) (lf 12214362166)) (node (node (lf 1368227) (lf 85221547245580) (lf 1368227) (lf 1368227)) (node (lf 44535388872717) (lf 747687705881919524) (lf 44535388872717) (lf 44535388872717)) (lf 2089087) (lf 954875282128011340)) (node (node (lf 8707709974640019669132) (lf 882802294390292528) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 999917328870719638) (lf 1062946276331094064) (lf 999917328870719638) (lf 999917328870719638)) (lf 3424565) (lf 94568469331996))))))
set_option maxRecDepth 524288 in
private def p21038 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x273458c80e1005e0d3c1b0834d172e0fb41fd83f702460ebc07585db06e619fc01485d3008a02ec0458ae0805f2a345d781b116f200146998b4b02fe31c413a80e1005e047c2e18078800b351458c8baf151a06c45bc814d000a2d2c143806f190500165468139175e2e8c2618313151a0d6c19f83ed068618cc33f85db0c5a1a742df81b116f206740358b0100f20014090419d975e2e8c2618313151a0d6c19f83ed068618cc33f85db0c621a542e881b116f205fc6988b871a22000c002812304ea0674101821101762c026a2ca8d005e04ec688cba3175e130c1898a8d06b60cfc1f68d3f06850cfe5d78a8d17460d6c0d88b7902fe34c45c3833f050e01bc0a0819d16323444017862d0d3a16fc6a2813300f135165d78a8d03622de43f7c28702590cfe5468b4b02722ebc5a5833f16322a340a68bb5095a2e8c1ad84c306261fbc5db8cff07de155c31a8663082e19e434b8bb90fee159e26b859d0acd1fbe0a687ef07de2eda6a1c36f075135060bf81a303420a0c106433f97462edc5d78a8d026e0d6c1f7833e9a7f18b434e85bf00f134f62978bb88c97199c1f4c6a50c950f961f483e49a770f6469cc311065134461098d109a6f130c1a04d3382fe34ca698cd31151934d60288d3502fe2de269ac051009e2de45a58d33850e31c2698c1b9175d34be2b98bb88cf71a7c33d43b186de11221d6c3ad08720ec2696c4b307b2158a695c087002604aa2e6c69d0b9934760a58d1c9a5311cc2404d2781920682305c6b10c160aaa2e1c5db0cfe170a692c2771a11348e17e830e9a1b343465e8b969a2f345c687433f805e0cfc03c448389060d0219fc5c50c2e18dc189833e9a4305fc6384d1f85c207da68ec03d010d346e09a8b18866f0c6419b4d198682345e05d8d1599ee18c2683c46702c51896312869f00be341a2ebc69d0bad342631a8d090ad534361f38d0d172d344e1b783ae988b13646224397893612740144393872e0e4c2244d119766343e26483409a1b12cc5da4d0b8c2e1a62337c69f0cde122a684c6630d2d18a60bf81a28b6716cc31446918d3a1a42663ccc700f1341e3178cd0991b136c27f414182823232682c0c901b5331e66386249a0731cc3174d018c6a340426b45ab8b56188a680c6630cf132ee18d8367197533fe26583ef068533f60a28cfb80c6021a090c055024133e602a808b001d33de34a85d099eb004c008812899e700440954cf18cfe176a638c07318e133be23884808d27122c2b3866f0d3e1a4a63dc4790a321632464c30318f504c616882db119104b6098801b025915a626084ad0aae135c339869d0d2215a2676c17d0086062a282c36f07551406282848f0a0133ae35485f38d0e17ca0c9c4bb03250f961f2844899d3038c0954ce7891a123c2924ce588760eaa342c4b70d09338e23a844898032ffc600852917f933860808cd699bf10bc21983a899bb0c6422f84610671185635c82ab0c42185266dc27d19b31ad4304c69b0c11335e2338c4282cf054c0b34cd5879a156a345c69f0d15334e0c081c7005116ae2d5862d06813346266834186260d021fcc17f09a2129a074c0e907f20f52667c4710755333626880650341332e043806101b133262d5862d0681331e34f85c0998b32d43214cc386c60d5c4a64cc187b632fe353864d8d36193265ec31906d632ee02083369973031c0144cb785de0c222bbc2d10aed0c9e1888326867b0c4c19e4cb58d3a18b2659c437088e0e72658c06100ce0eaa657c06b195532b616b8576995701cc1d54ca9862212bc1ae8326994f1194195839c884315b423b859087230b6c274857a87170e2c2108390994b113423f4c4988b6138c62445938ada0bf42c9492d917a165c45d41198232246c2cb89188233168c2cd892c8227044c00981189947012419945af8b5e16b2650cc470cc9177e34d85de993f0c0c2ca4c9d82fe068264bc17f192d326e1088c9982fe134c0d04c97850e068a64ac3010b1d324e12c82c6992311941d04c8f80920452646c0e3025d16562b68594991705fc0ce4c89863205f402580288d1f119422445b38b661a3a107c4bb00960cd2072c0e5058d02360ab808c841b083c10682c6990f1184642c36f073906960bf81a49907038c0944c8185d2059263fc10b020200a20b2c46702c931f6234816698df054c6374c7b8ada11e4291859298f305fc26981a498ef0b8c1874c758c4e172e34a85ca98db054c636467d8d2a19f2302c461073916f62de860498e71a7c3124c7189a6068a32cc67d0d2a189a329c6b10ca517c635285f08caf19ac32c45b78b6e195a637c46918db0b8c0b345e588d21792622c48b188a188a2c7c56d0b1d31ae312869f0ce91a1626d84fc8a8f1a142a34c698bfe1a6c35346af838a0872342c6af0d621a022dcc5b90d09316616c8c5898cf311c3504c658302060c1634c63838a07f2630cc53061117f635285fc98bf0c7418f844898bb0f241fa4c5b89ca077262cc45d18af13942bd425384a631560e282e5058d314e351861898a320243df886d189f0b9c0828c42989b059c0b182e70229312e35c83090c3f16f430f466d8b5619b424545f98d0e17e22fbc6b10bed31262a3857b0d061a8e35286a2988f1ac43574c458d3a19b22f2c15301620ba40b345bb8b7617920b2c153020e0592621c15302c9) (ReplayFast.packedGroup 6 0x1a6623e8bac899b13142668ba484ef2ddc1ab8b7a84132b8c1ab8ade8333053c0a1800500ce1a941a684bd172e0154043804100761a643fb808b173608245cf80bb04ee33dc0cc4b9f97820d745cf4b9b977a0d745cd4b97842e2e5a5dac04100ce021a5d9c51d19392ec61718c42975f2d345a181af16892e8e2348162812b0254338470b80aa2b745cc8b950ba3022c26185d10681003e05c870b19ee003a5cbcb4d06ba2d1a5c3c035098619c468183428b572b5c5a68b49168e130c02c80350b5619c25bcc2130b7d2d2e3068626812b31d404a4b0d95ae056c5864b198cba0362580c67309ad2b8625b812286e30dc40464a8d9392272c22449cd969a0d5c5a4448389060c9a2d6c5ad017117ae5d28b77035e2e120ccc5eb033119ae3358ba506ba2e523fbcae306ba2b72358c47d160d1a96267834c8d3f2c0c1ab8afe8d3b2e141ab8b888d372c0c1ae8afc8d332dec1ae8b748d2f130c2a1869586821a1e66283c48cff150c29a8bbc8ce30dfc654466b86ae0d445cc466986ea0dfc1c08b95174e198e25b83308cc30264014465f88c6058a32ec3ad0cb7084c323c4d11939190623885048c7f134c1a6463b82a6313231ac2db18b518861898cfe82bb05440ae419982ee06621a1c31306850d1618983448bcf18842f345db8cd6176a316c66b0cd1185e33586408b6b185c2da45c58c2e1712309c6630c691846343863e8bdb1a1c2f645ff8d3617fa2ecc6a50bb116c635285b08c1f1a9431d45dd8d621772303c6b10c0d183634a86468b931a7c2e445a98d3a16a2245c671091510b632f842c8bbb196c21645db8cc210b22ecc65d08590aae30782aa8bab184415545b18c1a0aaa007c5b1001d16a62d4800e8b6b16d400745d382a6341a2e1c0591a1d064e0be81928b7f05fc666431f8ade3352074c31f01d116be2b68c7a8b23017c668458d8632328a2adc06f192d03ae0aa80ea8a8315bc2ad41cb8302072a297c56d0b190f562b68590833f05fc0cf416182a605820b1c15302c505a60a98168832305f40c8418d82fa06320c7c17d031d0cce18c833286730c6419c434d86360d3212dc18304b50cd618f83d4831705f40c5433186320cd2107c319066104860398c7880b70c641074005800a016c03185411746048402f8b790a5e16bc1438cf5081a021a2d7c52f0a822e8c090805f16f21fbc02d41a18052126c0d045ad8b9a188a2b3c06319d1150602d83fd0a82001402d814380c6050c695454186d20012297c05b02860012100c06502fe08440d041fb83f60ac4100448988660eba1fbc17f1a4d016e002805b00ca05fc5a58baf176e13040a7848902420c6c2698c7106d2068413a8d1d010e0d3410180c9163200ac020803b07da2c040708b9715c2022c18880bb0b9e175434f86170b5a1a641fb8cf88913001402d806502fe2d2c02e805517462c042698d2680b72d2c02d8b78842b14a426b4141885a0aac10a866080b7001402d812100ce0da40a080051a3a346a0a0c005175e122458080d10281122602d8bb704ee2ebc0bb8141000a053c090836900ce347404380d3163200ac0208ae101c22e5c188811f19f216bc2ec43f7891215aa1f3c51d0aa50cfe06480d88653022c2e8426f885e10cc1d54141835e2e1a090c12102662e8c0028baf139a05041a78353172e0c640208329170e0fec04380d31696006c09a8b1907ce323c199811104de31f2194cbaf035e0cfa0a0c3f7175e2e8c2618313000a050458c852f16960fec5cb803706522ed20a0c1210266001401e81410a5f0cfc2df8ba284a70bfc129433f824204cc5d78ba3000a2de4032833f0a5d085e0208086842b19ac30941a380ca05fc66684d1042a085c0d1452f96f22ebc5d184c30ace18d4331867916f22ebc1fb84d7177205fc0028baf0a8214bc5c38bb3042633322b3cbb7024204cc5d78ba309860c4c1a18cff07da1fbc5a543f7975e12b45da412182422e8c00283f7175e0d4c5cb83e7197a12dc5d88d2f1769068e0d18283058d0fde002814b007a0fdc5bc85bf02832d2c03180e319fa10342098141051a04521fbc5c3000a052c5d784c3062601941fb8d1d176e2d2c5dc8bb5081a105c1f78cff0aae1fdc31a86630cf21a5c2b345d18c621a542e880b88b8700145d784a9095e343221fc15b0129048e1b783a0824300145d78ba3087e0d4c5cb8bb502462de458c84c307f62d2c0708bb70aae0fbc13b8120887f048c5bc8ba3087e2d2c2dfcbaf09860c4c5db8bb50aae0fbc6928cfe887f2e8c58c8005175e130c1898bb5095a0fec5cb803706530f6419443fb80820dac67e4329865233243114123800a01945d18baf029e048c19fc34f06a6021c0208b9682472c645d1800500ca2edc0bf8baf09860c4c1fb8b4b01c20fbc67f86350c66198c33f86790bb6048c13a81a309a20cfc5d943f7800a053c032817f175e130c1898287034613445d9812d07da0d0c31a86630cf20cfe5da84ad1a7a135a0cec477193d0486091856b1a161772017c43f07fd0016546800500a634d45d14005951a2ebc0d88b79000a34cc5a581391a622e1c5d78a8d03622de40bf800500e6134c0d0821317662edc638802f029a32545dc852f0b0209143fe402f9a622e1c5d78a8d03622de40bf800500e6134c0d082111602084c1018c71050609d46998b4b0636)) (q (ReplayFast.packedGroup 6 0x9ac6a0820d0032067c0e58285058d01560078acf037230ea007ca6114be003c6068055007602f41b48c3b036a06bc5e38bed019a02fc070c26d024902f602a803b029e003c606808700ca2fb40d78c3a80ab30cc007814f00aa01041b58cca80ab003c6068af302be2dbc60f8311006a0dfc05e81851616022c02a80e100ce01946148bed06a2173a070c15f16de2bcc0a7800f181a34740438b3f007e03845e38175039e16a42e38096830b053c0af8b6f001e018468e8087167e00fc09a8185178d02f60078c0d069e0da46148c3b00ba150c05e415f95e6003c60683fb183e057c1a78c3318760dfc1a2854307850e7e30683c082bf003c6068cfd007e057c5e342198c9a10b2102c3cb19c507be2328122830b307c0c28c0d15e607ec06f81cf06fe1f420afc1b5187504960f7818a823712ec0c840bb857207f2007cc33001e02ec60f835d187502ee007834f02be2fb40328204801f057c5f68b79187e01940688b0b001e30a402c85c30c5e18c46398cf70c1a034c579808b186602ec1018c9d1876123429883450782307c1ba804106d60cc2019c4bb031d003e09280d11616057c5f6811b167e00cc045806506d218fc1fe8b6f00aa0384387800e82bf08641cf836b06d2307c6148c33187616440af862e873f086408d8b3f01a6053c61d839f026a2dbc67e803f03562f1a1cfcb3f15e6056c3d681ab02c22f1c17482e7065300fc0c54219986630ec1a7835706ba30a460f8067040b01040a5c14f010d046e01e814b023630a403381f586d2021a08dc0d1161601640698c3315e607d408d8bed16f20ca42e18c3e823730cc0fa80d11616034c08d8af283eb0d5c61d41a388d2310a0afcc73068a04960698af281bf0e7c21983a48173134c1fb40958432191a001c005012a000c2e88aff01722bdc02e834f06d62c0c57e84c3095e2c1431083ef196a2e1c3398ad301a62bec2a184d6817f068c1d640b98172019405f85d1075902fe2688c96817b0f04322864318e632d424140b78a8614c45c64089817e002405e40038172000c02c800500ca02541a7836b011202dc06f84d10b7e18a4101828702be1a5c5e081251699057e02c8b91168a04961028d150c41037e02c812501be19fc2618694824b2e245c18b8d098612bc2988d010b85022604a836b0006016400280b9069e11f40448bc317422e4c26184af0a8634041a0411f887a111c1d540898676022206fcbbd0cfe1a1c2e140b780060cec05c808980ca1972006c49709f5000e04a83bf024a037c2e889cb139200142a184af017201941a78bab0982135c33a867318e617342eb834515be00ec1d684d10b7e068c314820304ea0a1c5a48055016e0224001800d1952047c1ba837d026a2e9c58b81f502be02ca102c055017d037e04a80df024b0da45d240df812a0efc05c8065069e00141b48b850cb6034c5d48adf0a620d141bf83c2817302e457c80df15f606bc58140b98b5a001406f809501722dcc5bd8059069e130c2a18341196a19cc1b584cd16e902e604a834f0b5a16443188cf700b202e410280be817302541a785ad01be0f141b58b83171212bc2c8863319e218c467b862f18e617ac58a80b90ace2eba05cc059017e02e40cb800d024917ae01b8d3907b22e3a2e7c20500ae022c01a837f0176173c2e685c90c86025c11a83c08b5b037c04a83690bd516ae1be8ca887872d2c1e043bf86d20f0a06fc095000a174406f8af916062bfc1b58afd069e034c1df8ad2899b12bc26b40df8ba202541a7800506d6037c5bd8b7716ea016426183410c5e31cc1a280d315b1037e2d6834f099a0c4c2c886370c6233dc65a867301be015c2d580b90116034c57145ab869e034c2c88cb50ce618bc63984cd0b561c2c1a2867081bf053c02b817701a6037c05c808b15ba19c625784d70a7e2b9a2d6c057174a2e542d680d315bd16b604585ad0689037e03180d315c6022c0958ce901be2c6c01985b48cd312ac29b84d68ba30da404a43c5810a02521e1c36b17290efe3128344812b0254032814f010e00ec31f8b18868b00d43384199896634e20a1c89b023a21f204ac09515f22c0c0a181af15f5050e04a8af91606050c57b8199029e00141a28aff0b2218c430686b1078a14fc583434580ce034c68e808715a62bd40208afd026a056c1bf87ad17461fb204ac0050286066404a8345175e01542f583bf16f62dcc261854306822dfc65a84ad16010efe02a85910c6218cc67b8cf1017202fc0068205032e049609283ef17210d160a780d3012a0664002834500aa0efc1e18b7b0ba22b621e1c005029e066404a834501a60efc02a85910c6218cc67b8cf1017202fc006808b032e04941f78ae4877f015456f808b0f7e02e409a85cd162e190c01e86690d320efa1a2c0d3012a06640a18b4916862b5c08dc0590652164204ac199029e050c0028067010e00ac020803b007a025402a87bf11361c3c08d800f011604d456a4095969a2d1c56b8b0d01160dfc04a421782e222720ccc199029e001434f8bb50d3506660cc80650c7e053c00282170cd5082615682888333066400281430412273213bc4390901082613b84cd00aa19ac02083c30412034c34e85eb040a06bc05f8cf70c620d121e1c055011602e42e68cf70c8618c41e18357068b0d141f78bc087872e9433484d50786) (q (ReplayFast.packedGroup 6 0x14122f7c5f70bdd21b60358c8a908f08ac0df84e701220772105c1bf032e082a358cd2107590dce35886a6811b0dcc046480989ce1a7a3fbc10502c11a7e1dc8c348d3b12e40c745e788ba13942cb89cc87ef0b641fb85610bce1ab438845fb88b615ea2d4c60b0bde07622c9c4790b2509f65c98c0f03cf12e40c6414383ce22240a1869e842f31a413241438b52227c10b884705b6079c444828f052a21f4436889904a2061c13185fb0bfe181c3538143113a11440b687f71012225c171824d0722348c2cc88a0828721f4128869d112e180420488a11136050c17a827c8d3b0b6c38885610d39216e22f8cee8c03118469445a9842e211c0f388890b520bec42d8acf09ca0b6c147829910fa1efc1288235030e226413186010bfe17cc3538a6103bd226607680f101ee202444c82e319ad0e361c6842708fd216e2cb85a1139622822d4c8470b52228417e885b0b42272e0cc889c90b7211c27282db1396216c27282db037e08ac35485f303b2061c567c29510d916a642d822b09ca0b6c2cb85a8939b27342bd4a618af63164047845110120a0c44e4a5f819208822d4c5a90a1a27344e5c57b18b2202417189ca939b06fc35086a90bee17cc2dc820b03b206ac2a249cb8896116c0b380a9112d27262fa85bb02b91fde0f3888902da20243f6c0a918dd090e17d8243061d1eb60df822b03b91c46274845b0af91c3622d83908d6f0dbc1cd45878ac2159a154c2cd0f59079e2c3889d02de20240f38217108e0b3420784151136226423583c9089a1adc386889f055210bc2198469112e0e44356861f0e22216c3d6c229196d1c4628e837781920eba154c2cd101211340998c5107ea158435086a70d521aac32685f30c5a0f7c1ed847f01da058c04780a9112e13a41bb85dd055208cc0ee470d889a13942bd86a70d561934316847f0772225c23480a9190a058c190870b81da0f7235bc5870b4a22722e3c2a50611161e20c81e7860a171c3df8171113a085c423858704661adc34c88a105e20b340f382e710da0c2430c86a307ea1a720f3c69911420bc416681e70152225c63083908d6f115c34e469988c634a22c3c3050b8e1efc0b8889d08c6166c69488a0842f161c18286990b8e1efc2fc82168d6319341ef465786e6195a277c4f509de129a34cc5870e221c3420c889d02de20241748c81074a029c44c844b02c2041416885a510da0fd4356861f0d32089411e8cb710b51a6617480a702c2041408180fb0d2a03540618cb88b0f222434c88090b0e22740b6869f85321efa2c3c69910122224170845d048e0a3c187887d052a0ae443682510b0e1a7620888988d370bf41708247061d1a6644482e10532091c053816101ba036401e8061010d0fd616b85610af10f161e283f48d2f0924691469585d2029c0b080fb02060e94219807b0052334c2eb80d101191976051865c8d0f071411e80c90a460c0c110467f84720c22338c50d0b11197604d80288caf030c046443988720e82328c4b7066d176e2ed86aa8c8f31842bc464389c618ce1848c530af509f62b2827c877f0efc1c3456785ae159c2bc463189a2067a317c51b0606087403582208bf30ba42fc4603879e03aa2dec1a917a109a632885bd04d117e623183a48baf029c0b085d703f917ae2ea81f68baf07dc08185d58972064225ac2e1047612d213dc19704f5151e28685468ba3118c67745cf8d5618b423f45c9808e02f22a3c5470b11171e404888902d61efa2e0c59709ca31642dfcceb03b116b612881970baa17e410545a985ee216a2c3c2d70ac203e413386030bfe16ec353815d0afa023c27081fc8acf31a413344df821a310a266c64d07b5132612084b585f60c3a247c4631761120e2b2858687ef0b4c22a809107e303e40ae43cb807e021a1e2c6570d6d0efe30b86aa874b029c0b34339808e062a142c8510122204a141c46318d908360c6818b091a004464e41e788c6059a0f0c03f031d05061e48140833311cc1ea409587b20662026c06b0129003e61d804d17da003c0d88ace817f12ec05f41858caa0fc20bac0450665015625d804b0671013602a804d09a2003c5678a6114be084c64e819f0032004461d81b7178e0a141418175058e078426f81ca82bf11e4092c30107a902fe0258336817b09c40c84093896a0c9a026cc3f012630ec0158011001e2b3c0d881b9036e2fb46068bc70096011c0218c1f167e2bcc1b0804d1852014c05e8b6f050e322c10182111616022c68b40bd801e2b3c09b80e0809b12bc0078acf06c206c45f6815f1a662c2c5b7804d026e01e42e08c731a763102049cc3f001e2b3c5308a5f017a2bcc04980bf178e30ec0d881b906b62fb46068185185102fe00780bf159d024e61d800f159e0494099802d14c2297c0d881b9036e2fb46068bc703ce006c039806f00d630a45b78b0b026e022c2e18b3f0c5e09c42e4818b021e07340ac809283cf05d46a0848d0322063c13581e1041a0b1c1428c8a824b003c5678a6114be04946148c3b036206e40db8bed181a2f1c0c2c07309a635040bac1e704da062a0afc06d001e2b3c0d881b917da326c6064125801e2b3c070c4c900a600b469f8340817b003c56780bd178e02fe0db8c3a817b003c56780bd17da06c461d40bd94c2297c05e805580aa303205ec0e103d2063c676848d091e) (ReplayFast.packedGroup 6 0x2d4223808f087a01940048b79075d251e05a8447011e10f44a3894f195600aa4a7c947016a111c21e83af016a111c21e821315220eaa4a3c9ef127706c4526493980c20344004414d888e10f449c406d888e10f450a8a1300da0534108893995220ea20a6c437087a01b45098481142a149c12580d1029a279c2238153086e24e44bf8a5713d611f40d489cf0972063c0258047073a28944d1837f02b620d249cc363036206dc4f9896d138212fc25c818f13ea012c25689e11263135c6358344829b10dc21e848102a6110c4a7895312c624f4498847d035624ec25c818f029a2574025894712720f641f5815b106d2b8e0d5893a947b06ac00249e7947a06c44f3406d9426285403648d788ba0b742bd406d805601b446b4adf94160d6c5014add82d61af2548c073193128b62f9861a9427284c50ac54b01b2152c015806101b9277650a89dd037227aa50ac1ad0362282a509c447087a0eba49ac02b1426031c49a4a13816a0352503c5330ef902e624984950051022e02c808a805700ac05c804d01b127fe5718028817300ac16082bb0172235a4e9c31b0751269e07b8a90887f08cc41f402b887e2b94015499982aa055c18c80410051265e2508502887f265c0ab81551912111c21b839d01ba00ac57a815702aa05f401f8029191210fc4f081af1449265e4f3802b035e28f24c3c03f15b902e664c80b9044105360aa8153008e09c40a6810e8117022c68c497586da050a46bc447087a0ea224bc1b51275051e26d83f880a306dc4e2402b941625c424b80511406130c0158941008200fc4ff89c506a606ac4ee8a07029e0d144d58a150c4626c465a805d07de0d0a015c02b036e0d6c0d88053138a2774023899b142a235c0998147136234fc31048d780a600ac4d589b10c4204dc69f4051892e00ac505897100a225040db88d7138a011c4cd405180a2125c5058009088e0b04159843d057610dc020803f03ee27140d589dd09a63274064889d075e0e7464648d782aa055c0db81b1138a27746448d33009e27fc4d88361026e281c663834484c305541fe812a831306240fb4051892e282c00484b709720982027c05300a2013c50189dd1a6626c2130c9c513fe284c1598437057e110c0db8941007a266c1f5827307b2098443840bd836e02f44e24497941605540ab8497005205f40bf8819938a06ac4ee462b86d6050a24bca0712e2111c21b831913fe0e7421fc37f0e2d0e5e0aa8157072d074e1a88142839f125c281400992ea073c00489ff009601044e28941036e282a004c1cf12e2283c4ba84b1070a074c0ea89c5007e2504004836114150026023899b007e250401583270c4e18ac2e585c5103201e4004843e9033011c4cd803f027625020e9c437088e0c841d181cf12e2283c15982c103fa0e1442441cf83a60acc16081fd12ea235c514898712ae00fc01e89a7039e10dc22383a3130629041bf8818930f074c0dc8a4c91af012c0208a2113a1025e045809683a70acc16081fd12ea261c51680dd13a601040e98947036a28920e9c437088e01041d1803d007e074c1c28819132e267c29e88d7034e26642688bb29033054c40c49d3926200fc4e94a518366273a516c07501b9251e4a3804b008224ea4a3c947007e271a4d5c28719e9261e4c389ab145a24ec0dc89ce945b26ac0d981b512a526ae4c389ab13a725ac0da897e935710dc223897500820e8c15982c103fa261c4d581cf008214b44e98af9138d274e02081b513a60e1451249d38a5a2bda4d5c9d3036a29424c3c97505660b040fe844702aa054c21b81571912011c1d18adf145a261c4d5838503a620660ad881895bf10dc223815702aa32241d18975007e0acc16081fd15be24c40dc897e95bf14b40e98adf15f30e1457bc54f11ad2b7e4a381b9144928860d98956834305fc0d041cf839e2b7c4c141cf839e074c4e8497585660b040fe8447086e25d4507897115ee0e844e281d514420e045034af785660b040fe8adc95e710f4571c31b07552b760aa815715e525d656e82b3058207f45718447086e0e844ba8af592da06bc4bf497582aa055c0e98a2112ea0e0464489e7034e0012579c18f02fa124c0144a2182aa055c39c873b005125d6510838106fa25d2510c97b070a2882572cae5036a06bc4e04ae5939e069c4f54add85660b040fe8ae302aa055c4f78add005205f45724add85660b040fe8ae313de2b74572c1a713a12b8e2238155086e055c0bf80290632124c1d18ae313062b940c789d095cb0c6451481cf0e760dfc5204ae3886e111c18c83a315c610dc22383190746074439d8ae512ea0df44bd4ae586320e141c08a2095c7124c18c8ae303a61cec1c2818f138d2b8e0c7896a95bf07444b54add8926063a276c4ed09e6129a0e4c1c90441245e18c831d07350a7e235846d122d077e057816883b7077c14f81da805f11d401783b295b311b444a4abf982e2afc1aa8c2295af0d7c1ae8aca9573306c55c836318392b5611b830895a7031c1a583ac959f140c2a74a9188ae15842be8cbf14c30f241ef49cd88f20f5244cc2cd045222624e5ca91177606c45be48a18ca23212111c3030841087e11182b9043d227e08385d28fef0b9c3fb489d8192147412282208723113c2e783909137089c44cc1bf03b9225e04780d690fb02a40b145f78696)))) (q (q (ReplayFast.packedGroup 6 0xf162378565087a0f2408e83c4934f0b6c0ee857d99d615f2215c42b070d26764ce857a93470bf449e41d7837e075a01cc37d0071267e232839a933b107c2c4499385e60bdc48245bd93262e242de8aa89327264c0d881b716e5266e3188bd493272a1c0d58a9a9313134429249878aca0474540498386a62aea4bfcaa3155a06bc565410985ca0424056816092f71a844b8cc47087904a6031812892db0d1c23a83a892bb257455140bd99b202f22c7c6310b1d25ae110821b09a20194314410d88ce04324a3c51919290c0623a8301128d258e318896280df116c1c0857a805f01bc017496988d2048a4b1c12110da0eb24aeca9903562b2a05ec11d0aca02f24abc5a30f29254e1688578928f14642ca494189ee07ea49ec5190b1d24ee23c8d128d5f0d1c1d6419b83361aba21cc42f087105a627281bf03b102c6058816892731a8c2bd425582aa095462a41df8212077a263c557098d196632c84ea926b03fc08480288f2f0bbc43144c7898e00da3cac7950f2e129a44cc4e511a9206612a802882d311a40b4477785da220a388c2ef05da239234ec31d13a51a5651e8be084d709ac163467188ae315a086c10d02d118fe2f98898892f0b9c24b45fb89c617ea287c50f0a2a129a31bc2e71885145e23a83ae8a23144428b84a68b830b742e0462187ca1a522e2c2f70ce10ffe1b783fe8b6711ac62e408b897e022a26fc2d7134d03861ac80e0887b0bd421e43f588e2344a049c461024500e601c8092812b115c1fa4037806e0252255c2db0e210e9617483a4892f119c26f405d80ba1882241cc611959111e17181648067012c019444380e618fa0c9c04b032510f62378482824b11cc09243ff95c20e721f2c0a70fed0a06054889e84ff01241f28650842b11a40b342058606146c2c740bd85020a8c13f408b8956085203cc46506de0812016cc73005901b606683aa80a302ac27e404f82de1e82016c4af064d00ae004806d009e27740288043005601cc0278051008600ac4ee806b0059014603c8051141501e60dc8a50805b013c223843d005a0eca027c08b126a25044a98043092d00b626d82bf08862774268855b005a06e40d989cf0972010c015801f0a820fe2016cadf1362280c505804f036e130c4e283410972010c31b802b12e21714008802d00f202f409b899a86ef0a3414b812c8087010c1bb414d80961a72036c00907fe07b403680110d3a022c0a643ff80da004434e808b087a0ffc1cb807300d614121ffc06d00221a74045815302ae02cc0a6c39700d6035a036c15502ae053434e81eb008632242d9806d0a01053604583970cb610f4223814d075d0e5e1ff839712a516ce2238437014a0e72263c5b31a590ffe1ff89eb0352273a1ffc1b1036e27021cbcae3127904ae030812a86ef12e40f9818e84c31c2436d816f0e4d022e0a7808a82570334068802a81171ddc045812b00ca018c4d789b1035e26ea095c08b0eee00ac01d8397025620642ad89ad136206d44dd412b83e6261a045c77702aa24e404589ad00c604ac094828701a627044b589cf000a09841f68447087a10dc2218a8d06ae017c1fd8b87138d022e045877700ca018c4d781ab1375022e045893a840703441d5408b8eee022c1308447087a110c4dd81ab135e2de41ff83771931022e0698155025626ec4b481ab135e2de44de89bf098e022c5bc8447087a326410883ae811705fc4cc89b3136e0d4c0a18947040232744c482030115251e0408396927300fc34e477792721ddc21e843709011dde01d803d008202042238437073a050c4a3813512ae04d40a9877712f5255e3e3894f876a1f024a3c99d133e0d744d14939888e10dc49c8947010e034c4a7806d06d60e7405c84fa84e7044413940b982aa055c05c494f82aa055c24f84a10051251e03389391277034408f4939927624e401580cd1032111c0aa843d02ae05fc4ff493b888e10f4658481995ca20645054939888e10f425c869d031e07cc658802a8eef056c3d0469d83d61a72004ca41088e10f449c83ab0012260c4a3804506321ddc4e8894f13de24ec0d38a0e927700244c180d312ae24ec49c811e929f05540ab817f00e600a24a3c939023e1ddc21b8447073600244c189471276255a4a3c2c10566054c0ab803b01a607e4059493b92721ddc4e88447087a06cc0d48a0f13de01cc32d83ae927300244c1894f0eee27440048983019a28823bbc0091306111c0aa8153086e055c021877713de24e4644839b016607a45078947019a24ea4a3c0091306055c021844702aa24e40be8af3005124e649c8447087a0eac0048983128e253e0678a0e928f01844ab8777035a27ba49dc1ad12ad02d605a83aa9273019c4ab877713de00244c1893903d206b45074777888e10f465787769273010c2238153086e055c059803307351dde0048983008605f42238155087a055c014831b075600244c181570086111c0aa817d00520c6c21e804d075100260478777132624e400489ee927324e449d8956801301ac004814d842201ac32d814c92731ddc4c9808f12711dde3bb8447128e255c21e80b506d20eaa3bbc447086e023c1d0894712ae10f405a83ab12ba28a41bf80670636253c4f7815502ae1ddc014803f13a206ac52647778eee0d74526495d80ce01044cc8367092a0cc24a7c94712ae) (ReplayFast.packedGroup 6 0x2d619d8445087602d2312c33b088a10ec4c084b3819e0eaa1e3c5270cf20a4c19d80bf088a10ec1e38b4d0966293c4f684b10c4a2b92259c293017e24c21e3c2930a4e00d405f84b912622964149814b017e10d42b684410b9212cc52a83eb134a0c9c1ec8627124a18342cc83c69263130c2578930936b111421d8b4c931b15c44f044c784ba131a149c293144d19e619d8ade8c270cec19ec44519c90a4e511814b017e130c19e898d00b2184c33c8293140207ac3348a2a83d715c425c81eb0a050a4e05f85430526135a19ec4c3144602fc5ba8a01037206bc2a1894913c60a4c51884d70ce632d419e805d07da26d40a287ee96eb0cec06889490362278c0268ade80b3016469b4b4d809a0eaa5a4c3f915bd12ce25784b314a92b9601a8b4893130a4c2618d0092bf340402e42138ae215b410989888297111421a839d00860e6a05fc95f029602fc4aa8a3506b228fa4afc0bf0296330c4a8835b1465052e0a58061087602fc22283aa92b713ac02d468d93c606bc500414b869e052a243c2c3056a062c0c884b903f902fe1a78487169a02fa243cae5069e121c513805b09d61a260be84bb0cfb19dc336c9ed035a2832275c445086a053459f83a0890f2b941b181b1144605f425d867713d1121626c852909d502fe4aa80bf095a257a05fcae5129226bc267895b02fa12ec33b893f069e02fc1eb805b06ea046c12e8033039a25543368485090e2544298895f0ac61a3433e84eb16e919b60be8ae5129212ec33b893f135e133c4ad896112aa05dc1a780bf07ae26bc25e811b04ba257c2ab85630d1219b426c8b7592b206bc0a6894296df24fc0d7894295cb2b941ae8361069e2d344a84ae595ca25541a78b4d80ce052e01f814a95cb0d7c51f45ab806216aa33bc5710ade0c6c572439f873e19da5a5c353006d2d261c28326945f013c3e3889102d620424d7c5710ade05f418c84bb094d0a4e25784ad145d00e601c837d135d04460888293022d2d1e171816096870b84124830e87ab0bf41ea468f86de1a3a59fc1e90065271e1718a12937b0ed4002406580ca3272314c01b1379120e165823709ca120a30ac251138d0dce0df86150b890d5604a856106e50b061aa836106b62fc20c6c18b031a0044246862885670b0401584e1056607f22d6c2f30b59175e17485d6963301a46744b17836a069c5ef4b0d8db605b43604b0b902a05b43e54b0585ee1bd2581c7bb02da2012580c2db0af12bfe0b886bc95fb201421e881495f721ec21e8894951b2a3438249398cce0b4449c4af98836103c1a64019803200440594af78e1205bc36d4af588da11ac45c4af3887611141d74aeb80e20d32572c4d3094d0d565fa835517f12aa62bd86a305e22a9e30c8308954b2aa45528353154d2b8e246834c83f305f40fc4ae18b7a09ac50689430362277a56fc43b088a0ea2086c2e702192b2e49a8c4283f306040fc4abb8972140a551c0bf01bd2a6e1c28aea9067114c227844d10651e06227844d0f0102960528028932f12544cb41e1897207820e7c48d039d2a6609680ea951b05bc36b4a81855a1652530c0870076036252bc88b02de202a027c04f0f7a05b4403404f82e2013a21fc4b7041d09b621f8a5684d709b4135481998ca206416342158152085252bc859044e2112378c7170e1a1bc213dc2f304f5294605380dc887f08b421f49cd88d60e424cdc4670749264e2188540925b0dbc0558c9091cb0bc445e483d855a0f52105c20b04fb0bf44e6420b90ea22f413e82e3107a0a3c45d827d05c61fb426488e5109e08d410545ef8b2e1712105c84f10c6220c453818705a6082c0df84e70bdd24161238c76907b029c123816118ee0ae40fb85c183fa011c2ea427d84fa21d2105c2350a1a082a13ec8bd04fa22ec2e0828f110624b425a8863045e14344cd427d9176170413e47fb830e08d458a427d925a09f442745c1851e0894123824111760a6447285c1107a237c3fd88f1120a061c0df8251132517062e088108bcf143416c85e6949b00cc0f38ced01bd290600180d68bdf17bc0ec4a3d830e08d45c9427d830e08d45c9827d0066079c67680df113117064278863030e06fc2e04a298b8a319c2fd4a2584a216c2510cced0672058250ac4e509bd26ce4d988829427119c0b349b393661f1a081c0ad02060582507c56101f229ca4e7c2fd139d096e12d82c68b170bd42b2858b19b209ea1f8c2d508b20fc2505c1511021266e6088197133527ae234810313d5280e625843c93ff0b4404a89f598a632da058c2e9016127ce0d88bd493df0bd42c549d381e2274a133c2cb04cd27ae057816293cf0b442bd492989be244246ec0f714c116c60df82d30b61097e2f885b104be076244cc8dd09c6226246ec92911b9278625c84fa932703c416a81511326098a4eec25104c9122621784888acf158422b80f70acd162e237858a93a703dc41b49d185ae17ea4e3c11d138d273e170830e932717fc15548e59326239417a88f0938f0bd42b28cdb087927160fb84b9007e06422c3c45d01f2161a4e0c8f50b36240208dc04b023526fe16681d889bb0b340ee43b389ba0eca4dec011022126ee28e8d12925313a449449b78b36237a4d9c11d11691ac6358821e93631dbc2cd87988b1715942c549af96960ef24d6c59b1179077e23482e703bd)) (q (ReplayFast.packedGroup 6 0x21c03080ab01b1002e0058007008601b40188a350d120534527403180da001c021800b006228dc0a680588063001c018817d000e12ec33b803500db001c021800b097605f44ac894d029a01ca021c00b000e010c0a689590016001c0a689af149e01b452e84d1028101b6003814d001612ec2e489a9167e261409d80e080870cec2b88007063215bc25d8b4900862834021817912a900d601a811a8087001c08d803516dd002e00389af0976111421d817d0016010c0368955128601cc1d484d1043901ce4a189550cee0872036c0070066138416182b5008607f40398445087601b2039c00700660d9c055805a8087001c27580550826256a018c36512b5002e003800b006213ac20980548063010c00389af023600c426880348087001c4d7803109a219b201ac07505860b1415e81b915c100c6003800b06ca2b7a005c007088a138402d8033086a02ac1d040078016025c5488073042205f400580970cee12a40218035000e02fc0a58a27141a00c41be83270a7a0f0a0a5c17d0016025c33b84a9008600d400380bf0a6e052c2d58c730cea06e450b84c109ad052e01a81b91401025e0218035000e02fc04b8a27006212c41be83270c4e18341e0853b14b1025e01a80970362278a04bc007008600d405f85ab18e619d40d88669098227da021c0350086293c04b8141836227c204bc0430016050452e80730cb6025a0a0c04300160b0c15e8507028227c45488a5f0086002c0a089f11522141c10141418086293c0d88034808705040058007029605f402184b903d619dc0bd837f124a26020bdc17d001612e433b814b03d61a3451341418296050451581eb012d05060058035029605f40a08a4f097207ac33e4179835a27b20a0c0350062001c2578ca918e619d40058035000e052c05f8097036207ac4f880730cb6003c52e84c10a62135a04bc097001600d40be8a0d142206c425c867713bd025e005831b006a052c2b7817d037206b452789ed131a084c26984ee801700d40a5800b146a025c51b81eb00b1025e0058a1f146a001c01a80bf088a10ec2d58c73036219d44f28b4d011628e201ac007001602fc0bc8a1f129a28d401a8a3706fa14dc04b897907860d1204bc0d3001628d45028141136a2b7a01ac00b143e12bc003814b017e010c0f5898d042625e45028527039a00d41bf83450c4e31cc2e58675012e263c0a0804d147212fc26b4179829605f40bc817b03d2256425c81eb0cee2dba10ec1af127d05ee0bc831b000e052c05f8571058615bc15e817d149e289c4aa8043097207ac4c08677094e28341bf89ed099e294c10e820706d223a20bcc0bf02f605e2108c65b0407084457941e9817e05ee1b4814282f3001c05f8955129214dc1be8179073e19a20bcc955098225820a0c1af13c901660dc8a04800f002c0be814b146628fc0038a43097207ac33b8037941206bc4f44007801628cc51f8a470406073451184af125e02fc01b89e91a4201cc13a8a490aae13040038a450cb6282429c84d70ce61a442b583ed0d4a0da40dc8950800f13042ab84af06221364294808b0ad219d433985850b0619ec639866f0d2212140bc800702f615ac1bd83830aea050469c4037801628cc51f8a470406288c2578311017e05dc2628037091a07a452284d9011619d402c866e83d328fc25780bf04e219d46398ae512fa07a40d78a0884e313142b8856d09ae149c29c8525047a282201bca3f098a05dc2578311063602fc2b8856f02fa17242538a491342133c2ab8037188a2912101c14b0426290c1018a46842715c455d42038ae6292a02cc5571491002e05f814b0526016451f84c3095e291c1018a430016084c4be8ced04e226845a58c730cea0cf4504853909ad0cf619d8445087612ca109c14b0526016451f8a470406002c52184c3017e084c1388338842712bc5728c730cea0e145238435088226841f583d911a6139426b4203817e010c25c81eb141206e44a8803f0b92121c52484c71341002e0e6829300b228fc25780bf1486080c52284d90a52002c4be83850cb22b92005c059148628fc1018a4509b20a4c52384af09860c4c05f81e9141206e44a88a490aae022c33a867318e619bc65a803700160d0c02e85c313420fb44dc899102922c62101c05914860a4c51f84af098602fc101897d03d228240d7853913d21344524855b12be26e2101c059148607341498a3f095e0cec05f82c3088a0ad421d808f006a0e1457281fd0c4e2d342e589e9036225440688097132102d606483aa80b30a4c05a837d06fe016452780431301016602c8679052602d41bf893280b319e414980b506fa0dfc1018527029602fc0f58a4f130a033c4ca898900b1080e0a5833b088a10ec4c68a4f130a12cc49940b5829602d44c68203149e29542b98a58840702d40a5833b017e0cf4101891f06da034430942038cf202d419e82130296263419d8445087614dc4f881b10406256219ec14b016a263433c8293067602fc19e804d12620d143118627196a18342c883c10a6e27c205ac67902960f1c312804303d6260405a893112cd24ce19d844508760eac498c04d124a24c44ef81b9019a24fa498c1b1035e03344a1492592e606bc4b74625878e19e419d8445087615545a68625016a2494067896f0362034449949259316259c0d880d3126d) (q (ReplayFast.packedGroup 6 0x1fc01443c389f613f40f68c84865b0d5c1de8cc51a6d02be19680af07390ea61e4846b07e50e86230848080bb01741f78d08802f005c565439b802e20621b9c01712690d5600b850e867b005c2774331802e1442193c01709d90c7600b8c7e8637005c32e4319802e1882161c01719a509fe00b84a68053005c01440418082019c1b3834d197601e4198426180ce105457c848d1975096e1e4822188ae0d5210fc04106650806272888483e702d442741e986ba050a0e5ca59039628ec52581db86ae050a0e5c00713b2111452c81b5035606dc50d89fb12ca2de422184d30402145a0d2c35f028506861d0827f1909056e0ad884e814b061c0ed409d802e027405240a1802e02843304147802e12e40a3418f802633ca0bdca57114d056e3ff816f108902d63ff816d0f6901ce165867e802f01cc00b8721081e02d200bc18f0e4e005c0bd871d016a0cf43c0846b03961ccc2cf81a108fe056c33383e50d46025437d41a1802e02d419e84850e2d005e039801704c1063e00b870882f7105405a414d838a08f4110414b877605060bc85c4816b02d4393801704b502d600b85d1016904f6239852e803f10d421d8480802f0a640398727161a007c1238017093e124c05387ed168e13ec2e481fa817f11b42e240178532007c124801f05c201cc2498017061e0a5415c81910282025e05381f680a31664386403592ba06a40db8be8804f0bdc1b940238192087a00fc01f00e6014200fc33d093e124c28180730e4e04f400f8023006a025a011c3c302f5007e24f84930a06052c09e803506360c646128c31183230ac1a9801f017e281c5ff401f8926009c00f8017004609040d0818f0d29052e2708035029a15440a5414d849a052a09ec03506360c6466f83ad027a31b4066836c827b01cc1e38726817f00d424f8493159d01ce01a8072812f09342a8404b86ae0d8c557403580961c9c01a84630902012c23887268117115c1e480f706a900d60258727006a010e2308cee806b010c02587270116126c18d801f063202fc12484b516860be40d28097027a03340a6855506da07cc0a1866b006a06ce0d981a7036a2a720a6c04b0e4e025c06683a900961c9c04b80cd06360c644ba413d80862d0c12482b905c2124c00b82c2817f022c24f84930a06010c1268554812f0c6c18e8cce8117012c0f48726809705342cc808b0096096a045c451011605342368507017e025c01b8042812f2c34025c0430096114409e8299012d04f6021851d011605342368507017f05e4582858881170e6c0a6846d0116010c28383eb076a050c28e86f505ee162435986b50d46177c243825b161a1b0412686f1014e0c9c06e8b47051601d4076813d081a02fa243c3eb090b0ed4220c41b02850fae0458716873716640a642c383ee0a540c8414d8086012c399411197262f0c0d78b808117022c19e86da812f16642d287748117056423d8af700a30a640a040438222014404b80430e5a022c38b83b70909010e24f849309c213ec230802b008504460288111029a0b0a0adc45108fe199c35186f0829b05340f4411180a20b0c22083eb0736127c2498027002e0c64011811109fa33bc23080b302962bbc59c8c1902b61b8c3738323090b105c0a1444180a2072c208872687d70fac028439b80a20e6c1f5c14d05850e6e02882c300a21a6c0f4c419016b07a436d40978e4e072c028c0970936127c292849306360c7418c80c904de0e74028839a812f126c24f852506360c7404b84710169025e04b87270936127c29280c907d60bec1208c7702862c341fcc08501b50fae39381430836096a1e3c41b1619025e04b872707860c6c18c8c1b184e0d4c61743c387760ed43c443c195ae2ae2161c72703970b0c0e5825b8d8205c438440bf817e1c020e5c2c3004e0bf40af856d093e128c01188c9161a054c1718c77048e0a540e5825a85870b0c025841b082a103c0a182990e2e1cb41dd844f0b42138c390871d0e1211ac49c8ca48587012c23d82c3053209821d4c31b06320ea455f835307570d6c55843a986360c64609805b18450e7e0c38002870b16944a94271860609c2025c31b063a11e4025438388f214941d6437d814e0362193c027002e0ba4193433d863a0c6423480a907390c9e053899b022a0582161c49f09260c7418c846901520e8c1d284fc821b02a408642c1830e2e2a149c4fd01bd09c628d8220843b299453381a714c5084e234887c842317ec27186a90c220e2a101c2d10c8d07ae16b8c61012907a6384816b0d8105ee3bc83b90ef905e6650847e829b054c23180428297052c3c484e90e81052e27184e50e750506586872681c30b8434b40bf823a1c8204bc49f0936124c25180970f2a165c3cd40978b4216643cf408b88c2245a039c4710d3901b6238844880b70d844c140598c220e1a02ac2df061d012e28c83a8808715b42398c5e806f0b8c121403585822a92019c2db09ca11442bd4031876a295a005c22f0a8d001e0058007135e12f425d8319017e15c42b7803307f200c45238a45095a00d404584d7148614cc0a68a08806b002c003811b148e00c452484ad0aae12ec12e86750d16158c1eb8055197a13ac4a881b9141100ce0058a3f001600dc0188007001627a44ad836b03622542018ca3f0017001c019804b00160dac02d895b029e) (ReplayFast.packedGroup 6 0xd32020c0390292034406981f5094212540ea8293008210d410d429389421254217821b89fa048a0eac4a1092a13fc0ea4041893a125428283c70246037c21b804083eb128424a801502fa275c00184a9178607d40a38079066e0a4a0fac17d000a128424a84ff1792147c29b87868293125401c84a109fa052437684e50e5105260bf817d17de2f240d48ad0807300e40698516807314ec06b80390aa2157429d824b02fa0524233826f03ea075428f821b179507562a381ab185e2bc40ea8c3c8a8f05fc2a341f5802a00743fb81f48293058c00a801d004a34740a484130c75157612589968aa300e40a9853b093a12541b780a908d2048c1ce854b0a2e2bcc02083ac807300e412685298086111201cc02104960054059803902fe05f45748ae703562bc201cc02104960054059853b049a127424a817d01ae157421a8437091209bc2a580410aa2149c01c81ab185e14a461e403982fe2f8c5f78be917b62a341ae80388abb093467784448ab71cdc37080910ed5154628f87128a8f2fbc5f18ae903ab07541c087388a77034428b452987021c4a292c2db0e1a13a42df451f800a2b9c1c08bc88a2f05fc0be8035806a25745c081b11785144623484448a1f16942d0877089a313444d844ef8b4216643ce44ed886a10dc63244eb8a3224ea26ec4510b9e025226cc15305c6060a097c295025d134e0c0817d05d207fa268c5a50b321dca267c6310a5d0f361e6868e847f08fc63144c7812a203225fc15506360aca08dc11b01bd09ae17b826a89630f942eb427384e604ba041c007010502be23480ae80b70d7402d4169845605a2249c24b092502fe2ce80be8953001c4ec40338b4200ca12fc2d304bd09ae11585e6802f0b9c00b416985b605a20abc00704d5047e03c811f02ae05541a5809d00520cbc65944a788ea26ea24fc2fd0841126e0978444892702ac4a042c7844a04420c1c181030615b417e82c6812f0ba404b448b8936129a15ec7710b421dbc09785f904e5087615e8704822f00540128116822305fc088821d17aa06ac604421d834e06d45f44117822e0872133c25104cd121e2cc843c87d7157c2ae848a870b0edc0a1427388e6106441e8015004a060c0be841104e50be618284a8857b2b7436b42bb84a2159a10bc4510709081e10383eb0d9d081e24984b10ea9009e14a86ed057a121c17d82fd004e1d7c103874a804f0b6c15e812f004e121c17d82f90e861d1c1288187042e0aea17cc2bd025e065c10387590b32089c0bf8bd4857b04bc24382fb05f20bf40be87350ece1d343a28763044e061c2cc8b92857711442cc8b00840f05fc0be8227032e061c5b941d1830e089c5c94027897e114424382fb05f20bf4175817f02fa1bb437b872f0dfa1bcc16d856108da166412881bf0e32009c10386a10af6138415d85890d6616c44ea81d114310aee2838550840f311c30585891432081c4fc40278de61cbc37684a1093a125427e85250e52009c28684e514b5009e12882db05d60af415d81bf0b62009c30586b30d4210f424f80790f2512fe097872284f3065c13c4487890e0ad418744bb89761cfc271873889671cf42d0873e890f12cc18782df05c60a64270812f0aaa121a25ec015004a052408744bb89d213943c344a382fe05f40d681b916f5121e25184870dbd128e25d8025002a043c250849d092a12940be84a30da61ba43ca80f10ff5128e25e816d0dd6168425144bd82fa1b542d08a3c897712f436e44b38056319416f82e3096612ec36e812f053212f639e816d0d8506be5918b27035e2cf225dc17f002a00940be812f0532043c25d86d30dd2061c0788b15162606bc58d44bb82fa061c088847d000904460bf817d022112ce17182df0dbe04bc14c84878eb205b4362421d843a12cc37b4445951a1c8a10ec21d07d604bc14c84450dbe1d640b7874e888b0a6407c8a8d0dd10fae24386c4843b124c0be83eb043a298c0d58a6e87d705fc0be8b1314ca06dc590421d835206c458d412f82fe0054012817d083212a4208811507d604bc20b84bb091e111425e84930ea201dc126821c888b12a400a80250832104408a848f092a0fac20b84bb066e1d543bd86e500ee03c420b8444897b03dc2594445893a0074204834d088912ce0bf817d0ac212cc53944bb892a005419b817f02fa1b1436786cb0ac2010c3668323156e2f640d48b9c890f03e435d412f883212a420883eb002a009408a812f0d8a1b3c2b0817f02fa121c2308bb10d76283c07c84b3963a06a459144878daa128424a817f02fa13ec36684e317d62f140d48acc87d7005400e83ea825f005420c801d082e021c00e849d083212a424a8411002a009408a8417066e10241a684b3025e050c03b81f10976121c3a6875f130e1d5a25dc7610f22261c3c544b3851e12a2258c0f10dc912be35486ad0be6187c2e384dc8953174425486d702d61c12254c4190d79129e3b885970ee5128e250849509fa05f436f86eb09461b740c38bc88947139436e449f8e7e1c343c3449b8b36168c3ce449381e603dc36f448780ee03dc222ca6b14d20d4c537443b86461da21f5c417010d0f1e250849509f9086e3a985610efd051e23a83470a09032e0e2821b18c6051c0fb408d838a027c065808c83e311cc1ea41e58a42147c13f408383ca07c4163407f8106))))) (q (q (q (ReplayFast.packedGroup 6 0xc6e188831706350cae23384511336058c047827e857b0bf414141ff8db2061439881ff0e3e127c38341ff85f207fc15e85af0e550af61dc82bc83ff1694228871f0e2a100c38d81ff00721be2193c24b06f90a4e386822913e9016602c864e8487032408f4185830a1b6210dc2e902c1061619582430436111c44f8327030a11441494327830a0ccc392421b84860cac193844b083e108c2288c4f04350c9e19881850e4a041407683270b4a0a6438343318e3606141988724866b0f6c65f84aa86630cc419987f70e0e1be42d2831c8667023c053827f86220c5438386ef0e2a169413f433186220c545d88b47085e023c05386ef0e2a13a41c786110d5201441ea8730843706143c6821b0eb50cae121818508d20a043f68c4f04261c9407687070b4a0c9e18b871b04421be218ec45703fd086e1888317062a115c2b0821a84871afc17c82430632047414786fe863305c4383424384860be436c8313062e11ac1f986550c1e05c418883150e361c1c23384510fda266c63687150dde023c274838e85f30614392429388b61e12121c1850e4a0be41eb83ed030a0c4418982930632287420e83690486251218cc3d707da061420e82f905260c4c18c8243889a0c4418b8313027204ec12183a886330d941b5894a861b019c5718cba85bf019c3524293889a11bc1888317063a0a4c32482de861711341888317168e03b42cc83dd0c9611fa17cc18506220c5439286d90e6211ac0b8844d0e0e1fb438a82f9061a0e1c27484e306150c360c2872507720c6217cc311062e0c4c31c863d0ca619341f982df826a0f72141c24d18ed06160c282df03e21cc20c2c2df061a0c4418b832b08de0a0c0a88459063a19240c283dd0aca03e437f828b0df10a0e0218715064e0b7c1868311062e0a0c31e864d0db2118c3858bb085070be416f8311062a0e2404782830db10cae204871e85f30be4193c44b19dd0be620b870f19de0be42308715076e1cc416f831993461caa17cc46305f2102418c86d9061a0c5c1888315085a19341ee82df01e603e419381850aca1064363828b0d910c9e20484190da10b7e16f8706863b0c5c18a846f0bb90c6e22b83dc830b0c5c1898184863311bc38f430d88221c6a185c72b01c21bba17cc1510db10a4e18b8313052507fe1888317012a1584660418583fe061216fc4190ba21afc0b586d8858f0ccc107801115c50af6188831505a2116c27185a3077e17ea149c1ff0caa0fca13fc70d09d209ce3548611071d090e32a83e907b908fe04280d6843b138c46b421b899a10b2103c4c7100507fe18a83170bb107e617480a7047d00c6018814283eb0b3456a41e5802a043c08a809f142506ce3408683188e1a8c4ce418389b60eca004c009097d047e004811e80ff002403f418180120792050c00901410276004809c802f002400b417f80120dca0bec00906a904be004833c82230024198404180122662015c009064d00a6004831c804f002418d402580120c6200ec00904fd0056014800980820a640fa81110012010401382e103f213840158183002a060400e802502fa04bc10e828f03fe06cc043809704860a54379810f032e05fc209820682ff05fc0be8b13036a2c820d9c12f0012010401382e103f21384015818302220874121828f03fe07d40bf817d03661bcc2518197150904be097804083ff1d9c2cc876283eb010414c80090082009c0fa817f030205f42de8097019a0a5425e801d002a05f40bf80090b7a021c20684130006081c58f81ab164901063828041060e0b1a020c17d02fe00242de8015003a053c04384170081044600481108083010438241f5801206040be8d1f004d033e4e580cf17ca06a456340cf836e06ac54f404195fe1c8a01cc2e7042900860cb8b568013128424a80390012008427e824704e50086004824d0496008401c84a1092a140c1ca85af19de1342004c009049a01040ff80388013010401c82250436087412082470b2613642598507019e002416482df041616840af87490dd61d743b281bf02a216b2067c0390082086c10e84790ada0904010849d003a0a4c09180d3019e07d415e832b093e0d3215ec49502fe005401284a502fa0cdc0a38335072e0e4a149c0390082086c10e82fd061a13b20ffc4d1022f14642a640418042125400a8cdd19dd008600a802103fe045c125824d05260af423d8cef0ba2117c05982f900821db439b855b09d22bb420b843a857b045c12680390b5e1342149c117049a07fc01c80df0086033c27584d0822f07fc01c829306de010c0a486b7133e037c139821d086e034c0c182df0416045c2d0878e852707fc01c8273061a0022139c48b0436174413940098072091c25d80090306087400f830b18c9087627784a1093a125425287990b2e1e5210dc4a1093a1254252850f12ae1dba0ffc1ff0496091c01c84a1093a1254252821d09f6122c287846112ae0af20ffc1ff132e0e6410e824d0435087625084950785086e054852883ff128424a89970086321427e824d0a2107d6250849d070614120eacab9078230bc1b08ac4829302a44b440418ed60be43c1403982fe05f401c80d3006900e60bf817d006a00e4020824701a217940a440398072128424a84fb008205f40c081ff05ca134c123849a8293127400e8445043a33bc042826f0816) (ReplayFast.packedGroup 6 0x5840038047018a03940f24111848a0bfc0a982e9038a029c63183a9063204bc088819a829b0324041c2ff02a60ba40e280a7047a020c0a6437d8b4a0df224dc1f3009d125622c800a89170e444224459848a032428e80db01b2116456984838076021a007c2ff001d07ce00582fb048231dc0f94467848207141f9445981921aba226c2e3138e33840504449814e055a223c0c90a3a1ac21eac0c90a3a1aba0f9c49f07aa0d1c1ea849f001611ec0b68815102611b41dc84b5072207ca222c16d10290f5600584b504820bec1e1c0c90a3a0cf60e480b381b2036c01d80b2863b0bec007c1c51139002e007849f00150a0e3e0816d1015002e141800b11550a0e141800b0f810a0e2cc800f0016100c4518295051e21bc15d887e8017002c433800b0f6e002c14188650b3a0ee4236831d072220fa18ec00b001e05b4400828310ca16744cd828f10be215c15d829510a9002e18e87cb0b3211b4005831d05061f2218ec28307aa0cf414183d5063a0f0c007438d889e18b430b838c878722fc1dc844f09c6107442983eb037e0f0c11586a90a0e17cc3088635011e271c63688b308660e442138387064625b40a1441d93360a3c14a841c87ab1664236844f07aa0ee40a043d588da0a0c22283d30d5618b420188b106e60f52222c283001e0c744cd828f1162221415d843b852a21da18ec28308760c743e5846d088a1ec4005c3b909c6002a222c46d0f920b741b3443b82da204c40a83b909c61674236800a85070a0c007824d08760b8c2228295061e1f5c15c83f30f9a10345108187137a1f62222c00f050607f414a828f10aa215c15d840310bd10ee3db843782da2002215c1bf044e13a4179819704a2061c4ed85a88507003c1268295085610dc171828305720fcc5108355049a1ee40e887b4886f10ac3e585990856003c14782950f761e843dc82510b0e10b620187c28857003c126828f052a10ac171828305720bac1f9840d1442050c1da842d0b32214c4438879037e13a416d8227030e09444e185a8885b10b442983eb110e21e40df82db044e1a841288a190c1510b6227846d08fe19941e0cc4707821622215c16d102a201440185990576100c4064429837e089c211c1870a49107e3d087b907ee1f0a20ec8b310f20aec443440b85060ae414a83f385c6029c04b85c1168d0fae386885287a71c3442843cd85ba0b5c40143c18a0e154a1cac7f106461fd2007c00f07a605c43e043678b2e28a213fc5a304fd003e1ba800e861b168c1e041218a7a0482159c56f079904661ca811884770d9c1864157838a0bec11d82b305c2055a1f1c2cd095d002e17b800a87b7168c24143d785de21721eac40d02850f4e445800f801e10341da814287a3166448443c78b32244a1e0c4e313cd0cc611487d2864b03cc479400f801e05c402787c10f6e169416883250f9611b451487c906620f043da433185d2029c4cd824b02c203743e180d900c20cc4061817f0f710f063e085a505250c9616885a505de16bc3e48231062b31842fd429385a20a4a007c04f10b2222c22783c1001e2b6444a8403062a05044494315809e22341c88331108a21ac02cc2e9014e092c0b080d90186031c0bf400f9116113c23a83ed0b5e100c449888d09c60f1c21384250852003c17480a702c203b42068889064601641ee400f9116224c271857f0e06211428081bf0e1a0b6c11583c3001e1a8435485070a1218442dc8595070e0bac192860b0ab20c521e3c44f072211fc422866705d2029c30783e902c203b420683c711110f061e0837c878f0c8c21583dc87870b6c1158c48878316841dfc5af11250ece27188e083730ecc00241ad837206b45f443b3962e2f3c0d58bfc82af055c0fb400d891a00321d5cc01024230ac2998c30824314b429c8c2c81cb0554072402f824221b4318802f191507f62cc886683070ea40fe818309f50ea60fe84b903ed0e662cc890e872f166447b43958b4a16642d0891c869305f41a48d4287270bc4176888681bf0c8406f405d8996017200ec4f909e200721c7cabf00b60eac60940ad87a2150204fc09f01590e26226844f11450e0e2b088a286fb166444a4373876a32920cec51b03390d562cc87ca868f166419ec5a1117d0cce2d08892866311b426e432b884a088218ec5990b421ff2056c0ad0029040e1748102863721cc2b088ac862b0c5428584c10a91039e0738c8e863315bc649431785e222e2028c31700a20faa18bc0510b690c56028869286270f8c347431185b619c2185c58d0cbd0be635189e70aee108c12f42a185ee2892065c2e31a45020e63181f70196096404141b38366151213fcc5918a607d2139c9f50bf5086616885a304623122028c05105f205b40b7870705321afa091c4e1024507fe1b78ca6830b02443d640af88d2054c1b78475028e02bc22480c3018e0f4c00a4105810a0372028c1850db207fc17c871f0432041410984510b3209cc0b0808f014e014413f427384260b8c173832b0df20c7438d41058b3209cc38d831d0d7e041437c4273820e1afa10cc71f063201462288311062a1fb410c8051168d08663f6845106220c5410c8051811e029c38a86ef09d209cc02842198fda1c54636846701da166423683130e360c2c18d8219076a193415081430d4e0d1c037897684330c5c18a84570432)) (q (ReplayFast.packedGroup 6 0x311c2dd817308221e843e587c304221edc11e80c901b2023c1f887b9051a1eec21e84090f8905ce16885a30bf61ab430f86870f6e08c465b40898f821f243de84e308b6168c18680890f6a1e8411b809107c5022627187c7030a14040ac87b702e603242f484170b9a050c04483b7161106160c2828306161fa414987d286171ef4108c50d05a208641b383b708de050c20387c4830b0cc428087c908b6138c0c287cf0fd60b6c0df86990f5602443d689a70bea16ec30b815d08221f8c20b83d902860edc1c5418589c6116c16885a3061a1aa42f9818509c6118c20b8d290822050c1ca83b704223064047830a830b1ed40c287a084bf097c30c433187520cc43f443a9846208ac3e7439b825a2d6a1c6c61f196d0c66677899302f901860fb80dd01b20ea432b803f00c20f2c2e48015080e2a62007c00f088d0bae27a8554858305f42a9429f81da020a0b3c43f0aa90286173863701fe02840b3429d8a2604f2145c7ab0fc603e43ef42838b2e166c3f4427988b60c32138c00904f20a54138427982e2222a138c1fd049200240038171114a21bc44582bd1152022c451899b138e212404784e5006633ac0f0425598ce00ca124c2550b3205c41248255801222aa124c00904920a544454249800e0024452888b10de1854147887e83fb0a0c004c0090b4a029600480a503fa0954199800905fa1684003800905c60a3c0968295049221dc4428905023a14044288a2109d2061c5a7426385c6132212ac0a5001205b42d088128493168445b41fd814a0d1c00440a58b5e02920fcc11d10f5050611381d6814b050405281f906fa00220fcc009000e07cc147812d052a0b8c1478037049a28840fe859910f2214c4438187044e04745a241f38b3222e2052c0a5001106262b088dc82830024052837d01cb092420540a58b321112004c171001100861198850801708c440e4009800e0024010888f08d6002c24583b9077d008614a80070016008423580e5134605044e683b50772050c1e988770d5213a404585f3116211344e3819d011e08940524141889e21040f9885082230ee42e740e593460442010c295109a026415e88b709ce0ee438686a70d561934316844f08fe0e34212808f168e271c07688ad06360f7a004c14103f2001c005844f111e11ac0048893077211fc33286670c0e1a8c343828d03110026003800b009e223c1d2842f00122164072887b025a0474267802083f305040278007133621ac447808b111905060058007052a0504070811083e70ee42e789d0822305b42278099102611ac1dc85cf0221062643d811d10b2224c2fd829d05e609e2004c23d0ada0c0c12a81c505ca09c431780c10012009c0c4839a82830bf448240e5928e002e0b8800a81070b2c1198187137e0a9c131401781ca0452005c0170016020c44a800715ea113c45f83b908fe199c351841d07d5020e00b80070282020c236844f11260ee4447847f10f625c433240838282002c00b846d089e224c1dc847f0cca311c05f88590192020c24541e1846a02920a0c00b002e0a3c236844f000e07e41dc814108fe199462380bf087a215c0f083911085050600381f905c60504430824103c20a5442684e30a0207cc4394141877211b4227814083f3221445b843d0aca185408e86b510ee16dc24b85b3116107862248466801711140038af5002e0264027844f02da204c1dc847f0cca199c62386a300160a2c088c3cd0bf502660b6880e802f001c0fc82c1111e0a7c44a8319048a04441da814301921474175819d01b60364244854f108a07840018099002e061c4354111889e11fc3328c470222122a18cc85905d621140df8319044a1c341e086a112e221ea1e0c525030e0a34435434b8a2a154a18cc85905d6211417b834a85d70ba4053899b064e058444680c70186022c0bf886a8583013c0fcc007049a07e41718037052a0a3c63b82b905d62bd41f98a2105820c644338853085221e218cc31906971c341e086a08633210430a88428583218442681d110e507e60b68007052a0a3c40788151006079630a8804822300dc0888afa833b031c0f2400b887a2012003c00700161f02097c2f11155002e0b88007111604bc17184950016001c12088a9052a119c4378a21109214040c3823509ca2e2a097c283000f002c00382c10f7a04bc2cf85a70f9606743e4412f825e001c160800b0f7a1f2c17881f90f6a1c34356861f08b207d43e441f98f7a11b422781f90f92088e1dc85cf061907e623687bd089e088c02781f909c2173c4f342c1800e0b0424f83548583127c003849505820c643da41f3944207ca18cc7c907721f2c2368390858312d40054223876a0f543df41f3846a0b020f2c07d01b5066e2cc85a511a1060e2748850825f232400540078016088c00381f308f6125408c40c5848a0f9a003c171000d025e0e28096811b1474097400783e6002c003808d112623241dc844f15b211fa046c00703e6113c005819d15b2031423f4007800e07cc24d800b033623240058ad90806223423a80c911260ee424584dd05d20714053823d011a21ac0c18161069605fa0cdc19d112a2b643328c4710f60bd42c48507025f091406486b0818b002c1da83d51111001e0b881f30016126c24a80070a02224c271869e800f0bfc17481c5014e08f414680970106) (q (ReplayFast.packedGroup 6 0x16940b941cd80121f120e5c1a903762292052c90b052e02943f241c385ba0244274870d0d5217cc44d412388d2052405488a0820b02ac1258105024507062d28332837b05bc40741bb83520a5c00341a988f60a5c0bc41a180f222320cfc4750bed064e42a82970325065622880330776173a0c9c19310a902c60d080b083270a540c985a510b1064e3db827102fb11ec0bcc039145d05de40b8237104504de0bc843c8223044410e41318b321f8203cc0790802072a091c0ab09ee2a8c249400b8452002a08dc2cd0452075a08bc22d030903d605584f70236124a077c5011715034e28d8552811315f40ec405187520144448401d925a0acc00e40838be61aa462c406b86de1194648868519090146028887480c3195c0e380d680a30b2c0358051044a020c4728061047a02ac044830c81030c84642406180c2020c472808080c30894028806100d6020c47288bb049e0b2c0ad807309ca09fc0c381eb0c3218cc41b84a90be2112c1b780c90486078404783148107020c11e879700a2020c05582cb00d60894184808983d618642f286a301110206427805108d2089403582cb061218642fe85f100c222ec2728080811322bc40884650246235a041c06100a20aac127408181520a7c0b1407588d20682035c0610b4622ea030c8751122092c42785af11ca018411281eb048a0b4418686190be201440c3806b037e050417c808f09c207bc457406b848a218a030c5af050501760d48a95177e06c45bf405785f21862028c05d00a2091c427405180ae0144040822500c223ec47a890105a2116c08b8aa880c3014402e805701020894030823d1132235446f88cf05ae01aa030c05100ae02041128257114e0b5c22d857b0d5a187c186889080bb015c0288081044a082c0e688990a020184099829b00ba2f240c388fb11ea2404098806b88b62aa202ec33906522d0461e8ad1026e06c45b8828717dd015e028808104160462028c24b109e0894040824b049a091402e80d301a2067c035838b0326239416883090c3617b41948075030e06f40dd84c5049609341228187044a064c18486190bfa17c4148808900a2147c453405182ee061c11284e10106076458380f501de0a9c0e181c100ae0144132406b8716064c47282d106121864351829b109e1c3414e405d848a09341258081044a05f40cf806b050e083454881950716064c13a829100ba02220c9c8cf030e0aba02ec38b11ca0b44184861b0bda213c0c381bb00ee2eb45e68b5100ba2f2a035c24502fa01ac318854c82fb01ac125819f039e064c676817c855f233c1ca890c82fb07542a6817d0285073e01a819f849a0204141417d82fa0db2035c2450496152c0e7819f1522327403583ac833f067c12581e70a9609340408035052202244e082af081a0efc467891b120e061c03b8a930b022a5a1dfc9b7077e061c03b8005151e0d745448403087d0abe040824d0496079c01a89c1033e0a4404482af1122073c4db83bf0782061c03b834d000a2a3c008835d0cc62a221e0c9b7077e061c03b8005151e0d5c54543bf8b362482157c081049a092c0f38035033e0a4404484e108260efa104c2af04110efe43a89ad125224520cfc24d0102092c12281e7039e067c01a8283935a22420d5c0c7050506a60d481ab036e2a820d4cbe703522b22040c0810753093410543a3826628ba1cec0a7145d095e45d84e3114d045e27188fe8103020408b405d8aae017208bc8c9049e095c08b439591ce06fc292438b919a23ec471829311e90a76486817b07ae07ac14e4379909e061c43a425784ae020612580610266057c14d407d810201f400a42578b5e14020e4c1c9047208b447741c991ce08bc48c4023848a147401140c18182072207ec25701fa180a06acced06520352150c2a10d650c5618a8a4086630b644234319865e0e7218ac19303ce0e8a186c309196e0bc447842ab88f2032415541a188ea02a40a9836f015e0682155c5231a2509ee12885ad05561604304827a80c3018445342e1847a071425842b785a20be4553429d913e248a030c89111760184178857f023208e4168831484d708cc319421185a2190a0e3c0c7002906161788a0280c30184448417d874e035a030c01900c205f427188ba82fb22f445d86870b4608e4168845b05221c44319416785a2116c3194061917a22ec464806081d701ec00a40618a0222642d1824f0472303a013c1c70cad006604480190f8e1f04126855308220a542e8818516860bac15b83188033006420487c6803302243e38019048e17e41708417051e0a54208830f19de04b408982b7057210c40758061004e031c0b3826e803305f43e384170286174467785010032032410887f30fa21ebc13587da84231f2427183b70b2e30d20bec0890f8e07c43e5408981121ef20b3c48905be036a037c06f06f2176a044c7c10f8e0224108824b082e10440b3817d0b3616bc3e5417d88221f0c20b8143064610243e2824b05d616bc3e58c210aa615940be831904b21eea108c7c7042202220b9c4e902e61c32108c417082233bc2e884090032031c10887bb053a1f2c2cd87b50f8a0c2e4bd870c853b0a7428c8283869a337a108c28d030b107c3da4019891209bc352801900ce035a0b9c63f0d5102263e380890f921ef43e085a305a217e42fd86a10d56) (ReplayFast.packedGroup 6 0x3b400a8031033a0bbc039419d90be02542b086a70bfe0a44133885680632174451823113fd0056010886f10e221dc27182790d521aac308862d004e00c400a8143018e08fa044c80700f6295c10e8089089e0084343880105de08c414b819d0596190a044c80700f6295c10e881501120bc4039c0730c321a8c13c419f84a2162a03dc0210bca201c010819f00f606ec2f2821d10020bbc118880d03d600842f28089852e200a03dc0ab08ca24b40b98c85013a01ec19781e3011106ee0cf86870041067e01085e5100e0084055819f0bca0b4440a821d100202fc118838d0d71067e11e833e81bf115c06f418981ea29320c2c457031105ce23281ee814b049c0524165818e067a04bc23d012d01be12e806e828304cc124409b826609c2004c3750011009e04d8026824f04cc0fe411b90060744400407b813a01ea035c36f08ca07bc04e806a820f0cac26e40eb837e108a047c2411a09008614c8020806703e412d40218042211401984050042023c44640338066008420d80eb02860ed41c840eb88d6223a047c0330e1a1aac31686a90c2213a4018844080670084075888a8043008420d80eb1092113c050884102860ed420a884b0ac2025426e83230d4e10942664021814200840198021089e0b342748233030e18cc15285248067113c27482cd052221a411982ed0c6500c61da844f06460dcc2138386804303ac0508021080a21bc45181270d4e17fc2b082cd0466061c13282a303d50086018814102ca0ab4019893d004200c40a081070ba6023c08d818502e62192010c0310282041c2e9808f0066046c102818507a613a401083e2830b00c40a081070ba6023c08d80eb046e139c1f181d6823703ac050886f006200cc0a081070ba6023c0c28187040a217408d82a8830b22a40eb8237053905060758141114a12140508141063630da0a0c033028211ac2428390828303ac16680a110de228c09385610d4e17fc0c389dd02be21fa019c03101d600cc0a081070ba6023c0b282b1055a0a440c281730e1a1a8462381bb113a21820ddc89d10ce121c42b4185859a2294455887f046606120a0c0eb071202840a081270d42311c0dd88b3115a121c148888083772bd407580a108820dcc437812f0ac208cc10141418cce1a8c093c70d042e0e0c4374033882a00ca07ec291110900ce57a80eb0a02049c01980fc824f228c40488b081fb0e2407e88a906e6110207ec47f07761102019c389059a199c351803281d701fc01840df8ac2025465f83e081130dc407580d680ff0854158821301f627ac05482810cae018403f81228067028401985790376158443b4031806203240448127028211ec0ad8a5703862162044c0310192049c0a88141014211ec0ad819d10b202242328405013a06f407e81ef0506088c1508256811311ec0ad8031019205040938859037e0b64050819d08a609d407c80950ac21a9c355864d0b760884047826d030e02241f084e101bd049e0a0880681fb049c07e414182de05020e7c1bf0452108a0a0c141039e088a0a0c5af0281073e23d815b014200c417880c9100208a40ce81eb082a20320a0c21d00620324400847b02b606fc17782370142067427282b68063105401840c1830e20a2059c44f039d00c6018829f014211ec0ad819d14ae201c1fb827480630a7c41980a108f6056c0ce816f04ea0a9c01880b3100208a44ff40b38606091428d833c806302840ce847b02b60b4c52b816f048600c44008229037e061c15486190c3a17c4316814103b20e0423f4031848609141fc803108fe091411182f10486199462385890a0e1ac405982ff01810a9e050829f14ae20cc10e83b9054e11fc235840f03790a9e0b786670d46081a14fc29f054e13ac10e42a788f6056c207841b037a06540a1429f853e02840ce880704ea03e4207825b03790a7e050847b02b60674111827505e208cc0f54221900e0fc413a419d90d605bc401417d859606120bbc0ed0441002e005817681430a5c14a847b02fa09c4003829f0f6a1f143e08a2f08d60974037824507220ed40a180c90a3a067424480a0853f0a5c0be800704e21ed43e487c50f820ee44e6417d852e0a540be419588d6065214ec4e507c50a0e43d816f1009088e111889484eb20340b7888c84af2bec0b78afc848711b456c822382de205210ec81302de224a0dec1bd111d064e1388192841b0a5c51741ef82aa0f3c0e5411b945a046a0ebc03307a622a20e6c3b311b1064e0c987cb12f61eea0d6c5a5078d064e3e0870d0f69051e0648146818716941e840a588a6113c3d7407d92fe06b44f98c0880df02940c9829508f605e40e68451009e125c173846b0f7a1f043e185a50792073c3e4806f04961ed40b9870d0722023c1bf86a702c21934385406f88f605e422887bd0f82073c3e4804f092e1f0c173806f0f6a029c0b0822d01da03fc0eb83b5064e03740a180c300f9075e16885a508fe199c1f486a307ba2a6c2bd406f85a2169411481730722023c1bf806f076a037431589fc839f169411141cd852a05c423d81790012222a04ec46506de031c061809d063200520e5c56d08f20ec20ddc8b10066212a04cc0990f8901ae03583ae80f7036c06c807b0139029614a80a483531f240b68812814b064c0d481bb014a072c0e6816f101e0f943fb884d011e)))) (q (q (ReplayFast.packedGroup 6 0x52a012c00f004a00dc030804f014a0166003801d00b20282027c007003a1e840358099051e2c0c15d804f101901ae0108815051e0272030c00701121e84010814100de001c21b806b013201d412680f500c202d203ac021102a11b400388130b8a1acc3518403040d01ae0108815051e01aa01bc037004b00940408007003a085415682b1113a001c00e85e5108a00e4435821301da085415a80a9013601d4447409b9126001c00e825b032a22340ff814281030094007806f000e020404d87de8103001c00e85e501ce00a410980ed08d202a40a980810342223a040c007003a020406f40e790b2039c0108ad91126211412a85ee81cf008444a400f800e003a04ec06b0f4101e612080c9011e051c0b28a6080d7001c0f2404f80f20554162809d023d0086010827d000e11ec007817900390086003800f0042013c0b887b8809f008413e886a8043008413e8037800e013a010c007003a0854156806b02e2003c010803708421f12010c06b02e2001c00e85e50042003c10980ed0ada1f2406980e180ea1f12069c007001e096c060c1950f8602c6209814280d701ac20185af00d611dc003801d001e097405884690152054c0a480c1190a068c3428a80816301ac003801d08d215b4058406b800e007405480d308f200542d7806a81a7001c00e827d042603b4447825b1119030664280e70395008600380210f6902963dc816d1005009600387ed00390026676833902c5001e00483470182009414c80070fda002423e829501ea02940c4816d000a04c40c380d2804b00940f9800981f603e406080090fda127c01280e102da03f2004c0c1093e009407c80fb01d6002407ec5a10ff103ee4d180c081f30a6406040eb8b42249a070c5a11075030606081c081ab032425340cb842a28ba012c0d5019600942d081a881ab0a640e080cb81820a5406540d38b321f52065c0c105320094052816d13460d52052c47d0532032c06981270312001407a85990149034e2cc87b281970934147829905fa348c07082c9040a163c06581890371032e09387af0f4e1ea43d1842b0f49030e14580b3064903062d7837c816703c407b882e804b009405987ed038102ce01280b30b421f2400488a881670a640e080258b5e00943f6837c804b16bc0a083550b4a01fc20d8297082a02cc012824b14a102ce14c85af0732030c0d6832307920e5c228819b0ac20cd2011c2450046032428e83ad07f2110a052c0c1103d00a60148037013700740b8816d01121fb401c886a8113003c23d8a2f052a200a01bc5af006d01860c4811a806f00a4045825d003a0fb40b8803701521fb410982150bca0ac44468845021604040c4818700c2027400140378052003c23d8b0b145e18541478b028053003c0148037052a1ee202cc0ab02ad00de00e800f08f605e43dc4029803a003c12e80290fda093407a8189006e081405a81d10f6d00de014828f04ba00740c480f50fda003c05a87cb030e2c0c2b28bcc8053007402782150562084c076825d07da003c12d87c3021604040148189001e00742f287b5042a0ac40548187018e000c03040298152195c014401d8136003c00e8225006e091c120807b0f821edc07587b4806f00dc007800701361f043e287bd0f9211ac0594037801e026c00e824500f6092c052401d806e016400e82e30992003c04d80070f8a11ac3e187c100f602243e483b909b90226007809b000e1f1415e80e501f10076007809b000e1f043e287a108d6022400e87c88113003c04d8007006e1f1402c80fd0f421f0c019807a80b3003c04d8037000e11ec3e087c5145e1ef423580890196003c04d80d30f72016405040d3801e026c003825d0192036c19387b501aa0e7a065c0b30f910226007809b0f82001c3e287bd0f861edc03d83c90112029c174817702c100de06580d304c6032c464800f006e034c04d87a1000e1f143e487c10f960b742fd86a1188e10f414787ba81a700dc007809b08f61f043e48a2f0f7a0ee44cd87b509ce08dc2808bfe819700dc0078007013601ec3e087c50f921edc23580fb13a21aa42f980d305ae0d9c3d080cb0f95034e16a83670f96273c19887b481130a4c3da40378112034c01b80fd85f60c741e140d38112034c007809b08f628bc3de87c10f96266c24b844f05e21ed43dc82d309d209aa044c089134603ee027800f013601ec4cd80a58f7a1f043da81cf0f6d02260528089001e026c00387c501f30a3c0c940a58112003c04d87bd0f821ed414987b68113104c04d800f0112253c0a14089801e266c05280070136013c14780990f962bd409b8b0280f701bc3dc404f809e003e14c800e803b114c088401588f202ac232817307fe027468985210302007415f831e801f005420a888d001e01ec07c825b081e223a03dc29710d500560b7800f80420054125800f00e70094528400f802a16bc20d881508da003c00a8299004201cc416882b076a0a5c41284dd082a20ba007c01505320084125800f00e6295c0a18801076a08b4601400f8496003a039c415020900c601381c6802b0a6403d80210112029c1f28c8105d2058400a886b01da222c449888d0772041a00ac0890042029c174816101f603b464083e5020601ec00a8031116202542b086a70bfe099c07e40318042040c05383e505c23204174816101f6) (q (ReplayFast.packedGroup 6 0x284016823103d6027206fc0b101c200bc05585af005a0aec04ec403019d00ce207803280af127c0524033893e037c18080fb014a0c0406a802d000e127c0ad83090c321a8c050802f006602742018126806700bc02b84030065037e017849f053500be2d7802e81af08cc11680de805f0a3414b8409093e0284016802f01ce0b4408582e70806032c11c80cf01ae02d2085c49f08120832017c4210812127c016828d0606051c07d80d3005e2f52016c02d0141041e088810a81f3041c1d580f902ad020e041816881f30eac29885371815021e01083a70aa5006e0318d2a8027004c00d8086816701e411c80b28137026c0a1402d805a168c052408180e628ba016c527023d000604080f90c8a000401640b3826602ca03bc077028500861b6802082c70c8c0a1405789ca015a0acc297014a168c050803701aa08a417380cb051a02d4076812d09d2056423c8109899e2d545a9854b0a5d03be04a82db05c6097407780a1051e02c40148a21044e0bcc12e81bf00a20af44e181d104f601d2077c09505c6149c11584e50052288402887ed01dd03f602180188137042404d8b2d06c62cba04dc36106be2cda044c0fd0136022202cc5eb00b1056e16882db0125023e17d8241061e0ac414782fb048203244b5808e827304e45384157980a14ac6034155831633b401f80dc80db11841b7806c828f00441274123827604e458840c394ea04d454140b3818602cc412407990ee03c40a3406f80de01ec17b807880df0bc4177806e805713cc1a4802a813703cc04d40ff85d60b0202bc2ef037e015c15440d788ae190a02dc1df0245012e446816b101900c6405816b1115004607f84710812105c0b18011004203442404021828605541c7805b0095004612580ff02c6055c20b8409002233bc02180d1003200340a1807703aa00842b98ac1156a0d745634021956e2b241ae8ac2802308f454880ff0062105c204815b069a004406380670322035c0f68020806300c407f8125082e1024125823d091a339c67781ab0911058e01880ff024a105c208840908e2092c11e816319ce12dc02782c719be12020b1c4170822010c107415b851a00c2084ca6914da0d7453740ff82ae091c0288027145d00c60ab824702b628bc0ad8051004f042417280a702c203fc018802682b708f42fc815b02ae0064125822502ca058c0b585a310250346068826f05be12220b2c247047a055c0ad85f912c60594125841710f6216400c8197028605b41db84d517bd05b60b6883082e3050c1db816f902605b60b5889282b7010c2f2815a82cb02d40ab8165003217e40b5880a82cb091c4454027804e035a0b1c01902d60b44405880104e6204a013c2e5004e0e940b0817f00ce09ba0adc157048e28ba0acc197051a02c20abc41900e505561c7815506be0d4455e415595660d6460a414b886609da0a3c87701ee20e20a0c239046a024a09bc4e505b60bb411b86328263165c045412790ee0c4404d412185b227240ee411f852a003a08dc29500a1046627284e31181045e0e684e509d224aa088c4e309ca2122085c1831151041608e8884807700f401d8b46802b0a5c00a40d380f6065c0694073881e041414b829900e60052083c121075614d42a18c38820b0a5c028410385a218ca080c2b9138a0162003c0070f2d03f600389d281f7001c0e44051800e014200cc007003103e6003832c81db001c4d940eb800e2262073c0070eed038600387c681bf001c46140d5800e218a069c0071205033e00388ae8183001c48840bf800e22d205dc007122902d600388a68163001c44140ab800e21d2052c0071121028600388ba813f001c3f3409d800e233204dc00711f9026600388f4812b001c4274093800e233a044c007104d020600383bc80f7001c4734079800e246a03ac007117901be00388f080d7165c44940618606066202cc2ad0175008e033834c802b001c448800b800e106443a800700b2008c20c88c90f2e002c03088210462001c2d182d1061207ac30c88370d46005413c883480c3117400388c910c608c43cb80070b460b440f58633115e138c00a817a8017001c3cb85a31416149c03088211036002c27281bf03ea097c1ed4061800e1e5c13f815a80b3001c20c88750832008c29381190522016202ec0071021016600388b5117a220c11c817c8047001c20c88bb0b5e106402c8007059e22d445e88bb006e008c43181170522220a02cc00708322042027c0ab012500de00389ac806b08044214033800e23340f588da8053001c1bc402585d20b0c04f81f6804301740678573006900762d1859b117d003e1058007804205bc0b8800f0f42001c00e8215056a084c012800f004205c40704025800e0074007802102e20c1423d80290f9228bc01c82130bca1ee407680d30f690086007802502b200840198007003a00a406a80988067003c01281590066026401b8021000e01e400e4033804a056400781a9000e013c05a816d004200dc02c87b900660302027c021096a00da010c037001e00940b6815900f601bc003801d0f6e00840d480f5049a06240e880b48043003c0128159009e02640b687b7004201ec00380bf0d661a8c04a842c809f00940b6800f0f6e00840ac807b000e114c014803303521f0c02780b08043003c012816d00421f2a027c46b000e) (ReplayFast.packedGroup 6 0x17a030c14f00c200b4039800900d600d46908aad18062fec20d80de80d70184016800900f901860a780730012023402f89630b7a01cc004829702a9015e2ea855480a300b401a805a809f03040458098807b0c1c00580bf011602aa01cc00901b900d60a080a08023050c0e98156801301442088009006a00f4447804f006a002400580391172166c00840398d320142008c03500120c5c00880350012213416682250612186435181eb0e1a21cc01c88a4809f01dc0048035007a223c0b5880e809329bc0ed8a6a806b1024028401d96d206945b04009803a0024122807700220144112807b009e05ac23883ed02661ffc405880109d20a4c2cd8815128e04b4402811d032e042200ec051006a00f400e889508de00444228009048a21640df8077044a0f2403d888b08aa013c403815105b203cc048812100920572027c5d100a101262f085e30bba19341bd83dc803b00f400888450012091442c81bf00a21a64403805108e600f4008884500ee089424083a10896117c445800b09d2013a004c01d016e01dc00880510012204c3ff880309ca137c01a4009803a004411280610092041c02b857f05e2166c0358167001101ae0b388a880af004400e8049020e018403b805710ee137c035405780ee00442d180571082022c035c08f0015015e2d1807700a2023c00584570116015c43c812510d10126024805080c3014404980358822002a00ec0b7007a0044028801d108a201c2318039111634a444a806b06160a3443d401d816e00f40a3828d00ee004402882250822002c0308457072600740818107006a00e41e28814816f02dc064816b00ed032601e801111262114064889500d631643508c47051a2bea064c03d07da01dc0998051024a023c09681f9001603cc064841700160144239803d1126004442284e507421404445858d02c62d8a064c05108e600f44498011108a13940b28b0e816f023c005807702d6024e03b803d0022224c4228a1510d5023e20880508093084c054804880ef0144021807680f7010c028407780a2106400c406380c604ec09a8a7e80c704e4587405f81ae01ec113809280570524019802b0ade02ba026c2910afe0e8c026405b8a0203ac607405381de0a54055404b81fa0382024c4610902052c21c86050092012a00bc1c505fe094c00b404d8f96038430080188007089c0014005990a0ffc65e80dc8007061c000c05b082e016c0008b8506d22e242de80db000a013405b8553014100060298b83000a0cec0108063000600040668ada80032e241bf805f009a02dc000405f97120d143118cb50986016c5b9805f0245018e206805a80a7018c02d836b150e0d945c280531712130c002840d17222e3c5c984ad0a7e04dc3398cb5024e0fbc5a287ef0b79018e20d805b9712016c0318b83000a076c04e8b8504c22a1a031c05b171204340a78a8680b72e2402d8a87013a001202dcb89000a07a40ed8b83176a2e12004c12f00220144112800900b6232c0f5841111a50026097805108c6149c01e8011028e016c0048051044a07d4081861908ae17c4204841111f2061c0f080c90006225a02dc225092e040c22b800a809f02440ad403d807a0044027824d00a221440df8411083208942e8804319de006422588a91162204c083828502b5013e028804300c6013c028841710b6174467784090832034414a801902260a3c096859700b5018e0f88050809f09340088501022e014420b8cef081210640688019023e01dc563403d80a21024120886100a2106402880fd00a2090414a803d0822217a01ec04f04820044028885509be04c401e81190c02231a027c051049a090400888c50812106420888ed0fba23ac21d803d85b6061c07b856104d20612012c03d01c6018c09f8025021d012e20884170ca1002e02588b1023621c4005884b05a6013c4598159111a13942cb80e711020bd411a80cf011e217c28681b281cf0564147888c819f012c45880cf082e047a027c04f1192217a027c0cf009e141c09e404f809622c4027888d019e11cc20b83a111460e1410c404f83e2033a005c11b019e17e4406804f0d362234017800b01cd013e06785f9101a004408d8871009622c4459804f0b2e2234047885f045e0a643e1811301e22ca20b2c3a10a01012e025811b82b20a54446404b823621c402588b3019e023c126885f08120a3c45688810aa6141c0cf404b8096268c446404b819e1a64182841900961f0a08dc11b019d05660678305023710643e185d10095013e17888b1009e09fc425404f916211742cd82f1019e08e408184e109c6013c45140e782d61f0a028c051051a046c052801102ca115c0b48159044a039c0508245022302d404a829301a9039e08880e7020505a608d8169007201420b2c051052e046c0b280ce82d30834028415980a20a5c0088159012905960288497145d0566028802d049a09140b2802f02b228ba0b2c037005a0934052415b81e6048202cc2b9055a01620abcbf917ba069c5d2414397ae2fd40d38b98826f0d3c26b4127869e0d0a091c34f0681047e26a8142821b0d840a1410b86b6050a06fc3590285030e1a98142813b0d8c0a1400186ae000202dc1230185015e2d18136805711d40154033821a016a005c305001500be20488c9006601cc02b8007005e02ac06a80df0602))) (q (ReplayFast.packedGroup 5 0xdac10f402980522daa002c0670009012602481db03d22caa024cb3503a62cba023c04914d900c6004803117f9010e08581db14d901065f98bf503b62fc201ac035166d00f60ed8b60806f29ec53b81e914f900c65fb80c317e5002e00580370062058c596813516bd00de0b88030806b2ccc0618b2c800301b400040338ba20002017c48f000100b6208800080571024000402788e20002012c4810001007e2318000802f106400040058002003c0028c87002e033435283f4802f00042308c85019a1902002c00108c2002423880170c82033409583130009005e000847100ce08ec0208312802b010c000400f803e0002003cb5f16ca030c5b44003882e00060018033001e001c00a80010266000c0508a2f0bca005c03780a5016a009406a4017802a00040998a2f05d2029c0b083a5086a054c4cd8007004e025c0238016800f00cc00a80010266000c0168035051e013401782e90196266c0a6802b000e00f401b4035802a00244e7800102660a6c019c28d052a000c01980fb006a009a01bc077016900d601780010266000c016815f00f900ce14a8033002900a609a8b38802b00a400a82fb0006002402a800e805300a400ac015014900a604a8003005a028401a805d01aa020c14a8028806b014c06a4015860a000c01a8003005a002402d800102660c1451780a908d20024001802d181202840a48c8518061a142988c108003038400a807f00e600dc00180a1001203ac2808035180a047c0428297155606dc0d8800117a60a440c64015802a0a4400a828f145d0056027804b05320052027c02f004e00de14c80e080670a343438026804b08c403b40038012000c0198025006e0e7406e403780e600ca012c03300f6013c12c80ad006601cc062849900ca013c12c803700120094051818f0412040414440258066031424c8065009e096401b800900ae014405380590512009410d40518066000c040404f800616bc0134037800600da019c003006600de2d7828d004d00ce00180c500be00240198029000100ce00481e70aa9000e4d180090aa60a6406285070006012c14780d500ea02fc0588197017a27ba001c28f00060a5401b4003852a00cc02781e70005013e14c801901ca0314318800908060224089800b035e15840554037831203d4001c0c5012a02ac004800301a900ce00485548057027c02780ba804f01845178027006e0292013c033011a258c013806b00c2002403e8bd50536034c01581108067009c0308009005a014401a8a1b00fa28bc05780330535009e0308a2f00c2009c14d407d801203b41cd407b801203fa03bc45b014200b4108406b811a) (q (ReplayFast.packedGroup 4 0x3c09a801a800f001401680150099001600b804b006600040048019000600ac00b802d003e001c01280050015002600c80030056005c01682950026002401d8115005d00260088113000e00140044007800e04d401a400980120094033802300a200341e580cd03f6041c0144019800600ac00b80210012036c00a8033018e021c1d3800100320d34006801d01f205bc1478026804b002403380248003000c000401b8062006a013c105116d007e3148d1c800f001c013801f16b9006e00d8a78806301045b3809d16c9009e0f481d316cd007e01e8006803729f40ed8a7a801f011c0078b3501be2cda007c04700860274599400180220fec0168039008a0cdc24880e902ea002406d800f00d202e40004011805a0024008802107fa2bac0388443004e123400d801719d2063c04d8377051e064400f834b009602cc2de401b802200841fe803680230514004801b07fa00c4009812919f600fc00889ab03710046143804f002207a40ed8b94806b012401a4037802e04b200ec037003a043404e8b5e8083037c0858b6880630024020803080a3002406d80d900ce120a020c04103a607a45fc404f836a0042012c6a50aa5007e00f802480530064089802900c6013c587807916da150c0048b58809f006409a8b3b009a2cc400181e8809b) (ReplayFast.packedGroup 0 0xb804b000a000c015802d000e0054163858d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21038 : (runProg 6 (evenMask 217) (s21038,get4 s21038 0) p21038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [12] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h15 h16 h20 h62 h72 h79 h80 h84 h92 h103 h104 h108 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u124 (R u108 (R u92 Z3088 92) 108) 124)
  have u122 := (R u124 (R u108 (R u92 Z3094 92) 108) 124)
  have u128 := (R u124 (R u108 (R u92 Z3097 92) 108) 124)
  have u116 := (R u124 (R u108 (R u92 Z3098 92) 108) 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s21038 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5059 u15 15) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1147,Z6456,Z1147,Z1147⟩,⟨(R u108 Z2270 108),(R Z7663 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3568⟩,⟨⟨(R u72 Z180 72),(R (R Z5251 u15 15) u79 79),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1385 u28 28),(R Z6777 u123 123),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R (R (R Z2485 u80 80) u104 104) u128 128),Z3826⟩,⟨⟨Z492,Z5646,Z492,Z492⟩,⟨(R u93 Z1592 93),(R Z7087 u104 104),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R Z2784 u126 126),(R (R Z4208 u15 15) u79 79)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6080 u116 116),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1940,(R Z7500 u128 128),Z1940,Z1940⟩,Z3216,Z4596⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5110,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1198,(R Z6538 u104 104),Z1198,Z1198⟩,⟨(R u45 Z2299 45),(R (R Z7768 u123 123) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3620⟩,⟨⟨(R u72 Z284 72),(R (R Z5276 u15 15) u79 79),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u29 Z1471 29),(R Z6815 u122 122),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2517 113),Z3873⟩,⟨⟨(R Z534 u15 15),Z5782,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1712,(R Z7221 u116 116),Z1712,Z1712⟩,(R u103 Z2830 103),(R (R Z4232 u15 15) u79 79)⟩,⟨⟨(R Z985 u84 84),(R Z6204 u104 104),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1974 u104 104),(R Z7530 u128 128),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u62 Z3278 62),(R (R Z4904 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5209 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u72 Z1235 72),(R Z6610 u104 104),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u109 Z2323 109),(R (R Z7846 u122 122) u123 123),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3677⟩,⟨⟨(R u72 Z329 72),Z5422,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1496 93),(R Z6858 u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2577 49),(R (R Z4056 u15 15) u79 79)⟩,⟨⟨(R u92 Z594 92),Z5982,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1788 u39 39),(R Z7286 u128 128),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2858,Z4356⟩,⟨⟨(R u29 Z1050 29),Z6350,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z7555 u116 116) u123 123),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,Z3352,(R (R Z4928 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5229 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1327,(R Z6684 u123 123),Z1327,Z1327⟩,(R u109 Z2357 109),Z3739⟩,⟨⟨(R u1 Z408 1),Z5505,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1528 93),(R Z6951 u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2734,Z4146⟩,⟨⟨(R Z718 u80 80),(R Z6024 u123 123),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1834,(R Z7356 u116 116),Z1834,Z1834⟩,(R u62 Z2965 62),Z4486⟩,⟨⟨Z1122,Z6410,Z1122,Z1122⟩,⟨(R Z2162 u44 44),(R Z7607 u104 104),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3451,Z4990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5063 u15 15) u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1167,(R Z6464 u104 104),Z1167,Z1167⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z7677 u116 116) u128 128),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3575⟩,⟨⟨Z194,(R (R Z5258 u15 15) u79 79),Z194,Z194⟩,⟨(R Z1412 u123 123),Z6796,(R Z1412 u123 123),(R Z1412 u123 123)⟩,(R u49 Z2503 49),Z3842⟩,⟨⟨Z502,Z5716,Z502,Z502⟩,⟨(R Z1628 u28 28),(R Z7147 u104 104),(R Z1628 u28 28),(R Z1628 u28 28)⟩,Z2791,(R (R Z4212 u15 15) u79 79)⟩,⟨⟨Z926,Z6106,Z926,Z926⟩,⟨Z1946,(R Z7506 u116 116),Z1946,Z1946⟩,(R Z3235 u61 61),Z4608⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5126,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1203,Z6550,Z1203,Z1203⟩,⟨(R u45 Z2305 45),(R Z7789 u123 123),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3639⟩,⟨⟨(R u72 Z288 72),(R (R Z5281 u15 15) u79 79),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u29 Z1480 29),(R Z6823 u116 116),(R u29 Z1480 29),(R u29 Z1480 29)⟩,Z2522,Z3877⟩,⟨⟨(R Z559 u79 79),Z5807,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1736,(R Z7237 u128 128),Z1736,Z1736⟩,Z2841,(R (R Z4238 u15 15) u79 79)⟩,⟨⟨(R u20 Z992 20),Z6216,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R u103 Z2024 103) u104 104),Z7535,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z3317,Z4909⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5213 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1242,(R (R Z6624 u104 104) u123 123),Z1242,Z1242⟩,(R u109 Z2328 109),Z3707⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z5432,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1500,(R (R Z6871 u116 116) u122 122),Z1500,Z1500⟩,(R u49 Z2587 49),Z4075⟩,⟨⟨(R u92 Z605 92),Z5992,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u103 Z1808 103),Z7311,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2865,Z4406⟩,⟨⟨(R u93 Z1082 93),Z6366,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z2084 45),(R Z7560 u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3373,(R (R Z4933 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5235 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1333 u28 28),Z6754,(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R u109 Z2364 109),Z3762⟩,⟨⟨(R u65 Z447 65),Z5542,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1534 93),(R Z6970 u128 128),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u62 Z2754 62),Z4170⟩,⟨⟨Z722,Z6038,Z722,Z722⟩,⟨(R u108 Z1853 108),(R (R Z7371 u104 104) u116 116),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R Z3021 u60 60),Z4514⟩,⟨⟨Z1133,(R Z6420 u104 104),Z1133,Z1133⟩,⟨Z2180,(R (R Z7622 u116 116) u128 128),Z2180,Z2180⟩,Z3469,Z5008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5068 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1180,Z6476,Z1180,Z1180⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z7684 u128 128),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3594⟩,⟨⟨Z267,(R (R Z5263 u15 15) u79 79),Z267,Z267⟩,⟨(R u124 (R u92 Z1449 92) 124),Z6801,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,(R u113 Z2508 113),Z3850⟩,⟨⟨Z507,Z5733,Z507,Z507⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7187 u128 128),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2817,(R (R Z4216 u15 15) u79 79)⟩,⟨⟨(R Z933 u84 84),(R Z6140 u104 104),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1950,(R Z7510 u123 123),Z1950,Z1950⟩,(R (R Z3260 u123 123) u128 128),Z4670⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5144,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1210,(R Z6564 u123 123),Z1210,Z1210⟩,⟨(R u109 Z2314 109),(R Z7808 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3645⟩,⟨⟨Z293,(R (R Z5294 u15 15) u79 79),Z293,Z293⟩,⟨(R u93 Z1486 93),(R Z6840 u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2528 49),Z3881⟩,⟨⟨(R Z563 u79 79),Z5954,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1759,Z7252,Z1759,Z1759⟩,Z2846,(R (R Z4251 u15 15) u79 79)⟩,⟨⟨(R u20 Z999 20),Z6246,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z7541 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z3321,Z4917⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5218 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1255 29),(R Z6658 u116 116),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u62 (R u45 Z2332 45) 62),Z3715⟩,⟨⟨(R u72 Z385 72),Z5463,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6877 u128 128),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2614 113),Z4099⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6000 u104 104),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1819,(R Z7319 u128 128),Z1819,Z1819⟩,(R (R Z2890 u104 104) u128 128),Z4430⟩,⟨⟨Z1108,Z6382,Z1108,Z1108⟩,⟨(R u109 Z2121 109),(R Z7572 u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3385,Z4957⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5240 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u92 Z1347 92),Z6759,(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u109 (R u103 Z2410 103) 109),Z3774⟩,⟨⟨Z471,Z5580,Z471,Z471⟩,⟨(R u29 Z1557 29),(R (R Z7026 u116 116) u128 128),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2770,(R (R Z4196 u15 15) u79 79)⟩,⟨⟨(R u16 Z796 16),Z6054,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u109 Z1906 109),(R Z7391 u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u109 (R u93 Z3151 93) 109),Z4538⟩,⟨⟨Z1139,Z6432,Z1139,Z1139⟩,⟨(R Z2210 u44 44),Z7643,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3528,Z5020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5093,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1193,(R Z6489 u128 128),Z1193,Z1193⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z7743 u104 104),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,Z3615⟩,⟨⟨(R u72 Z275 72),(R (R Z5270 u15 15) u79 79),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u124 (R u92 Z1458 92) 124),(R Z6805 u128 128),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,(R u113 Z2512 113),Z3857⟩,⟨⟨Z511,Z5743,Z511,Z511⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7207 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u103 Z2821 103),(R (R Z4226 u15 15) u79 79)⟩,⟨⟨Z962,Z6182,Z962,Z962⟩,⟨Z1970,(R Z7525 u116 116),Z1970,Z1970⟩,(R u62 Z3267 62),Z4706⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5174,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1219 20),Z6588,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u109 Z2319 109),(R Z7833 u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3671⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),(R (R Z5302 u15 15) u79 79),(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨(R u93 Z1490 93),(R Z6847 u128 128),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2555 113),Z3886⟩,⟨⟨(R u16 Z570 16),Z5962,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1763,(R Z7267 u104 104),Z1763,Z1763⟩,Z2853,Z4334⟩,⟨⟨(R u20 Z1008 20),(R Z6264 u104 104),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z2044,(R (R Z7545 u104 104) u128 128),Z2044,Z2044⟩,Z3335,(R (R Z4924 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5224 u15 15) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1293 93),(R (R Z6672 u116 116) u128 128),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2336 45),Z3722⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z5480,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u29 Z1508 29),Z6946,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2682 49),(R (R Z4123 u15 15) u79 79)⟩,⟨⟨Z671,Z6012,Z671,Z671⟩,⟨Z1825,Z7338,Z1825,Z1825⟩,(R u49 Z2908 49),Z4450⟩,⟨⟨Z1117,(R Z6400 u128 128),Z1117,Z1117⟩,⟨Z2156,(R Z7594 u122 122),Z2156,Z2156⟩,Z3424,Z4969⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5246 u15 15) u79 79),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1381 u28 28),Z6770,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u109 (R u103 Z2422 103) 109),Z3799⟩,⟨⟨Z478,Z5618,Z478,Z478⟩,⟨(R u93 Z1580 93),Z7082,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2779,(R (R Z4203 u15 15) u79 79)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6068,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1928,(R Z7493 u104 104),Z1928,Z1928⟩,(R u62 (R Z3181 u61 61) 62),Z4556⟩,⟨⟨Z1143,(R Z6445 u128 128),Z1143,Z1143⟩,⟨(R u108 Z2219 108),(R Z7654 u116 116),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3540,Z5043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5060 u15 15) u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1148,Z6458,Z1148,Z1148⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z7666 u104 104) u128 128),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3569⟩,⟨⟨Z182,(R (R Z5253 u15 15) u79 79),Z182,Z182⟩,⟨(R u92 Z1388 92),(R Z6778 u128 128),(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u49 Z2490 49),Z3827⟩,⟨⟨Z496,Z5658,Z496,Z496⟩,⟨(R u93 Z1594 93),(R Z7089 u116 116),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R Z2785 u126 126),(R (R Z4209 u15 15) u79 79)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6082,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1941,Z7502,Z1941,Z1941⟩,Z3228,Z4602⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5111,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1199,(R Z6540 u104 104),Z1199,Z1199⟩,⟨(R u45 Z2301 45),(R (R Z7770 u104 104) u116 116),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3632⟩,⟨⟨(R u72 Z285 72),(R (R Z5278 u15 15) u79 79),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1473 29),(R Z6817 u128 128),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2518 113),Z3874⟩,⟨⟨Z536,Z5797,Z536,Z536⟩,⟨Z1723,(R Z7224 u122 122),Z1723,Z1723⟩,(R u103 Z2833 103),(R (R Z4234 u15 15) u79 79)⟩,⟨⟨(R Z986 u84 84),(R Z6210 u116 116),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1975,(R Z7531 u104 104),Z1975,Z1975⟩,(R u62 Z3279 62),Z4906⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5210 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1236,(R Z6612 u104 104),Z1236,Z1236⟩,(R u109 Z2324 109),Z3689⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z5426,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1497 93),(R (R Z6860 u104 104) u122 122),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2578 49),Z4062⟩,⟨⟨(R u92 Z599 92),Z5984,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1789,Z7307,Z1789,Z1789⟩,Z2859,Z4370⟩,⟨⟨(R u29 Z1051 29),Z6353,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z2054 u8 8) u39 39),(R (R Z7556 u116 116) u128 128),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,Z3355,(R (R Z4930 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5230 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1328 u28 28),Z6750,(R Z1328 u28 28),(R Z1328 u28 28)⟩,(R u109 Z2359 109),Z3756⟩,⟨⟨(R u65 Z434 65),Z5516,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1529 93),(R Z6953 u116 116),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u62 Z2748 62),Z4156⟩,⟨⟨(R Z719 u80 80),(R Z6026 u128 128),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1837,Z7357,Z1837,Z1837⟩,(R Z2970 u60 60),Z4494⟩,⟨⟨Z1125,Z6412,Z1125,Z1125⟩,⟨(R u108 Z2164 108),(R (R Z7611 u104 104) u128 128),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3454,Z5005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5064 u15 15) u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1170,(R Z6470 u116 116),Z1170,Z1170⟩,⟨(R u108 Z2275 108),Z7678,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3589⟩,⟨⟨(R u1 Z195 1),(R (R Z5259 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 Z1440 92),Z6797,(R u92 Z1440 92),(R u92 Z1440 92)⟩,(R u49 Z2505 49),Z3843⟩,⟨⟨Z503,Z5719,Z503,Z503⟩,⟨(R u92 Z1637 92),(R Z7165 u123 123),(R u92 Z1637 92),(R u92 Z1637 92)⟩,Z2794,(R (R Z4213 u15 15) u79 79)⟩,⟨⟨(R Z930 u84 84),Z6120,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1947,Z7507,Z1947,Z1947⟩,(R Z3237 u61 61),Z4650⟩⟩,⟨⟨⟨Z35,Z5138,Z35,Z35⟩,⟨Z1205,Z6552,Z1205,Z1205⟩,⟨(R u45 Z2306 45),(R (R Z7803 u104 104) u116 116),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3641⟩,⟨⟨(R u72 Z289 72),(R (R Z5284 u15 15) u79 79),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6824,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u49 Z2523 49),Z3878⟩,⟨⟨(R Z560 u79 79),Z5813,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1749,Z7248,Z1749,Z1749⟩,Z2843,(R (R Z4239 u15 15) u79 79)⟩,⟨⟨(R u20 Z993 20),Z6218,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z7537 u123 123),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z3318,Z4910⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5215 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u72 Z1243 72),(R (R Z6628 u104 104) u128 128),(R u72 Z1243 72),(R u72 Z1243 72)⟩,Z2329,Z3708⟩,⟨⟨(R u103 Z342 103),Z5434,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1501 29),(R (R Z6873 u116 116) u128 128),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2589 49),Z4082⟩,⟨⟨(R u108 Z606 108),Z5993,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u103 Z1809 103),(R Z7312 u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2870,Z4418⟩,⟨⟨Z1091,Z6368,Z1091,Z1091⟩,⟨(R u109 Z2110 109),(R (R Z7565 u122 122) u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3375,(R (R Z4936 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5236 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1335 92),Z6755,(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R u45 Z2383 45),Z3763⟩,⟨⟨Z455,Z5568,Z455,Z455⟩,⟨Z1553,(R Z6974 u104 104),Z1553,Z1553⟩,Z2757,Z4174⟩,⟨⟨(R u16 Z789 16),Z6046,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u108 Z1859 108),(R Z7372 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z3023 u60 60),Z4518⟩,⟨⟨Z1134,(R Z6426 u116 116),Z1134,Z1134⟩,⟨(R Z2187 u122 122),(R Z7624 u122 122),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3501,Z5011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5069 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1181,(R Z6482 u122 122),Z1181,Z1181⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z7733 u104 104),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3595⟩,⟨⟨(R Z268 u8 8),(R (R Z5264 u15 15) u79 79),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u92 Z1451 92),Z6802,(R u92 Z1451 92),(R u92 Z1451 92)⟩,(R u113 Z2509 113),Z3852⟩,⟨⟨Z508,Z5737,Z508,Z508⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7202,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2818,(R (R Z4218 u15 15) u79 79)⟩,⟨⟨Z934,Z6150,Z934,Z934⟩,⟨Z1957,(R Z7511 u128 128),Z1957,Z1957⟩,(R Z3261 u128 128),Z4678⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5158,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1212 20),(R Z6572 u104 104),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 Z2315 109),(R (R Z7810 u104 104) u123 123),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3647⟩,⟨⟨Z298,(R (R Z5297 u15 15) u79 79),Z298,Z298⟩,⟨(R u93 Z1487 93),(R Z6842 u116 116),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2530 49),Z3882⟩,⟨⟨Z565,Z5956,Z565,Z565⟩,⟨Z1760,(R Z7257 u104 104),Z1760,Z1760⟩,Z2847,(R (R Z4252 u15 15) u79 79)⟩,⟨⟨(R u20 Z1001 20),Z6254,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u103 Z2029 103),(R Z7542 u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3326,Z4920⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5221 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),(R Z6660 u116 116),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2333 45),Z3716⟩,⟨⟨(R u72 Z391 72),Z5474,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u29 Z1505 29),Z6887,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2617 113),Z4102⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z6006 u116 116),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1821,Z7320,Z1821,Z1821⟩,(R (R (R Z2891 u104 104) u116 116) u128 128),Z4434⟩,⟨⟨Z1111,Z6386,Z1111,Z1111⟩,⟨(R u109 Z2122 109),Z7573,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3386,Z4962⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5241 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1358 u122 122),(R Z6761 u122 122),(R Z1358 u122 122),(R Z1358 u122 122)⟩,(R u109 Z2411 109),Z3793⟩,⟨⟨Z472,Z5601,Z472,Z472⟩,⟨(R u29 Z1564 29),(R Z7029 u123 123),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2772,(R (R Z4198 u15 15) u79 79)⟩,⟨⟨(R u16 (R (R Z799 u8 8) u15 15) 16),Z6056,(R u16 (R (R Z799 u8 8) u15 15) 16),(R u16 (R (R Z799 u8 8) u15 15) 16)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7489,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u62 Z3169 62),Z4550⟩,⟨⟨Z1140,Z6434,Z1140,Z1140⟩,⟨(R Z2211 u44 44),(R Z7644 u104 104),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3531,Z5025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5097,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1195,(R Z6492 u128 128),Z1195,Z1195⟩,⟨(R u124 (R u108 Z2288 108) 124),(R (R Z7747 u104 104) u128 128),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,Z3617⟩,⟨⟨(R u72 Z276 72),(R (R Z5271 u15 15) u79 79),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u92 (R Z1460 u84 84) 92),Z6806,(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,(R u113 Z2513 113),Z3861⟩,⟨⟨Z516,Z5746,Z516,Z516⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7209 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2822,(R (R Z4227 u15 15) u79 79)⟩,⟨⟨Z980,Z6186,Z980,Z980⟩,⟨(R Z1971 u104 104),Z7527,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u62 Z3268 62),Z4708⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5179,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1229,(R Z6600 u128 128),Z1229,Z1229⟩,⟨(R u109 Z2320 109),(R (R Z7835 u116 116) u123 123),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3672⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z5303 u15 15) u79 79),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1491 93),(R Z6848 u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2558 113),Z4050⟩,⟨⟨(R u16 Z576 16),Z5974,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1765,(R Z7278 u116 116),Z1765,Z1765⟩,Z2854,Z4336⟩,⟨⟨(R (R u20 Z1010 20) u28 28),(R Z6270 u116 116),(R (R u20 Z1010 20) u28 28),(R (R u20 Z1010 20) u28 28)⟩,⟨Z2047,(R Z7552 u116 116),Z2047,Z2047⟩,Z3337,(R (R Z4925 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5225 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1304,Z6673,Z1304,Z1304⟩,(R u62 (R u45 Z2337 45) 62),Z3733⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),Z5489,(R (R (R u72 Z404 72) u80 80) u104 104),(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6947,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u113 Z2708 113),(R (R Z4124 u15 15) u79 79)⟩,⟨⟨(R u16 Z682 16),Z6016,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1828,(R Z7342 u128 128),Z1828,Z1828⟩,(R (R Z2942 u122 122) u123 123),Z4451⟩,⟨⟨Z1118,Z6401,Z1118,Z1118⟩,⟨(R Z2157 u44 44),(R Z7596 u128 128),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3427,Z4970⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z5247 u15 15) u79 79),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1382 u28 28),(R Z6771 u104 104),(R Z1382 u28 28),(R Z1382 u28 28)⟩,Z2435,Z3811⟩,⟨⟨Z486,Z5620,Z486,Z486⟩,⟨(R u93 Z1581 93),Z7083,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2781 u126 126),(R (R Z4204 u15 15) u79 79)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6070 u104 104),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1930,(R Z7495 u116 116),Z1930,Z1930⟩,(R u62 (R Z3182 u61 61) 62),Z4562⟩,⟨⟨Z1144,(R Z6448 u128 128),Z1144,Z1144⟩,⟨(R u108 Z2220 108),(R Z7659 u128 128),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3563,Z5050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5061 u15 15) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1154,Z6460,Z1154,Z1154⟩,⟨(R u108 Z2272 108),(R Z7673 u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3570⟩,⟨⟨(R u72 Z185 72),(R (R Z5254 u15 15) u79 79),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u92 Z1391 92),Z6793,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u49 Z2500 49),Z3829⟩,⟨⟨Z497,Z5701,Z497,Z497⟩,⟨Z1606,(R Z7093 u123 123),Z1606,Z1606⟩,(R Z2786 u126 126),(R (R Z4210 u15 15) u79 79)⟩,⟨⟨Z883,Z6084,Z883,Z883⟩,⟨Z1943,Z7503,Z1943,Z1943⟩,Z3229,Z4603⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5116,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1201,(R Z6546 u116 116),Z1201,Z1201⟩,⟨(R u45 Z2302 45),(R Z7771 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3633⟩,⟨⟨(R u72 Z286 72),(R (R Z5279 u15 15) u79 79),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1474 29),Z6819,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2519 113),Z3875⟩,⟨⟨(R Z538 u15 15),Z5801,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1729,(R Z7232 u116 116),Z1729,Z1729⟩,Z2835,(R (R Z4235 u15 15) u79 79)⟩,⟨⟨Z988,(R Z6212 u116 116),Z988,Z988⟩,⟨(R Z1976 u104 104),(R Z7533 u116 116),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u62 Z3280 62),Z4907⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5211 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u72 Z1237 72),(R Z6616 u104 104),(R u72 Z1237 72),(R u72 Z1237 72)⟩,(R u109 Z2325 109),Z3690⟩,⟨⟨(R u72 Z332 72),Z5427,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1498 93),(R (R Z6862 u104 104) u128 128),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2579 49),Z4070⟩,⟨⟨(R u108 Z600 108),Z5989,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1791 u39 39),Z7308,(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2862,Z4374⟩,⟨⟨(R u93 Z1070 93),Z6354,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z7558 u122 122),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z3359,(R (R Z4931 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5231 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1329 u28 28),Z6751,(R Z1329 u28 28),(R Z1329 u28 28)⟩,(R u109 Z2360 109),Z3758⟩,⟨⟨(R u65 Z440 65),Z5527,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1531 93),(R Z6957 u123 123),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u62 Z2749 62),Z4162⟩,⟨⟨(R Z720 u80 80),(R Z6028 u128 128),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u108 Z1846 108),(R Z7362 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z3018,Z4498⟩,⟨⟨Z1128,Z6416,Z1128,Z1128⟩,⟨Z2171,(R Z7618 u116 116),Z2171,Z2171⟩,Z3456,Z5006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5066 u15 15) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1175,(R Z6472 u116 116),Z1175,Z1175⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z7680 u123 123),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3591⟩,⟨⟨Z244,(R (R Z5261 u15 15) u79 79),Z244,Z244⟩,⟨(R u124 (R u92 Z1443 92) 124),(R Z6798 u104 104),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,(R u113 Z2506 113),Z3845⟩,⟨⟨Z504,Z5720,Z504,Z504⟩,⟨(R u92 Z1643 92),Z7174,(R u92 Z1643 92),(R u92 Z1643 92)⟩,Z2796,(R (R Z4214 u15 15) u79 79)⟩,⟨⟨(R Z931 u84 84),Z6132,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1948,Z7508,Z1948,Z1948⟩,(R (R Z3258 u123 123) u128 128),Z4655⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5139,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1206 20),Z6554,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7804 u104 104) u116 116),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3642⟩,⟨⟨Z290,(R (R Z5292 u15 15) u79 79),Z290,Z290⟩,⟨(R u93 Z1484 93),(R Z6828 u128 128),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2524 49),Z3879⟩,⟨⟨(R Z561 u79 79),Z5865,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1751,(R Z7249 u104 104),Z1751,Z1751⟩,Z2844,(R (R Z4240 u15 15) u79 79)⟩,⟨⟨(R u20 Z995 20),Z6238,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z7538 u128 128),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z3319,Z4911⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5216 u15 15) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u72 Z1247 72),(R Z6654 u116 116),(R u72 Z1247 72),(R u72 Z1247 72)⟩,(R u45 Z2330 45),Z3710⟩,⟨⟨(R u72 Z380 72),Z5438,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1502 29),(R Z6875 u122 122),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2591 49),Z4086⟩,⟨⟨(R u108 (R u92 Z607 92) 108),Z5996,(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,⟨Z1815,(R Z7314 u116 116),Z1815,Z1815⟩,(R (R (R Z2887 u104 104) u116 116) u128 128),Z4422⟩,⟨⟨Z1095,(R Z6370 u104 104),Z1095,Z1095⟩,⟨(R u109 Z2115 109),(R (R Z7566 u123 123) u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3382,Z4952⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5237 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 Z1344 92),(R Z6756 u104 104),(R u92 Z1344 92),(R u92 Z1344 92)⟩,(R u45 Z2385 45),Z3765⟩,⟨⟨Z459,Z5573,Z459,Z459⟩,⟨(R u29 Z1554 29),Z6996,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2763,(R (R Z4194 u15 15) u79 79)⟩,⟨⟨(R u16 Z790 16),Z6050,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z7383 u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u109 (R u93 Z3147 93) 109),Z4526⟩,⟨⟨Z1137,(R Z6428 u116 116),Z1137,Z1137⟩,⟨Z2189,(R Z7625 u123 123),Z2189,Z2189⟩,Z3512,Z5012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5072 u15 15) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1187,(R Z6486 u123 123),Z1187,Z1187⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z7735 u116 116),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3596⟩,⟨⟨(R Z269 u8 8),(R (R Z5267 u15 15) u79 79),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u124 (R u92 Z1452 92) 124),(R Z6803 u122 122),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,(R u113 Z2510 113),Z3854⟩,⟨⟨Z509,Z5738,Z509,Z509⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7203,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u103 Z2819 103),(R (R Z4219 u15 15) u79 79)⟩,⟨⟨Z936,Z6152,Z936,Z936⟩,⟨Z1967,Z7522,Z1967,Z1967⟩,(R Z3263 u123 123),Z4694⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5160,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1214 20),(R Z6580 u116 116),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z2316 109),(R (R Z7811 u104 104) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3649⟩,⟨⟨Z300,(R (R Z5298 u15 15) u79 79),Z300,Z300⟩,⟨(R u93 Z1488 93),Z6843,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2532 49),Z3883⟩,⟨⟨(R u16 Z566 16),Z5958,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1761,(R Z7259 u116 116),Z1761,Z1761⟩,Z2850,Z4322⟩,⟨⟨(R u20 Z1002 20),Z6256,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z2041,(R (R Z7543 u104 104) u122 122),Z2041,Z2041⟩,Z3327,(R (R Z4922 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5222 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1286 93),(R (R Z6664 u116 116) u122 122),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2334 45),Z3718⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z5476,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u29 Z1506 29),Z6903,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u20 Z2647 20),Z4106⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6008 u116 116),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1822,Z7327,Z1822,Z1822⟩,(R (R (R Z2892 u104 104) u116 116) u128 128),Z4442⟩,⟨⟨Z1114,(R Z6397 u128 128),Z1114,Z1114⟩,⟨Z2133,(R Z7577 u128 128),Z2133,Z2133⟩,Z3390,Z4965⟩⟩,⟨⟨⟨Z141,(R (R Z5242 u15 15) u79 79),Z141,Z141⟩,⟨Z1360,(R Z6763 u128 128),Z1360,Z1360⟩,(R u109 (R u103 Z2419 103) 109),Z3794⟩,⟨⟨Z473,Z5603,Z473,Z473⟩,⟨(R u29 Z1566 29),Z7039,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2773,(R (R Z4200 u15 15) u79 79)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6062,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1924,Z7491,Z1924,Z1924⟩,(R u62 Z3176 62),Z4552⟩,⟨⟨Z1141,(R Z6438 u122 122),Z1141,Z1141⟩,⟨(R Z2212 u44 44),(R Z7646 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3533,Z5041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5098,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1196,Z6533,Z1196,Z1196⟩,⟨(R u108 Z2290 108),(R (R Z7758 u116 116) u128 128),(R u108 Z2290 108),(R u108 Z2290 108)⟩,Z3618⟩,⟨⟨(R u72 Z277 72),(R (R Z5272 u15 15) u79 79),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1469 29),(R Z6812 u116 116),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2514 113),Z3866⟩,⟨⟨Z522,Z5749,Z522,Z522⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7212 u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u103 Z2823 103),(R (R Z4228 u15 15) u79 79)⟩,⟨⟨(R Z983 u84 84),Z6194,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1972 u104 104),(R Z7528 u122 122),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3272,Z4718⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5186,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u72 Z1230 72),(R (R Z6606 u104 104) u116 116),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u109 Z2321 109),(R (R Z7836 u116 116) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3674⟩,⟨⟨(R (R (R Z324 u8 8) u15 15) u39 39),(R (R Z5306 u15 15) u79 79),(R (R (R Z324 u8 8) u15 15) u39 39),(R (R (R Z324 u8 8) u15 15) u39 39)⟩,⟨(R u93 Z1492 93),(R Z6850 u116 116),(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2575,(R (R Z4054 u15 15) u79 79)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z5978,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R Z1786 u39 39),(R (R Z7280 u116 116) u122 122),(R Z1786 u39 39),(R Z1786 u39 39)⟩,Z2856,Z4350⟩,⟨⟨(R (R u20 Z1015 20) u28 28),Z6278,(R (R u20 Z1015 20) u28 28),(R (R u20 Z1015 20) u28 28)⟩,⟨(R Z2051 u39 39),(R Z7553 u116 116),(R Z2051 u39 39),(R Z2051 u39 39)⟩,Z3339,(R (R Z4926 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5226 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1307,Z6676,Z1307,Z1307⟩,(R u62 (R u45 Z2339 45) 62),Z3735⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),Z5499,(R (R (R u72 Z405 72) u80 80) u104 104),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6949,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u113 Z2713 113),Z4130⟩,⟨⟨Z696,(R Z6018 u122 122),Z696,Z696⟩,⟨Z1830,Z7353,Z1830,Z1830⟩,(R u62 Z2953 62),Z4454⟩,⟨⟨Z1119,Z6402,Z1119,Z1119⟩,⟨(R Z2158 u44 44),(R Z7599 u116 116),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3430,Z4975⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5248 u15 15) u79 79),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1383 u28 28),(R Z6773 u116 116),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u16 Z2455 16),Z3813⟩,⟨⟨Z489,Z5633,Z489,Z489⟩,⟨(R u93 Z1583 93),Z7085,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R Z2782 u126 126),(R (R Z4206 u15 15) u79 79)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6072 u104 104),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1936,Z7496,Z1936,Z1936⟩,(R u62 (R Z3183 u61 61) 62),Z4576⟩,⟨⟨Z1145,Z6453,Z1145,Z1145⟩,⟨(R u108 Z2224 108),(R (R Z7661 u104 104) u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3564,Z5053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5062 u15 15) u79 79),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1155,(R Z6462 u104 104),Z1155,Z1155⟩,⟨(R u108 Z2273 108),(R Z7674 u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3572⟩,⟨⟨(R Z191 u84 84),(R (R Z5257 u15 15) u79 79),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u92 Z1394 92),Z6794,(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u49 Z2502 49),Z3830⟩,⟨⟨Z498,Z5712,Z498,Z498⟩,⟨(R u16 Z1626 16),(R Z7094 u128 128),(R u16 Z1626 16),(R u16 Z1626 16)⟩,Z2787,(R (R Z4211 u15 15) u79 79)⟩,⟨⟨(R u20 Z894 20),Z6086,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1945,(R Z7504 u104 104),Z1945,Z1945⟩,(R Z3234 u61 61),Z4606⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5122,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1202 20),(R Z6548 u116 116),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u45 Z2303 45),(R (R Z7775 u104 104) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3635⟩,⟨⟨(R u72 Z287 72),(R (R Z5280 u15 15) u79 79),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u29 Z1477 29),Z6820,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2521 113),Z3876⟩,⟨⟨Z541,Z5803,Z541,Z541⟩,⟨Z1735,(R Z7235 u122 122),Z1735,Z1735⟩,Z2840,(R (R Z4236 u15 15) u79 79)⟩,⟨⟨(R u20 Z990 20),Z6214,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u103 Z2022 103),Z7534,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3284,Z4908⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5212 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u72 Z1241 72),(R (R Z6620 u104 104) u122 122),(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R u109 Z2326 109),Z3691⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z5430,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1499 93),(R Z6869 u116 116),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2586 49),Z4071⟩,⟨⟨(R u108 (R u92 Z601 92) 108),Z5990,(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,⟨(R u103 Z1796 103),Z7310,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2864,Z4402⟩,⟨⟨(R u93 Z1076 93),Z6362,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2056 u8 8),(R Z7559 u123 123),(R Z2056 u8 8),(R Z2056 u8 8)⟩,Z3372,(R (R Z4932 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5234 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1330 u28 28),Z6752,(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u109 Z2362 109),Z3759⟩,⟨⟨(R u65 Z441 65),Z5537,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1532 93),(R Z6958 u128 128),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2750,Z4164⟩,⟨⟨(R Z721 u80 80),Z6032,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1848,(R Z7364 u116 116),Z1848,Z1848⟩,(R Z3020 u60 60),Z4510⟩,⟨⟨Z1132,(R Z6418 u104 104),Z1132,Z1132⟩,⟨(R u108 Z2177 108),(R (R Z7620 u116 116) u122 122),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3458,Z5007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5067 u15 15) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1179,Z6474,Z1179,Z1179⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z7681 u128 128),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3593⟩,⟨⟨Z247,(R (R Z5262 u15 15) u79 79),Z247,Z247⟩,⟨(R u124 (R u92 Z1446 92) 124),(R Z6800 u116 116),(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,(R u113 Z2507 113),Z3848⟩,⟨⟨Z506,Z5724,Z506,Z506⟩,⟨(R (R Z1656 u80 80) u128 128),Z7183,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u103 Z2816 103),(R (R Z4215 u15 15) u79 79)⟩,⟨⟨(R Z932 u84 84),Z6136,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1949,(R Z7509 u122 122),Z1949,Z1949⟩,(R (R Z3259 u123 123) u128 128),Z4658⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5141,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z1208 20),(R Z6560 u122 122),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u109 Z2313 109),(R (R (R Z7807 u104 104) u116 116) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3644⟩,⟨⟨Z291,(R (R Z5293 u15 15) u79 79),Z291,Z291⟩,⟨(R u93 Z1485 93),Z6839,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2525 49),Z3880⟩,⟨⟨Z562,(R Z5922 u104 104),Z562,Z562⟩,⟨Z1756,(R Z7251 u116 116),Z1756,Z1756⟩,Z2845,(R (R Z4250 u15 15) u79 79)⟩,⟨⟨(R u20 Z996 20),Z6242,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z7540 u104 104) u116 116),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z3320,Z4912⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5217 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1249 u84 84),(R Z6656 u116 116),(R Z1249 u84 84),(R Z1249 u84 84)⟩,(R u45 Z2331 45),Z3712⟩,⟨⟨(R u72 Z382 72),Z5459,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u29 Z1503 29),(R Z6876 u123 123),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2613 113),Z4094⟩,⟨⟨(R u108 (R u92 Z611 92) 108),(R Z5998 u104 104),(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,⟨Z1818,Z7315,Z1818,Z1818⟩,(R (R Z2889 u104 104) u116 116),Z4426⟩,⟨⟨Z1107,(R Z6378 u116 116),Z1107,Z1107⟩,⟨(R u109 Z2116 109),(R Z7570 u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3384,Z4955⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5238 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1345 92),(R Z6758 u116 116),(R u92 Z1345 92),(R u92 Z1345 92)⟩,(R u45 Z2394 45),Z3767⟩,⟨⟨Z462,Z5577,Z462,Z462⟩,⟨(R u29 Z1555 29),(R Z7011 u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2764,(R (R Z4195 u15 15) u79 79)⟩,⟨⟨(R u16 Z793 16),Z6052,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7390 u123 123),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u109 (R u93 Z3150 93) 109),Z4534⟩,⟨⟨Z1138,Z6430,Z1138,Z1138⟩,⟨Z2209,(R Z7626 u128 128),Z2209,Z2209⟩,Z3527,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5088,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1192,(R Z6488 u123 123),Z1192,Z1192⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z7742 u104 104) u116 116),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,Z3613⟩,⟨⟨(R Z270 u8 8),(R (R Z5268 u15 15) u79 79),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z6804 u123 123),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,(R u113 Z2511 113),Z3856⟩,⟨⟨Z510,Z5742,Z510,Z510⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7206,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2820,(R (R Z4220 u15 15) u79 79)⟩,⟨⟨(R u20 Z941 20),Z6178,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1968,(R Z7523 u104 104),Z1968,Z1968⟩,(R u62 Z3266 62),Z4696⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5173,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1216,Z6584,Z1216,Z1216⟩,⟨(R u109 Z2317 109),(R (R (R Z7816 u104 104) u122 122) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3651⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z5299 u15 15) u79 79),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u93 Z1489 93),(R Z6845 u122 122),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2554 113),Z3885⟩,⟨⟨Z567,Z5960,Z567,Z567⟩,⟨Z1762,(R (R Z7266 u104 104) u116 116),Z1762,Z1762⟩,Z2852,Z4326⟩,⟨⟨(R u20 Z1005 20),Z6258,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z2042,(R (R Z7544 u104 104) u123 123),Z2042,Z2042⟩,Z3333,(R (R Z4923 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5223 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1292 93),(R (R Z6670 u116 116) u128 128),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u62 (R u45 Z2335 45) 62),Z3719⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z5477,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6918,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R Z2649 u60 60),(R (R Z4122 u15 15) u79 79)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6010,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1824,(R Z7331 u128 128),Z1824,Z1824⟩,(R u49 Z2895 49),Z4446⟩,⟨⟨Z1116,(R Z6398 u128 128),Z1116,Z1116⟩,⟨Z2136,(R Z7591 u116 116),Z2136,Z2136⟩,Z3422,Z4966⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5243 u15 15) u79 79),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1380,Z6769,Z1380,Z1380⟩,(R u109 Z2420 109),Z3795⟩,⟨⟨Z475,Z5607,Z475,Z475⟩,⟨(R u29 Z1568 29),Z7054,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2776,(R (R Z4202 u15 15) u79 79)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6065,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1925,Z7492,Z1925,Z1925⟩,(R u62 (R Z3180 u61 61) 62),Z4554⟩,⟨⟨Z1142,(R Z6444 u123 123),Z1142,Z1142⟩,⟨(R u108 Z2217 108),(R Z7652 u104 104),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3536,Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5101,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1197,Z6536,Z1197,Z1197⟩,⟨(R u45 Z2297 45),(R Z7761 u123 123),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3619⟩,⟨⟨Z281,(R (R Z5273 u15 15) u79 79),Z281,Z281⟩,⟨(R u29 Z1470 29),Z6813,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2516 113),Z3868⟩,⟨⟨(R Z533 u15 15),Z5757,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7215,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u103 Z2827 103),(R (R Z4231 u15 15) u79 79)⟩,⟨⟨(R Z984 u84 84),(R Z6202 u104 104),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1973 u104 104),(R Z7529 u123 123),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3274,Z4720⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5208 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1231,(R (R Z6608 u104 104) u116 116),Z1231,Z1231⟩,⟨(R u109 Z2322 109),(R Z7844 u123 123),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3675⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),(R (R Z5309 u15 15) u79 79),(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨(R u93 Z1494 93),(R (R Z6857 u104 104) u116 116),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2576 49),(R (R Z4055 u15 15) u79 79)⟩,⟨⟨Z593,Z5980,Z593,Z593⟩,⟨(R Z1787 u39 39),(R Z7285 u123 123),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2857,Z4354⟩,⟨⟨(R u29 Z1044 29),(R Z6286 u123 123),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z7554 u116 116) u122 122),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,Z3351,(R (R Z4927 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5228 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1316,(R Z6682 u123 123),Z1316,Z1316⟩,(R u109 Z2356 109),Z3737⟩,⟨⟨Z406,Z5502,Z406,Z406⟩,⟨(R u93 Z1527 93),Z6950,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2720 113),Z4138⟩,⟨⟨Z714,(R Z6020 u122 122),Z714,Z714⟩,⟨Z1831,(R Z7354 u104 104),Z1831,Z1831⟩,(R u62 Z2964 62),Z4466⟩,⟨⟨Z1121,Z6404,Z1121,Z1121⟩,⟨(R Z2159 u44 44),(R (R Z7606 u104 104) u116 116),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3434,Z4980⟩⟩,⟨⟨⟨Z176,(R (R Z5249 u15 15) u79 79),Z176,Z176⟩,⟨(R Z1384 u28 28),Z6774,(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R Z2456 u44 44),Z3823⟩,⟨⟨Z491,Z5643,Z491,Z491⟩,⟨(R u93 Z1590 93),Z7086,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2783,(R (R Z4207 u15 15) u79 79)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6078 u116 116),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1937,(R Z7498 u122 122),Z1937,Z1937⟩,Z3211,Z4594⟩,⟨⟨Z1146,Z6454,Z1146,Z1146⟩,⟨(R Z2241 u123 123),(R Z7662 u104 104),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3566,(R (R Z5058 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21038 ok21038)
