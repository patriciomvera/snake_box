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
private def s40938 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881521099734106302) (lf 882783598196326414) (lf 57349)) (node (lf 3154436103) (lf 1080949679992627228) (lf 1108013059601662032) (lf 3154436103)) (node (lf 565315) (lf 7527082324569524437036) (lf 565315) (lf 565315)) (node (lf 106390194929471084095537232) (lf 90170356072484) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 11208351879) (lf 3490079) (lf 747680007421476886) (lf 11208351879)) (node (lf 8707709976289488486564) (lf 918839882200645667) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 110514274869385) (lf 8265096207105371308084) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 1098986071620747332) (lf 15638257863) (lf 15638257863))) (node (node (lf 11812307080) (lf 3211601) (lf 9076680879959936892964) (lf 11812307080)) (node (lf 12148170899) (lf 7822122132363240767512) (lf 12148170899) (lf 12148170899)) (node (lf 1513271052884082760) (lf 9371954912317672259668) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 132507192090799) (lf 6493920521460625080328) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 48929945346069) (lf 3187075) (lf 882802289357127728) (lf 48929945346069)) (node (lf 417835) (lf 8855401009271242670104) (lf 417835) (lf 417835)) (node (lf 12691792317210438565960) (lf 1130493675953225742) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 7852564533) (lf 9445777875628221857800) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1138823) (lf 17249067201) (lf 675621313871790100) (lf 1138823)) (node (lf 3288637449) (lf 1008900885470511148) (lf 9076870070726705397868) (lf 3288637449)) (node (lf 125907840344261) (lf 8855337969871575646252) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 91269867634726) (lf 1925349) (lf 1925349))) (node (node (lf 900803497552822404) (lf 3391789) (lf 882787995705966614) (lf 900803497552822404)) (node (lf 91277957880799342247591950) (lf 918844288233209928) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1925323) (lf 8265060179407863906358) (lf 1925323) (lf 1925323)) (node (lf 15638241481) (lf 16845045840) (lf 15638241481) (lf 15638241481))) (node (node (lf 46732801122309) (lf 3293529) (lf 1071946878650351652) (lf 46732801122309)) (node (lf 12148170901) (lf 6715398552731947221016) (lf 12148170901) (lf 12148170901)) (node (lf 48933972254741) (lf 882790748243132424) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946281) (lf 6493992579054663139336) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269899) (lf 734172511369134104) (lf 1062946276331159600) (lf 1269899)) (node (lf 2056347) (lf 7527055294175667142684) (lf 2056347) (lf 2056347)) (node (lf 1827027) (lf 1130537656418992142) (lf 1827027) (lf 1827027)) (node (lf 113039213249465437307715638) (lf 8560027917512914272268) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 2483134469) (lf 3293443) (lf 8560036929110215540756) (lf 2483134469)) (node (lf 11611234443) (lf 819754099167117364) (lf 11611234443) (lf 11611234443)) (node (lf 14430052551) (lf 7822284274044454305838) (lf 14430052551) (lf 14430052551)) (node (lf 7852597349) (lf 882802294390292528) (lf 7852597349) (lf 7852597349))) (node (node (lf 11610988683) (lf 3473719) (lf 9003056025554968707094) (lf 11610988683)) (node (lf 8781505959783715651726) (lf 1080976073842098252) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947084) (lf 8265060184905422045248) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194637) (lf 134150821412952) (lf 7584194637) (lf 7584194637))) (node (node (lf 117108525670533) (lf 3260771) (lf 792724799788285990) (lf 117108525670533)) (node (lf 11437512784544503578662) (lf 8855247886883911794712) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1098995421161226388) (lf 1130538755527983112) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 70926084153393) (lf 8707610875103090622472) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 794653) (lf 954852741401444376) (lf 891820484265033796) (lf 794653)) (node (lf 12685058221) (lf 7527136358968959959068) (lf 12685058221) (lf 12685058221)) (node (lf 761941) (lf 1062934734143586324) (lf 761941) (lf 761941)) (node (lf 16577896681) (lf 8707754992490189996044) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1105927) (lf 3162383) (lf 6125057705276382412822) (lf 1105927)) (node (lf 97318390292645) (lf 864791194952532022) (lf 97318390292645) (lf 97318390292645)) (node (lf 57730333745223) (lf 9371900848231422787630) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 1107982275759226928) (lf 15906676901) (lf 15906676901))) (node (node (lf 1215997189164187654) (lf 3227973) (lf 7305703376888051138596) (lf 1215997189164187654)) (node (lf 132503030849709) (lf 1080987066810892384) (lf 132503030849709) (lf 132503030849709)) (node (lf 13624729743) (lf 9371864833728054919240) (lf 13624729743) (lf 13624729743)) (node (lf 1080994218401956012) (lf 1130537662727225452) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 100615582834835) (lf 3285391) (lf 1044926379995037734) (lf 100615582834835)) (node (lf 135801968320663) (lf 7527172385566955733016) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951430) (lf 85221547048972) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153054011731837160) (lf 8560172030501967134728) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1466531) (lf 864780749122306076) (lf 108857557385286) (lf 1466531)) (node (lf 12953575599) (lf 9371864809538799108124) (lf 12953575599) (lf 12953575599)) (node (lf 8523604055) (lf 1130533258909286422) (lf 8523604055) (lf 8523604055)) (node (lf 1711438234930479164) (lf 7231862345302922264590) (lf 1711438234930479164) (lf 1711438234930479164))))) (node (node (node (node (lf 548869) (lf 2105473) (lf 8560181040999756775438) (lf 548869)) (node (lf 127005875364007) (lf 810742501865848876) (lf 1108015258624950352) (lf 127005875364007)) (node (lf 1614019) (lf 7084369473998944649260) (lf 1614019) (lf 1614019)) (node (lf 140752589668572) (lf 1062939682415673380) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 13356032135) (lf 3326241) (lf 9002758787979561713686) (lf 13356032135)) (node (lf 8707709976289488437388) (lf 954868679756505152) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 110514207752328) (lf 8855446060660679245876) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040911015) (lf 1153059506470518852) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 3342673) (lf 8707755005684329529380) (lf 12013707411)) (node (lf 16308920467) (lf 9371648634557661675544) (lf 16308920467) (lf 16308920467)) (node (lf 1728595) (lf 698134917183275016) (lf 1728595) (lf 1728595)) (node (lf 17114734831) (lf 8707529810309797806088) (lf 17114734831) (lf 17114734831))) (node (node (lf 1677893641) (lf 3416479) (lf 9445615768031868780592) (lf 1677893641)) (node (lf 1548459) (lf 9372026936926361485336) (lf 1548459) (lf 1548459)) (node (lf 12691792317210304249880) (lf 882790748645785614) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16443662517) (lf 9445804897225986129928) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1204363) (lf 17248952545) (lf 7305649324896429572116) (lf 1204363)) (node (lf 1333091880531165192) (lf 1080971124496269356) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 117111747289221) (lf 7896161321232462676012) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 1044926383417786406) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3359023) (lf 8560181045397803286550) (lf 11476770955)) (node (lf 97318524510351) (lf 1008916274136809539) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388921869) (lf 8855401025763917086774) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449976939) (lf 138004547862608) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840616371656237060) (lf 3440987) (lf 8781695104366632828964) (lf 83418980840616371656237060)) (node (lf 12685058197) (lf 7822203197156533583896) (lf 12685058197) (lf 12685058197)) (node (lf 102762089264516544363790356) (lf 85221278613512) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913489) (lf 738665111585325064) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 103914386137229) (lf 774702703288090648) (lf 8707908134668730171440) (lf 103914386137229)) (node (lf 4362575917) (lf 7084360458003596869660) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 1130494775867523092) (lf 1728715) (lf 1728715)) (node (lf 17114783975) (lf 9445471633052583362572) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 8560081965106489327636) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 918833290969448500) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118210990497927) (lf 9371810776238875213870) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693637) (lf 96767425773616) (lf 7315693637) (lf 7315693637))) (node (node (lf 11610988677) (lf 3440955) (lf 9445795897723312766998) (lf 11610988677)) (node (lf 3288719405) (lf 963886881576763476) (lf 3288719405) (lf 3288719405)) (node (lf 112713566560397) (lf 8265096213702441074752) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 1130533264412213352) (lf 7315497005) (lf 7315497005))) (node (node (lf 7822230220957885309074) (lf 3178857) (lf 9076590809066900946982) (lf 7822230220957885309074)) (node (lf 93696104730988573316399126) (lf 7527091320773662916632) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426915254343) (lf 698139315498287116) (lf 65426915254343) (lf 65426915254343)) (node (lf 111225898279995991998988336) (lf 7305703361494888349704) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 4362313753) (lf 1008889885857439768) (lf 1062957271447371844) (lf 4362313753)) (node (lf 1564735) (lf 8855301932278463594524) (lf 1564735) (lf 1564735)) (node (lf 761885) (lf 1153059503249293332) (lf 761885) (lf 761885)) (node (lf 2023657) (lf 1044912086343942156) (lf 2023657) (lf 2023657)))) (node (node (node (lf 4764803079) (lf 3195157) (lf 738672807629848598) (lf 4764803079)) (node (lf 130303739125901) (lf 954863182198366262) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874309) (lf 8264961099116549947444) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 891820488761327684) (lf 1892455) (lf 1892455))) (node (node (lf 1171591) (lf 3162439) (lf 8707655926492527198244) (lf 1171591)) (node (lf 12953460909) (lf 1144037461594194016) (lf 12953460909) (lf 12953460909)) (node (lf 130856783528134) (lf 9371900862525073948744) (lf 130856783528134) (lf 130856783528134)) (node (lf 69826572574827) (lf 1153059509154873452) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 118209782161559) (lf 3482023) (lf 1153012772662542374) (lf 118209782161559)) (node (lf 12953510041) (lf 8855337958876459368472) (lf 12953510041) (lf 12953510041)) (node (lf 1108007568553853078) (lf 1044920335097200652) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153054011597586608) (lf 8560181037701221892104) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 3557072901) (lf 918823944650850332) (lf 1062958370959065158) (lf 3557072901)) (node (lf 17114325167) (lf 8265105201110486532124) (lf 17114325167) (lf 17114325167)) (node (lf 1843423) (lf 1107970730551590934) (lf 1843423) (lf 1843423)) (node (lf 2089087) (lf 8560027918612425900046) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 286739) (lf 70927023743073) (lf 1152999578523009038) (lf 286739)) (node (lf 1035927981061849222) (lf 864785690951942188) (lf 1108013059601662040) (lf 1035927981061849222)) (node (lf 1613893) (lf 7822284272944942678060) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 1153011674963247140) (lf 876645) (lf 876645))) (node (node (lf 9740205143286557491204) (lf 3260711) (lf 792716003158392854) (lf 9740205143286557491204)) (node (lf 26941189316623) (lf 1008911880586788928) (lf 26941189316623) (lf 26941189316623)) (node (lf 127556839309448) (lf 7822284278442500816950) (lf 127556839309448) (lf 127556839309448)) (node (lf 1908841) (lf 1044943975603830854) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 3539285) (lf 1044925280483409956) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 7084324427007554584600) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295916691) (lf 698139315229851656) (lf 14295916691) (lf 14295916691)) (node (lf 140203773485231) (lf 6124994647185017716744) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10330573011789929414664) (lf 3539325) (lf 9076689893756261417008) (lf 10330573011789929414664)) (node (lf 1564843) (lf 7527046286976412385308) (lf 1564843) (lf 1564843)) (node (lf 778315) (lf 137998239399950) (lf 778315) (lf 778315)) (node (lf 2023543) (lf 6051198665889813790732) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597587) (lf 1157564758318907584) (lf 8707601874500905631764) (lf 1597587)) (node (lf 1333122667527831560) (lf 819750800632234030) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 8412670170696942895236) (lf 9371954890327439704108) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 1071947981182058534) (lf 1990891) (lf 1990891))) (node (node (lf 42334217674763) (lf 3375413) (lf 1153003976569520150) (lf 42334217674763)) (node (lf 131404458762415) (lf 954875276826345507) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928820162629) (lf 7527172407557188288576) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 138005219033168) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339626131) (lf 3375457) (lf 9003074047650059616292) (lf 99516339626131)) (node (lf 103915996881045) (lf 9371729699350954491928) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470319301) (lf 1044920334828765192) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129856716849) (lf 9002749773083725561864) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 990895282651873428) (lf 819738699561877528) (lf 8781713125362212110384) (lf 990895282651873428)) (node (lf 4094074909) (lf 8264952078723155656732) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 1130511268542185492) (lf 1663131) (lf 1663131)) (node (lf 16577781943) (lf 8707610877302113878028) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221568645) (lf 3211529) (lf 882786896194338836) (lf 13221568645)) (node (lf 59926672416781) (lf 963869282075697204) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 8855337970971087274030) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1044931880975925296) (lf 6778560549) (lf 6778560549))) (node (node (lf 13758734477) (lf 3350935) (lf 747687703466000420) (lf 13758734477)) (node (lf 7583703087) (lf 1080980469741125716) (lf 7583703087) (lf 7583703087)) (node (lf 130306960629901) (lf 8855401031261475225664) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307900154029) (lf 1130537662458789992) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 3309929) (lf 882796792335859750) (lf 1237015)) (node (lf 12819292327) (lf 9371765728147973521432) (lf 12819292327) (lf 12819292327)) (node (lf 65426780905495) (lf 747682759690207244) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107185) (lf 8707655911099364409352) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1297089473536032792) (lf 1080953530968047640) (lf 8707908145663846449220) (lf 1297089473536032792)) (node (lf 8523358271) (lf 7896107269240841109532) (lf 8523358271) (lf 8523358271)) (node (lf 14832804045) (lf 882790749182656534) (lf 14832804045) (lf 14832804045)) (node (lf 2105577) (lf 9445795892225754628108) (lf 2105577) (lf 2105577)))) (node (node (node (lf 2617434119) (lf 3277079) (lf 8781388851895389683734) (lf 2617434119)) (node (lf 103915728511117) (lf 1008906378532118582) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259970569) (lf 7896071253637961613364) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 107762542116932) (lf 7047274535) (lf 7047274535))) (node (node (lf 11879440525) (lf 3293511) (lf 9445525689442251440164) (lf 11879440525)) (node (lf 1080969475564880044) (lf 1144046255204073539) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130856783495310) (lf 8265096220299510841420) (lf 130856783495310) (lf 130856783495310)) (node (lf 69826572574767) (lf 1153059509691744372) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 963853893275631750) (lf 3342709) (lf 8707908129171172032550) (lf 963853893275631750)) (node (lf 1581237) (lf 8265060162915189489688) (lf 1581237) (lf 1581237)) (node (lf 48934106603545) (lf 1071941932861472780) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577880275) (lf 1071931485487497224) (lf 16577880275) (lf 16577880275))) (node (node (lf 99517413499013) (lf 954870333855924252) (lf 9076861042636729712710) (lf 99517413499013)) (node (lf 11806492703664705601584) (lf 9371954881531346681884) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 2089183) (lf 1130494776941264932) (lf 2089183) (lf 2089183)) (node (lf 14093889002893308969022) (lf 9445471634152094990350) (lf 14093889002893308969022) (lf 14093889002893308969022))))) (node (node (node (node (lf 1138821) (lf 8657838145) (lf 9445795893325266255886) (lf 1138821)) (node (lf 7046750245) (lf 954857684640227372) (lf 8781713156148537688168) (lf 7046750245)) (node (lf 97926681079912863791333380) (lf 9371810775139363586092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843843) (lf 882796796832153638) (lf 843843) (lf 843843))) (node (node (lf 10268778629) (lf 3408169) (lf 8781442895090918227990) (lf 10268778629)) (node (lf 61026049810447) (lf 1080969471201927232) (lf 61026049810447) (lf 61026049810447)) (node (lf 12175328511995280900106) (lf 9371810780636921724982) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132506789404873) (lf 1130534361642156102) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 29139004497941) (lf 3178841) (lf 1107975676206120996) (lf 29139004497941)) (node (lf 11363716799950764785700) (lf 8264916047727113371672) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8929188018558074372242) (lf 747682759421771784) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040911023) (lf 675614716802023432) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268876937) (lf 3441023) (lf 1062946276331094064) (lf 10268876937)) (node (lf 1466523) (lf 9371720694350722990108) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 1130531059349127182) (lf 1810643) (lf 1810643)) (node (lf 69826975031351) (lf 7231862344203410636812) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 6494001592850987663380) (lf 1409359877)) (node (lf 7181017131) (lf 1008901980485607470) (lf 7181017131) (lf 7181017131)) (node (lf 12027664485213765386246) (lf 7896026214343152943150) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990819) (lf 1107976778201088038) (lf 1990819) (lf 1990819))) (node (node (lf 9887797112474035109892) (lf 3522869) (lf 1107967979624792086) (lf 9887797112474035109892)) (node (lf 131403384938639) (lf 1008918477656555596) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 8855337980866691924032) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 129752774836312) (lf 1941613) (lf 1941613))) (node (node (lf 117108525703317) (lf 3514795) (lf 9445831934216913190948) (lf 117108525703317)) (node (lf 65424633258023) (lf 7527082313574408159256) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470204565) (lf 1071941932593037320) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926084186193) (lf 7231871349203642138632) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 4228046863) (lf 878307490654584856) (lf 9445804919216218685488) (lf 4228046863)) (node (lf 499741) (lf 7379517370382741323804) (lf 499741) (lf 499741)) (node (lf 6510321741) (lf 85222083985428) (lf 6510321741) (lf 6510321741)) (node (lf 140204310323383) (lf 792710506137124876) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 11074183301) (lf 3178765) (lf 1153002877057957908) (lf 11074183301)) (node (lf 90673421184014633310388236) (lf 1080962877555081268) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 40136939708425) (lf 8265060175009817395246) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 1071953478740197424) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046286980775231620) (lf 3522881) (lf 9002758795676143108132) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 1008923970718318659) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062970472097464460) (lf 9372026958916594040896) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307497500845) (lf 1153059508886437992) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3691175955) (lf 3309933) (lf 891803991590617126) (lf 3691175955)) (node (lf 16577388711) (lf 7896071238244798824472) (lf 16577388711) (lf 16577388711)) (node (lf 118211661586583) (lf 882790748511567884) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419347177) (lf 9445525674049088651272) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 417827) (lf 774708756574732316) (lf 8781713136357328388164) (lf 417827)) (node (lf 516143) (lf 7822338307344378200092) (lf 516143) (lf 516143)) (node (lf 1826911) (lf 137998776270870) (lf 1826911) (lf 1826911)) (node (lf 2056427) (lf 6493929531958414721038) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134560903) (lf 3522845) (lf 6494001593950499291158) (lf 10134560903)) (node (lf 130304812884133) (lf 900825483422728227) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333745161) (lf 8265042163909842763828) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798631) (lf 1062957274601717828) (lf 7986798631) (lf 7986798631))) (node (node (lf 9530605704) (lf 3375437) (lf 8560172045895129923620) (lf 9530605704)) (node (lf 7717953587) (lf 6715317487938654404632) (lf 7717953587) (lf 7717953587)) (node (lf 62128917192781) (lf 9371954907919625748556) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503521126143666995246) (lf 9445372551661757775880) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 963870385950048390) (lf 3277175) (lf 9445795906519405789222) (lf 963870385950048390)) (node (lf 499763) (lf 8265096191712208519192) (lf 499763) (lf 499763)) (node (lf 53332287332425) (lf 1107970729880502284) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007157) (lf 1062924286098604040) (lf 2007157) (lf 2007157))) (node (node (lf 1026919682161262724) (lf 1008895937198424092) (lf 129749620555856) (lf 1026919682161262724)) (node (lf 12953559217) (lf 7527055302971760164908) (lf 12953559217) (lf 12953559217)) (node (lf 70925010280529) (lf 1130511269615927332) (lf 70925010280529) (lf 70925010280529)) (node (lf 141304358953199) (lf 792711605111881742) (lf 141304358953199) (lf 141304358953199)))))) (node (node (node (node (node (lf 90117) (lf 9445881521099733975230) (lf 8560172033800502018062) (lf 90117)) (node (lf 6912598055) (lf 1144003926019784732) (lf 1153049056546455632) (lf 6912598055)) (node (lf 581699) (lf 7896017206044386557996) (lf 581699) (lf 581699)) (node (lf 140752589668572) (lf 137999715860516) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 13355835527) (lf 3211553) (lf 8560036930209727168534) (lf 13355835527)) (node (lf 8707655931444491223180) (lf 918839888039215168) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595147913) (lf 8855392017465150701620) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 1130537660042870852) (lf 15638257831) (lf 15638257831))) (node (node (lf 1204243) (lf 3244369) (lf 891802891542118436) (lf 1204243)) (node (lf 16308936883) (lf 7895909108658213191704) (lf 16308936883) (lf 16308936883)) (node (lf 1513271053890756684) (lf 8855446079352376918102) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 140203907735783) (lf 666607517010395144) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1677910025) (lf 3219847) (lf 882802289893998640) (lf 1677910025)) (node (lf 1414164371881738282) (lf 9371909843336049639448) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 12691792317210438565912) (lf 1130494775464869902) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 7852433461) (lf 9003074032256896827400) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1204359) (lf 141304358904033) (lf 6125057704176870785044) (lf 1204359)) (node (lf 7046832165) (lf 1008900880973979692) (lf 9076897092324469669996) (lf 7046832165)) (node (lf 112713432342661) (lf 7822338316140471222316) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 137999850012710) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3440941) (lf 8560172038198548529174) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 963880282359513160) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663115) (lf 9371864823832450269238) (lf 1663115) (lf 1663115)) (node (lf 16175145161) (lf 127553751547984) (lf 16175145161) (lf 16175145161))) (node (node (lf 83417800140907063963435012) (lf 3342681) (lf 1107975676206186532) (lf 83417800140907063963435012)) (node (lf 99517816152213) (lf 7084333434206809341976) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327403610133) (lf 1130511267736879112) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946257) (lf 7231862342004387381256) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1286173) (lf 702645109250031640) (lf 1071953475720118320) (lf 1286173)) (node (lf 9224227824150015983770) (lf 7895990175650529263644) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827019) (lf 698140415546802196) (lf 1827019) (lf 1827019)) (node (lf 17114783987) (lf 8707601870102859120652) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 8707610881700160389140) (lf 4630618117)) (node (lf 15772000427) (lf 819754092724666420) (lf 15772000427) (lf 15772000427)) (node (lf 15503794375) (lf 7896071250339426730030) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 1130511270421233712) (lf 7047258181) (lf 7047258181))) (node (node (lf 13758472331) (lf 3506487) (lf 9076843001849941131286) (lf 13758472331)) (node (lf 8781505959783715618958) (lf 1144026463994478659) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939107644646129676) (lf 8855355995265201438784) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194605) (lf 138005084799064) (lf 7584194605) (lf 7584194605))) (node (node (lf 117110136348821) (lf 3309923) (lf 8560081975002093977638) (lf 117110136348821)) (node (lf 11437512784544503578646) (lf 9371756720948718764056) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002017000365523092) (lf 1153006725885853704) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129454063665) (lf 9002758780282980319240) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 532505) (lf 954846689523949592) (lf 8560181070686570725444) (lf 532505)) (node (lf 12685058205) (lf 7822284264148849655836) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 1071941933398343700) (lf 6241820701) (lf 6241820701)) (node (lf 2023669) (lf 76971720179724) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1006706695) (lf 3211535) (lf 6493992586751244533782) (lf 1006706695)) (node (lf 97318390292621) (lf 864791188510081078) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933166964745) (lf 8265105211006091182126) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 1130538758212337712) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222795) (lf 3260741) (lf 792723699739787300) (lf 11745222795)) (node (lf 12953460911) (lf 1080987063388209219) (lf 12953460911) (lf 12953460911)) (node (lf 16040845511) (lf 7896161336625625464904) (lf 16040845511) (lf 16040845511)) (node (lf 1067481769849749676) (lf 1108015261108060268) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118207768879251) (lf 3375473) (lf 1062940778772955174) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 7822320290746845429784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917328870719638) (lf 137998105182220) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1085498367919587504) (lf 9445615746041636225032) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1351717) (lf 864776894858919964) (lf 1044943972181082182) (lf 1351717)) (node (lf 17114341567) (lf 7896161312436369653788) (lf 17114341567) (lf 17114341567)) (node (lf 778327) (lf 1071941933532561430) (lf 778327) (lf 778327)) (node (lf 1711438234930348092) (lf 7305649321597894688782) (lf 1711438234930348092) (lf 1711438234930348092))))) (node (node (node (node (lf 286727) (lf 8658083953) (lf 78071231807502) (lf 286727)) (node (lf 819750800901554310) (lf 810742495423397932) (lf 1153051255569743952) (lf 819750800901554310)) (node (lf 1630403) (lf 8264961094718503436332) (lf 1630403) (lf 1630403)) (node (lf 17181712606) (lf 1130533259848810532) (lf 17181712606) (lf 17181712606))) (node (node (lf 7305658333200028598407) (lf 3309861) (lf 9076545764274534137878) (lf 7305658333200028598407)) (node (lf 1433647) (lf 963875884313002048) (lf 1433647) (lf 1433647)) (node (lf 1044945627757707400) (lf 9371954894725486215220) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577781959) (lf 138001997496390) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161191059) (lf 3375445) (lf 8781541981979301953572) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 6420241640352802766872) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 1130480481410842632) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735727) (lf 9002677715489687502856) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5972893717) (lf 3441021) (lf 891809488611885104) (lf 5972893717)) (node (lf 1548443) (lf 6420241642551826022428) (lf 1548443) (lf 1548443)) (node (lf 778333) (lf 1130511268139532302) (lf 778333) (lf 778333)) (node (lf 16443547861) (lf 9445831918823750402056) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1335435) (lf 17248952513) (lf 738671708118220820) (lf 1335435)) (node (lf 1333122667527847972) (lf 1144008874291871788) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 8412670172896167502018) (lf 8265096202707324796972) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 1130531060959739942) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3408175) (lf 82469278318614) (lf 11476787339)) (node (lf 105015240155303) (lf 1008916280780783688) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928551710789) (lf 9371909859828724056118) (lf 59928551710789) (lf 59928551710789)) (node (lf 13355938164705535279146) (lf 138004682096720) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 86321931657363) (lf 3473755) (lf 9003056033251550101540) (lf 86321931657363)) (node (lf 12148056213) (lf 7895990173451506008088) (lf 12148056213) (lf 12148056213)) (node (lf 102762974726248130400632852) (lf 137997836746760) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913457) (lf 8560027915313891016712) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 121506572181645) (lf 783715955561054232) (lf 8781695110963702595632) (lf 121506572181645)) (node (lf 4362575901) (lf 7379508363183486566428) (lf 4362575901) (lf 4362575901)) (node (lf 2056403) (lf 792718756500865044) (lf 2056403) (lf 2056403)) (node (lf 17114783959) (lf 6494001588452941152268) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9002803822876323872788) (lf 9463472261)) (node (lf 1417261) (lf 918833285130903604) (lf 1417261) (lf 1417261)) (node (lf 15503909063) (lf 7527172397661583638574) (lf 15503909063) (lf 15503909063)) (node (lf 7315693605) (lf 138000521101360) (lf 7315693605) (lf 7315693605))) (node (node (lf 13758472325) (lf 3473723) (lf 6494001601647080685604) (lf 13758472325)) (node (lf 35737416622125) (lf 1008922875703066708) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960629957) (lf 8855392024062220468288) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016382146554406048989228) (lf 1071984265065775208) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7822230218758660702340) (lf 3211625) (lf 9445525690541763067942) (lf 7822230218758660702340)) (node (lf 12282388647) (lf 7896026202248525037592) (lf 12282388647) (lf 12282388647)) (node (lf 48934106488855) (lf 698140415009931276) (lf 48934106488855) (lf 48934106488855)) (node (lf 111225898279994892218925104) (lf 792708306576998408) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 6509797401) (lf 1008895936929988632) (lf 1153029265336959044) (lf 6509797401)) (node (lf 4362592311) (lf 9371810766343270563868) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 738675561106538518) (lf 15101305045) (lf 15101305045)) (node (lf 17248985321) (lf 1062926485121859596) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1543626759) (lf 3277077) (lf 738672808166719510) (lf 1543626759)) (node (lf 103915728511141) (lf 963870386754863158) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120437257) (lf 7379562419573154644020) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 1130512371275055172) (lf 7449944167) (lf 7449944167))) (node (node (lf 1433743) (lf 3211591) (lf 8781442902787499622436) (lf 1433743)) (node (lf 132504104607917) (lf 1144037459110920259) (lf 132504104607917) (lf 132504104607917)) (node (lf 122059348295822) (lf 8265105225299742343240) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129856929839) (lf 1099009161364930670) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118209782145171) (lf 3195253) (lf 1044926379995103270) (lf 118209782145171)) (node (lf 1581239) (lf 9371846792941266337816) (lf 1581239) (lf 1581239)) (node (lf 9076798001593970114710) (lf 1130531059214909452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913395) (lf 9445624753240890982408) (lf 7986913395) (lf 7986913395))) (node (node (lf 29140078338053) (lf 918820090991370268) (lf 1153030364848652358) (lf 29140078338053)) (node (lf 1144019871287656622) (lf 8855401011470265925660) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 17114603743) (lf 1153006726825377814) (lf 17114603743) (lf 17114603743)) (node (lf 70927023792239) (lf 8707601871202370748430) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 548883) (lf 70927023743041) (lf 1044913185855569934) (lf 548883)) (node (lf 8486322024707295297670) (lf 900814488306475052) (lf 1153049056546455640) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 7896071249239915102252) (lf 46734412161093) (lf 46734412161093)) (node (lf 942181) (lf 1153059504323035172) (lf 942181) (lf 942181))) (node (node (lf 10268778631) (lf 3309863) (lf 792716003695263766) (lf 10268778631)) (node (lf 61026184060967) (lf 1008911876090257472) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663051) (lf 7896071254737473241142) (lf 1663051) (lf 1663051)) (node (lf 7584161865) (lf 1130531063107223622) (lf 7584161865) (lf 7584161865))) (node (node (lf 1220629) (lf 3359063) (lf 1062939679261327396) (lf 1220629)) (node (lf 64324987412501) (lf 7379472332187444281368) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309215443) (lf 698140414741495816) (lf 16309215443) (lf 16309215443)) (node (lf 16040943791) (lf 6493929528659879837704) (lf 16040943791) (lf 16040943791))) (node (node (lf 84122774184073) (lf 3359103) (lf 9445624775231123537968) (lf 84122774184073)) (node (lf 1564827) (lf 7895981168451274506268) (lf 1564827) (lf 1564827)) (node (lf 680011) (lf 85221681332238) (lf 680011) (lf 680011)) (node (lf 69826975260759) (lf 6051207673089068548108) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 9002749779680795328532) (lf 7158066364012550996100)) (node (lf 1400875) (lf 864786796906020910) (lf 1400875) (lf 1400875)) (node (lf 8412670172895966150788) (lf 7084360467899201519662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 1130534359494672422) (lf 1925315) (lf 1925315))) (node (node (lf 42334217674757) (lf 3391797) (lf 1044917583902081046) (lf 42334217674757)) (node (lf 131403519221903) (lf 954875282128011340) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388872717) (lf 7822320312737077985344) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 140754333728848) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525670547) (lf 3408225) (lf 9076861023945032040484) (lf 117108525670547)) (node (lf 134702322458773) (lf 6715425574329711493144) (lf 134702322458773) (lf 134702322458773)) (node (lf 117112149942421) (lf 1130531058946473992) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926084186217) (lf 9076536749378697986056) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 990895282651873420) (lf 864774695634100248) (lf 9003074054247129382960) (lf 990895282651873420)) (node (lf 499765) (lf 8855247889082935050268) (lf 499765) (lf 499765)) (node (lf 9224371956932425629850) (lf 891797948303196180) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577650871) (lf 9445480640251838119948) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 10000375941) (lf 3227913) (lf 81369766690836) (lf 10000375941)) (node (lf 59926403915789) (lf 1008905283517022260) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453701) (lf 9371846805035894243374) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076773038304034852) (lf 1130531061630828592) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 95118293049477) (lf 3375425) (lf 747687704002871332) (lf 95118293049477)) (node (lf 62126769446959) (lf 1080980466318344259) (lf 62126769446959) (lf 62126769446959)) (node (lf 1062970472097464516) (lf 9371909865326282195008) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057823949) (lf 1108013062084804712) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3691192343) (lf 3359083) (lf 8560172046994641551398) (lf 3691192343)) (node (lf 12819292311) (lf 7379562404179991855128) (lf 12819292311) (lf 12819292311)) (node (lf 103366625961301253300994070) (lf 1130494775330652172) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303419363561) (lf 8781442887394336833544) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 303139) (lf 1080947480969371672) (lf 8781695121958818873412) (lf 303139)) (node (lf 4228309039) (lf 8265042150715703230492) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 1130511268676403222) (lf 14832803997) (lf 14832803997)) (node (lf 140753999134952) (lf 6051198666989325418510) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 4764917767) (lf 3326231) (lf 9002749780780306956310) (lf 4764917767)) (node (lf 130304812916909) (lf 1008913531129298998) (lf 130304812916909) (lf 130304812916909)) (node (lf 57730333810761) (lf 8265006135112823734324) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986864231) (lf 138001863344196) (lf 7986864231) (lf 7986864231))) (node (node (lf 11879440521) (lf 3342663) (lf 7305793448880598712356) (lf 11879440521)) (node (lf 1466419) (lf 6346382606463792283672) (lf 1466419) (lf 1466419)) (node (lf 1071978770662473870) (lf 8855392030659290234956) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826438324271) (lf 1153059509825962102) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 963870386017198226) (lf 3162487) (lf 9003056034351061729318) (lf 963870386017198226)) (node (lf 1482905) (lf 8855355973274968883224) (lf 1482905) (lf 1482905)) (node (lf 53332287348809) (lf 1130534357749841932) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880243) (lf 1107960283043332104) (lf 16577880243) (lf 16577880243))) (node (node (lf 810742502000967812) (lf 963856087935901724) (lf 9445795924111591833670) (lf 810742502000967812)) (node (lf 12953575601) (lf 9372026939125384740892) (lf 12953575601) (lf 12953575601)) (node (lf 1843297) (lf 792723704772952100) (lf 1843297) (lf 1843297)) (node (lf 14093889002893308837950) (lf 6494001589552452780046) (lf 14093889002893308837950) (lf 14093889002893308837950))))) (node (node (node (node (lf 1204357) (lf 70926084087873) (lf 6051207677487115059220) (lf 1204357)) (node (lf 3288653833) (lf 963864884028997667) (lf 9076861061328427384936) (lf 3288653833)) (node (lf 97926681115941660810297348) (lf 7527172396562072010796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843811) (lf 1130511269750145062) (lf 843811) (lf 843811))) (node (node (lf 13490004101) (lf 3457321) (lf 9002803823975835500566) (lf 13490004101)) (node (lf 61026049777679) (lf 1144019869408149568) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679563) (lf 7896107283534492270646) (lf 1679563) (lf 1679563)) (node (lf 15638257865) (lf 1130537660177088582) (lf 15638257865) (lf 15638257865))) (node (node (lf 46731190542357) (lf 3211609) (lf 1153011673150914596) (lf 46731190542357)) (node (lf 11363716799950764785684) (lf 8855211858086892765208) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1744981) (lf 1130494775062216712) (lf 1744981) (lf 1744981)) (node (lf 17114718383) (lf 8559964864919107715080) (lf 17114718383) (lf 17114718383))) (node (node (lf 84122707067016) (lf 3473791) (lf 1071953475720052784) (lf 84122707067016)) (node (lf 2056371) (lf 6641611578635998052380) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 1062934733740933134) (lf 1810635) (lf 1810635)) (node (lf 13798732086116386390102) (lf 7305649320498383061004) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 2483101701) (lf 3227907) (lf 7231871355800711905300) (lf 2483101701)) (node (lf 3154468875) (lf 1008913530592428078) (lf 3154468875) (lf 3154468875)) (node (lf 12027736542807803314182) (lf 8264961095818015064110) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8929278100447367282850) (lf 1130538757541249062) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887797121270128132100) (lf 3359031) (lf 1153003976569585686) (lf 9887797121270128132100)) (node (lf 7010555477762724118670) (lf 1008918473160097859) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947140) (lf 9371846814931498893376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722712141) (lf 138004547862616) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 117108257235077) (lf 3162467) (lf 9445840941416167948324) (lf 117108257235077)) (node (lf 65424633258007) (lf 7822230218754297856024) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098999269653364932) (lf 1098963530357309448) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 70926084186161) (lf 747672310303211528) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1288081174635397134) (lf 900803493190197272) (lf 9445831940813982957616) (lf 1288081174635397134)) (node (lf 12953559221) (lf 8264961085922410414108) (lf 12953559221) (lf 12953559221)) (node (lf 794717) (lf 137998642118676) (lf 794717) (lf 794717)) (node (lf 140204310192311) (lf 882782498684698636) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13221666949) (lf 3195149) (lf 9003074038853966594068) (lf 13221666949)) (node (lf 90673421238059478307651596) (lf 1080962874132160564) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933703852103) (lf 8855355985369596788782) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241445) (lf 1130534360165761072) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3547567) (lf 9076545771971115532324) (lf 1171471)) (node (lf 7583834161) (lf 1008923977362178134) (lf 7583834161) (lf 7583834161)) (node (lf 8707854107422429315212) (lf 7822338331533634011208) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080994218402152652) (lf 1071986464089030764) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5838659591) (lf 3342701) (lf 8707755006783841157158) (lf 5838659591)) (node (lf 16577388695) (lf 8265006119719660945432) (lf 16577388695) (lf 16577388695)) (node (lf 135804653068487) (lf 1130511268005314572) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507057856689) (lf 7305793433487435923464) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1351843) (lf 783715955829489692) (lf 9076861041537218084932) (lf 1351843)) (node (lf 8523341871) (lf 7896125283639350624284) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 85222218203158) (lf 6510338135) (lf 6510338135)) (node (lf 8658002029) (lf 8781325797102559870990) (lf 8658002029) (lf 8658002029)))) (node (node (node (lf 11208302727) (lf 3359007) (lf 7231871356900223533078) (lf 11208302727)) (node (lf 130303739076749) (lf 900825489529700416) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135754491495030974873608) (lf 7822338320538517733428) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 6912794663) (lf 1130533261996294212) (lf 6912794663) (lf 6912794663))) (node (node (lf 96766553849992) (lf 3457357) (lf 8707745998485074772004) (lf 96766553849992)) (node (lf 3691405331) (lf 7084252369413516525592) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192777) (lf 8265105231896812109908) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584176538450182190) (lf 5534689829625983565832) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1253401) (lf 3309943) (lf 9076870032243798425638) (lf 1253401)) (node (lf 499755) (lf 8855392002071987912728) (lf 499755) (lf 499755)) (node (lf 53332287332377) (lf 698139315632504846) (lf 53332287332377) (lf 53332287332377)) (node (lf 7852679253) (lf 1152996279988191240) (lf 7852679253) (lf 7852679253))) (node (node (lf 8412526040113556504708) (lf 1008892084880957468) (lf 130849266401360) (lf 8412526040113556504708)) (node (lf 17248559293) (lf 8264925065921484406828) (lf 17248559293) (lf 17248559293)) (node (lf 6510288977) (lf 891802896575283236) (lf 6510288977) (lf 6510288977)) (node (lf 141304358887615) (lf 8781442890692871716878) (lf 141304358887615) (lf 141304358887615)))))) (node (node (node (node (node (lf 155653) (lf 9445881521099197104318) (lf 891790796914212878) (lf 155653)) (node (lf 88859811120685952352403462) (lf 1144000075715338268) (lf 1071986461069115472) (lf 88859811120685952352403462)) (node (lf 614467) (lf 8264952087519248678956) (lf 614467) (lf 614467)) (node (lf 15101313244) (lf 1044925283906158628) (lf 15101313244) (lf 15101313244))) (node (node (lf 11208417415) (lf 3244321) (lf 8707610882799672016918) (lf 11208417415)) (node (lf 8707709976289488486540) (lf 918839882200670272) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595131529) (lf 9371900851529957670964) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 1107993270875504708) (lf 16577847527) (lf 16577847527))) (node (node (lf 1543675923) (lf 3260753) (lf 891802892078989348) (lf 1543675923)) (node (lf 12282388627) (lf 8264843990133075312664) (lf 12282388627) (lf 12282388627)) (node (lf 1513271053890756680) (lf 9371954913417183887446) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16175194343) (lf 666607517547266056) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972893719) (lf 3375485) (lf 8560172052492199690288) (lf 5972893719)) (node (lf 1564861) (lf 8855446045267516456984) (lf 1564861) (lf 1564861)) (node (lf 12691760790363645214744) (lf 792718756098211854) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 13724904574675183108148) (lf 9076861008551869251592) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1335431) (lf 141304358904001) (lf 6493992585651732906004) (lf 1335431)) (node (lf 7046733833) (lf 1008913530458210348) (lf 9445840980998586548332) (lf 7046733833)) (node (lf 125908377215173) (lf 8265060173910305767468) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 91269867700262) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3457325) (lf 891795194960723990) (lf 1006739467)) (node (lf 91277957943850287122137102) (lf 963880284506996808) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679437) (lf 8265096208204882935862) (lf 1679437) (lf 1679437)) (node (lf 1080992019110461640) (lf 138004279394384) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 83418980732527781374738436) (lf 3359067) (lf 1153011673150980132) (lf 83418980732527781374738436)) (node (lf 134702322573477) (lf 7379481339386699038744) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 891797947497889800) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 7305649318299359805448) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1946329101) (lf 878287699444989976) (lf 1107982273275953200) (lf 1946329101)) (node (lf 1548349) (lf 8264925057125391384604) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 738675560972320788) (lf 2056415) (lf 2056415)) (node (lf 16577880279) (lf 8781388846397831544844) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2483200005) (lf 3326211) (lf 9002758786880050085908) (lf 2483200005)) (node (lf 11745452171) (lf 864790095440904244) (lf 11745452171) (lf 11745452171)) (node (lf 13490512007) (lf 8265006131814288850990) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 891809493645049904) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049483) (lf 3359035) (lf 9445777883324803252246) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 963886874261880867) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 9371864829330008408128) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722466349) (lf 140754333728856) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6641530511650192507012) (lf 3342691) (lf 8707655927592038826022) (lf 6641530511650192507012)) (node (lf 11437512780695877238806) (lf 7084369463003828371480) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1098999269653250196) (lf 1153059502443986952) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 70926083956785) (lf 9445480638052814864392) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 794649) (lf 954870333587488792) (lf 107758045757508) (lf 794649)) (node (lf 12684992669) (lf 7896071240443822080028) (lf 12684992669) (lf 12684992669)) (node (lf 761933) (lf 1098963531162615828) (lf 761933) (lf 761933)) (node (lf 17249001705) (lf 1044912086343876620) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1543577607) (lf 3244303) (lf 7231862349700968775702) (lf 1543577607)) (node (lf 130304007577771) (lf 918834390481076278) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259986953) (lf 8855446057362144362542) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 1153018272033013808) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171595) (lf 3293509) (lf 792723700276658212) (lf 1171595)) (node (lf 132504104607919) (lf 1080987068958376032) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966907023) (lf 8265096218100487585864) (lf 14966907023) (lf 14966907023)) (node (lf 1080994217999302828) (lf 1130538762238869612) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 100615582834823) (lf 3408241) (lf 1071947978161913894) (lf 100615582834823)) (node (lf 12282405017) (lf 7896107267041817853976) (lf 12282405017) (lf 12282405017)) (node (lf 1108007568553951382) (lf 85221547114508) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153054011731837104) (lf 891787498379329544) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 3557138469) (lf 900809546141335580) (lf 1062958370958999622) (lf 3557138469)) (node (lf 12819292335) (lf 8265096193911231774748) (lf 12819292335) (lf 12819292335)) (node (lf 1040479) (lf 1098963531296833558) (lf 1040479) (lf 1040479)) (node (lf 1711438234393477180) (lf 738668409583337486) (lf 1711438234393477180) (lf 1711438234393477180))))) (node (node (node (node (lf 155659) (lf 8658083937) (lf 1044913185855504398) (lf 155659)) (node (lf 1035927981531652258) (lf 819749701120606252) (lf 1062977062656868440) (lf 1035927981531652258)) (node (lf 1663171) (lf 7379562415175108132908) (lf 1663171) (lf 1663171)) (node (lf 17181712604) (lf 1071946881670430756) (lf 17181712604) (lf 17181712604))) (node (node (lf 1122313) (lf 3326245) (lf 9445480645749396258838) (lf 1122313)) (node (lf 26941189349391) (lf 963875879145463872) (lf 26941189349391) (lf 26941189349391)) (node (lf 1044945627757707400) (lf 7379562420672666271798) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577781927) (lf 108862053744710) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 3391829) (lf 9076689887159191650340) (lf 12013723795)) (node (lf 1482805) (lf 6641602569237720039448) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 698136016694919176) (lf 14430150867) (lf 14430150867)) (node (lf 16175194287) (lf 9445399573259522048008) (lf 16175194287) (lf 16175194287))) (node (node (lf 48929945329673) (lf 3473789) (lf 891809489148756016) (lf 48929945329673)) (node (lf 2056381) (lf 7084324429206577840156) (lf 2056381) (lf 2056381)) (node (lf 761931) (lf 1130512367651176462) (lf 761931) (lf 761931)) (node (lf 16443416757) (lf 6051171644292049518604) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1597579) (lf 17248821441) (lf 738671708655091732) (lf 1597579)) (node (lf 1333122666856742920) (lf 1144008871808360492) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 7822338331541218279556) (lf 8265105209906579554348) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 1062940781927301158) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 3440943) (lf 1044917583902015510) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 1080973874818842696) (lf 97318524477583) (lf 97318524477583)) (node (lf 42336231399437) (lf 8855446061760190873654) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 134150821412944) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190675) (lf 3490139) (lf 9076843009546522525732) (lf 99516071190675)) (node (lf 16443154597) (lf 8264925054926368129048) (lf 16443154597) (lf 16443154597)) (node (lf 102762974726246480931749908) (lf 85221278679048) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 70926084202577) (lf 8707601867903835865096) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 846763051944411276) (lf 810737553325326360) (lf 9003056039848619868208) (lf 846763051944411276)) (node (lf 532541) (lf 7527082315773431414812) (lf 532541) (lf 532541)) (node (lf 1728667) (lf 1130500273425743892) (lf 1728667) (lf 1728667)) (node (lf 17114783927) (lf 7231871351402665394188) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 9076590799171296296980) (lf 10000343173)) (node (lf 26941055082509) (lf 954862087988478004) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430036103) (lf 7822320302841473335342) (lf 14430036103) (lf 14430036103)) (node (lf 7852564549) (lf 96767425839152) (lf 7852564549) (lf 7852564549))) (node (node (lf 11611119757) (lf 3506491) (lf 7231871364596804927524) (lf 11611119757)) (node (lf 62125695688749) (lf 1008922871206674499) (lf 62125695688749) (lf 62125695688749)) (node (lf 121509793800333) (lf 9371900858127027437632) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873101) (lf 1130534363923857512) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7822230220957683957892) (lf 3228009) (lf 7305793449980110340134) (lf 7822230220957683957892)) (node (lf 12282388631) (lf 8264961083723387158552) (lf 12282388631) (lf 12282388631)) (node (lf 65426915254295) (lf 738675560435449868) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107241) (lf 792708307113869320) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6510092317) (lf 1008889885857701912) (lf 1044942872669519940) (lf 6510092317)) (node (lf 4362592303) (lf 7527172387765978988572) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 747682760361295894) (lf 15101305037) (lf 15101305037)) (node (lf 2105589) (lf 9445777877827245113356) (lf 2105589) (lf 2105589)))) (node (node (node (lf 2617368583) (lf 3326229) (lf 8560027923010472411158) (lf 2617368583)) (node (lf 97318390243469) (lf 963877534855512118) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333745221) (lf 7527136372163099492404) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 107762542051396) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745222791) (lf 3227975) (lf 9002803831672416895012) (lf 11745222791)) (node (lf 16174686381) (lf 1144037463741677664) (lf 16174686381) (lf 16174686381)) (node (lf 130855441318030) (lf 8855446071655795523656) (lf 130855441318030) (lf 130855441318030)) (node (lf 69826572574823) (lf 1130537662861443182) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 118209782145159) (lf 3277173) (lf 1062940778773020710) (lf 118209782145159)) (node (lf 1499289) (lf 7822338305145354944536) (lf 1499289) (lf 1499289)) (node (lf 53332287348821) (lf 1062934733606715404) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986896947) (lf 74772696924168) (lf 7986896947) (lf 7986896947))) (node (node (lf 55528894341157) (lf 918841536836894748) (lf 9076843028238220197958) (lf 55528894341157)) (node (lf 1581121) (lf 9371909845535072895004) (lf 1581121) (lf 1581121)) (node (lf 1827031) (lf 1153059503383511062) (lf 1827031) (lf 1827031)) (node (lf 69826975227999) (lf 8781388847497343172622) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8657969249) (lf 9003056021156922195982) (lf 77978150488493595035746308)) (node (lf 3288653861) (lf 918828892922937388) (lf 1071986461069115480) (lf 3288653861)) (node (lf 97926681115943860034904130) (lf 8265006130714777223212) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 876647) (lf 792724804284579878) (lf 876647) (lf 876647))) (node (node (lf 13490004103) (lf 3326247) (lf 8560081966206000955414) (lf 13490004103)) (node (lf 61026184060943) (lf 1008913531800387648) (lf 61026184060943) (lf 61026184060943)) (node (lf 7181279307) (lf 8265006136212335362102) (lf 7181279307) (lf 7181279307)) (node (lf 13282160193960349040712) (lf 1062958374113345606) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 29139004465171) (lf 3408215) (lf 1071946878650286116) (lf 29139004465171)) (node (lf 64324987297813) (lf 7527046284777389129752) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 738675560167014408) (lf 14430134419) (lf 14430134419)) (node (lf 17114718439) (lf 7305586267904576503816) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893333) (lf 3383707) (lf 96762929479728) (lf 10268893333)) (node (lf 2056383) (lf 8264916049926136627228) (lf 2056383) (lf 2056383)) (node (lf 1558297154291384394) (lf 137998239465486) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 69826975260727) (lf 6125057699778824273932) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1089541) (lf 3187075) (lf 9076536755975767752724) (lf 1089541)) (node (lf 3154485291) (lf 954870335063883822) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 8264952088618760306734) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 1098969578946330662) (lf 1925283) (lf 1925283))) (node (node (lf 42334217805837) (lf 3424565) (lf 1062931982679998486) (lf 42334217805837)) (node (lf 131403384971431) (lf 954875276826345539) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162573) (lf 7896107289032050409536) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 127553751547992) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321931657349) (lf 3473761) (lf 9445795905419894161444) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 7084360455804573614104) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206597) (lf 1062934733338279944) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129722695761) (lf 9445471630853560107016) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8117414155484147122316) (lf 864780748853870616) (lf 9076861030542101807152) (lf 8117414155484147122316)) (node (lf 4094009373) (lf 9371756723147742019612) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 85222083919892) (lf 1810525) (lf 1810525)) (node (lf 140204310421687) (lf 7305703363693911605260) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 11074117765) (lf 3260681) (lf 1044916484390387732) (lf 11074117765)) (node (lf 90671650296583557193433100) (lf 1008905279020490804) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933166964805) (lf 7822338317239982850094) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 1062946279485440048) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479093893) (lf 3408193) (lf 8560036937906308562980) (lf 112710479093893)) (node (lf 4362477613) (lf 1144030862041055299) (lf 4362477613) (lf 4362477613)) (node (lf 990904631520952460) (lf 8855446067257749012544) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057823917) (lf 1130538761970434152) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5838675991) (lf 3195245) (lf 9445615762534310641702) (lf 5838675991)) (node (lf 16577454263) (lf 7527136356769936703512) (lf 16577454263) (lf 16577454263)) (node (lf 103367511432038939215151126) (lf 792718755963994124) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074417) (lf 9002803816279254106120) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 319523) (lf 1144003925751349272) (lf 9076843027138708570180) (lf 319523)) (node (lf 516151) (lf 8855337961075482624028) (lf 516151) (lf 516151)) (node (lf 14832738461) (lf 891797948437413910) (lf 14832738461) (lf 14832738461)) (node (lf 2089211) (lf 6051207674188580175886) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4765048839) (lf 3424537) (lf 9076536757075279380502) (lf 4765048839)) (node (lf 130304007577741) (lf 1080963977066709046) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933703852041) (lf 8855301945472603127860) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927751) (lf 1044942876092203076) (lf 7449927751) (lf 7449927751))) (node (node (lf 11879424137) (lf 3539273) (lf 882795692287361060) (lf 11879424137)) (node (lf 3691421747) (lf 6420169582758764707864) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 9371900864724097204300) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438291503) (lf 9445363544462503018504) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7896026202252887867526) (lf 3211639) (lf 9445777892120896274470) (lf 7896026202252887867526)) (node (lf 1581209) (lf 9371864807339775852568) (lf 1581209) (lf 1581209)) (node (lf 53332287348761) (lf 1098963530625744908) (lf 53332287348761) (lf 53332287348761)) (node (lf 16309182643) (lf 1152996279988125704) (lf 16309182643) (lf 16309182643))) (node (node (lf 1026919682631049378) (lf 963877533110681628) (lf 9445804931310846591046) (lf 1026919682631049378)) (node (lf 17248559295) (lf 7084333445201925619756) (lf 17248559295) (lf 17248559295)) (node (lf 6510338137) (lf 1130500274499485732) (lf 6510338137) (lf 6510338137)) (node (lf 14093889002892771967038) (lf 747675608838094862) (lf 14093889002892771967038) (lf 14093889002892771967038))))) (node (node (node (node (lf 1335429) (lf 17249067249) (lf 6493929535256949604372) (lf 1335429)) (node (lf 7046832167) (lf 963864889196724268) (lf 9445795942803289505896) (lf 7046832167)) (node (lf 97926681115943859833552900) (lf 7896107278036934131756) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 891803996086911014) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370117) (lf 3522857) (lf 9076590800270807924758) (lf 110511187370117)) (node (lf 91276186993368266130636814) (lf 1144019866924638272) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15772262603) (lf 8265042165009354391606) (lf 15772262603) (lf 15772262603)) (node (lf 16175145189) (lf 1130538759688732742) (lf 16175145189) (lf 16175145189))) (node (node (lf 46732801155093) (lf 3227993) (lf 1044925280483475492) (lf 46732801155093)) (node (lf 11363716799950764670996) (lf 9371720692151699734552) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 48933972369477) (lf 792718755695558664) (lf 48933972369477) (lf 48933972369477)) (node (lf 9372026984762366017710) (lf 8707538817509052563464) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1286299) (lf 3506559) (lf 1153018270220681264) (lf 1286299)) (node (lf 1400987) (lf 7084333436405832597532) (lf 1400987) (lf 1400987)) (node (lf 2056413) (lf 1130533258372415502) (lf 2056413) (lf 2056413)) (node (lf 13798732086116386390070) (lf 738667310071709708) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 4630585349) (lf 3260675) (lf 747678907372978196) (lf 4630585349)) (node (lf 7181033515) (lf 1080959579020197934) (lf 7181033515) (lf 7181033515)) (node (lf 98531217821732469624815622) (lf 7379562416274619760686) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 1153012774474874918) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121271134789636) (lf 3408183) (lf 8707908120375079010326) (lf 9887797121271134789636)) (node (lf 8781505959783715651750) (lf 1008918479804039244) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344237589254090412032012) (lf 7822338327135587500096) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742797) (lf 130852286480472) (lf 7315742797) (lf 7315742797))) (node (node (lf 117110136316053) (lf 3195235) (lf 7231916401692590342182) (lf 117110136316053)) (node (lf 65424633159703) (lf 7896017195049270280216) (lf 65424633159703) (lf 65424633159703)) (node (lf 990909030104334484) (lf 1130537656016338952) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 62129722499121) (lf 747672310840082440) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 237593) (lf 918817891968114712) (lf 9445840948013237714992) (lf 237593)) (node (lf 12953559213) (lf 8855256896282189807644) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 1044920335634071572) (lf 6510321693) (lf 6510321693)) (node (lf 9372058511608756486326) (lf 8560172032700990390284) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13221798021) (lf 3244301) (lf 9076861015148939018260) (lf 13221798021)) (node (lf 90673421238057828838834188) (lf 1144013272338382900) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874311) (lf 8265096203806836424750) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 1098975076504469552) (lf 16443613413) (lf 16443613413))) (node (node (lf 3154239499) (lf 3178821) (lf 9445480653445977653284) (lf 3154239499)) (node (lf 106114751783085) (lf 1144031966183538774) (lf 106114751783085) (lf 106114751783085)) (node (lf 1062970472097415308) (lf 8265060189303468556360) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1080994218402152620) (lf 1130534364192292972) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5838921751) (lf 3162479) (lf 9445624769733565399078) (lf 5838921751)) (node (lf 100617327796375) (lf 8855301930079440338968) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976533143) (lf 891797947766325260) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419347121) (lf 882780299124572168) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1368227) (lf 810737553593761820) (lf 9445795923012080205892) (lf 1368227)) (node (lf 1040447) (lf 8265060165114212745244) (lf 1040447) (lf 1040447)) (node (lf 8523620447) (lf 1044920335768289302) (lf 8523620447) (lf 8523620447)) (node (lf 7852630077) (lf 6125057700878335901710) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 13355786375) (lf 3408159) (lf 7305658333195195957270) (lf 13355786375)) (node (lf 130304812884109) (lf 900825483422752832) (lf 130304812884109) (lf 130304812884109)) (node (lf 99135754527527676485877768) (lf 8265060178308352278580) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 1071964473856475204) (lf 16040927463) (lf 16040927463))) (node (node (lf 11812323468) (lf 3490125) (lf 8781532974780047196196) (lf 11812323468)) (node (lf 7717969971) (lf 7379400274593406222360) (lf 7717969971) (lf 7717969971)) (node (lf 12396716473473078755400) (lf 8855401042256591503444) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203907735787) (lf 6051198663690790535176) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1677910037) (lf 3342711) (lf 9445831935316424818726) (lf 1677910037)) (node (lf 516147) (lf 9371900836136794882072) (lf 516147) (lf 516147)) (node (lf 48933972287513) (lf 698140415144149006) (lf 48933972287513) (lf 48933972287513)) (node (lf 7852679221) (lf 8707908112678497615880) (lf 7852679221) (lf 7852679221))) (node (node (lf 1368103) (lf 1008913529384468508) (lf 1062977062656868432) (lf 1368103)) (node (lf 17248559281) (lf 8855220876281263800364) (lf 17248559281) (lf 17248559281)) (node (lf 8657838169) (lf 1130512369127571492) (lf 8657838169) (lf 8657838169)) (node (lf 140204310388927) (lf 9445525677347623534606) (lf 140204310388927) (lf 140204310388927)))))) (node (node (node (node (node (lf 286725) (lf 9408965512754617893054) (lf 891790797451083790) (lf 286725)) (node (lf 100617059360903) (lf 783720904101576748) (lf 1099008059235991632) (lf 100617059360903)) (node (lf 680003) (lf 8855247897879028072492) (lf 680003) (lf 680003)) (node (lf 140752589668572) (lf 1130531060825522212) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 13355901063) (lf 3293473) (lf 8781397859094644441110) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 954868685058244672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 127556839325892) (lf 8265105214304626065460) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040911047) (lf 1130538759554515012) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 3293521) (lf 8560181053094384680996) (lf 10134659219)) (node (lf 16308953267) (lf 8855139800492854706200) (lf 16308953267) (lf 16308953267)) (node (lf 12396716473473078755400) (lf 9372026976508780085344) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192058031) (lf 8559955857719852957704) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 48929945346057) (lf 3391869) (lf 8707746005082144538672) (lf 48929945346057)) (node (lf 1548467) (lf 9371954879332323426328) (lf 1548467) (lf 1548467)) (node (lf 12691792317210438467608) (lf 1130500273023090702) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16443662549) (lf 9445795890026731372552) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1597575) (lf 141304358772929) (lf 7231862348601457147924) (lf 1597575)) (node (lf 7046832137) (lf 1080958479508570156) (lf 7046832137) (lf 7046832137)) (node (lf 125908377247941) (lf 8855355984270085161004) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 137999850078246) (lf 1876131) (lf 1876131))) (node (node (lf 9597722763) (lf 3506477) (lf 891795195497594902) (lf 9597722763)) (node (lf 97318524510375) (lf 1008916278633300040) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388921925) (lf 8265105215404137693238) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 129752774836304) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840614172431630340) (lf 3391835) (lf 8707908128071660404772) (lf 83418980840614172431630340)) (node (lf 12685058213) (lf 7527055291976643887128) (lf 12685058213) (lf 12685058213)) (node (lf 102762974726248130400632900) (lf 1130512367248523272) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926084202601) (lf 738665111048454152) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10478164998020038557708) (lf 774708756306296856) (lf 1153018270220746800) (lf 10478164998020038557708)) (node (lf 4362575925) (lf 8855220867485170778140) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 747682760227078164) (lf 1826971) (lf 1826971)) (node (lf 16577880247) (lf 9002749775282748817420) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 792714904183635988) (lf 4630683653)) (node (lf 15772016811) (lf 864790088998453300) (lf 15772016811) (lf 15772016811)) (node (lf 127008023060679) (lf 8855301942174068244526) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852630117) (lf 1130512369932877872) (lf 7852630117) (lf 7852630117))) (node (node (lf 10537246853) (lf 3391803) (lf 9076861016248450646038) (lf 10537246853)) (node (lf 1450033) (lf 963886874261880899) (lf 1450033) (lf 1450033)) (node (lf 130305886871749) (lf 7896161332227578953792) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315693613) (lf 1062977065811017832) (lf 7315693613) (lf 7315693613))) (node (node (lf 7822122132367603810436) (lf 3457381) (lf 9002803832771928522790) (lf 7822122132367603810436)) (node (lf 11437512784544503480342) (lf 7379517368183718068248) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1761367) (lf 1130481581190922252) (lf 1761367) (lf 1761367)) (node (lf 111225898279995991999184944) (lf 7231916385199915925512) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 794689) (lf 963853888912908312) (lf 1044942872669454404) (lf 794689)) (node (lf 864795044384964764) (lf 8265006121918684200988) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6241755165) (lf 1107970730417373204) (lf 6241755165) (lf 6241755165)) (node (lf 2105591) (lf 1062926485121794060) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2617319431) (lf 3178773) (lf 7305649325995941199894) (lf 2617319431)) (node (lf 130303739125925) (lf 954863187500105782) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933703852101) (lf 9371954891426951331886) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369543845) (lf 1153059505128341552) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745222791) (lf 3342661) (lf 8560081973902582349860) (lf 11745222791)) (node (lf 16174686383) (lf 1144037459110920227) (lf 16174686383) (lf 16174686383)) (node (lf 16040648847) (lf 8855392028460266979400) (lf 16040648847) (lf 16040648847)) (node (lf 1957999) (lf 1153051257381847148) (lf 1957999) (lf 1957999))) (node (node (lf 118207768879239) (lf 3457393) (lf 1107976775717748774) (lf 118207768879239)) (node (lf 1499317) (lf 8265042148516679974936) (lf 1499317) (lf 1499317)) (node (lf 1108003719927611542) (lf 137998105247756) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153054011731804336) (lf 891787498916200456) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 6778363941) (lf 900827138327379996) (lf 1044943972181147718) (lf 6778363941)) (node (lf 17114325175) (lf 8855392004271011168284) (lf 17114325175) (lf 17114325175)) (node (lf 15101321431) (lf 1130537656955863062) (lf 15101321431) (lf 15101321431)) (node (lf 1711431637323710524) (lf 738668410120208398) (lf 1711431637323710524) (lf 1711431637323710524))))) (node (node (node (node (lf 548875) (lf 8658083905) (lf 1071934784022380558) (lf 548875)) (node (lf 1035923583015338118) (lf 864785697394393132) (lf 1071984262045827160) (lf 1035923583015338118)) (node (lf 1728707) (lf 7527136367765052981292) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 1107975678689460260) (lf 843877) (lf 843877))) (node (node (lf 4899151881) (lf 3162407) (lf 7305703369191469744150) (lf 4899151881)) (node (lf 61026184060971) (lf 1008911876090232867) (lf 61026184060971) (lf 61026184060971)) (node (lf 127556839325832) (lf 7527136373262611120182) (lf 127556839325832) (lf 127556839325832)) (node (lf 15503777959) (lf 138001997561926) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161207443) (lf 3424597) (lf 90165859713060) (lf 14161207443)) (node (lf 29140480991253) (lf 6715389545532692463640) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309199059) (lf 1130481580922486792) (lf 16309199059) (lf 16309199059)) (node (lf 17114718443) (lf 6051207670890045292552) (lf 17114718443) (lf 17114718443))) (node (node (lf 5972893705) (lf 3506557) (lf 8707755012281399296048) (lf 5972893705)) (node (lf 1564851) (lf 7379472334386467536924) (lf 1564851) (lf 1564851)) (node (lf 778323) (lf 85221681266702) (lf 778323) (lf 778323)) (node (lf 1103514964915290292) (lf 9445372553860781031436) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1335443) (lf 141303419248833) (lf 8560027921910960783380) (lf 1335443)) (node (lf 1333122667527847944) (lf 810743601377476654) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 8412634141899923931268) (lf 8855446056262632734764) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 1130533259983028262) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3457327) (lf 1062931982679932950) (lf 1155085)) (node (lf 131403519221927) (lf 1144024264971190339) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551710733) (lf 9371954895824997842998) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 138005084799056) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108257235091) (lf 3318163) (lf 9445777891021384646692) (lf 117108257235091)) (node (lf 16443154581) (lf 8855220865286147522584) (lf 16443154581) (lf 16443154581)) (node (lf 102762974726248130400518164) (lf 137997836812296) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 70926084202545) (lf 8781388844198808289288) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 990878240020267148) (lf 819744752580083736) (lf 9445777897618454413360) (lf 990878240020267148)) (node (lf 4094074925) (lf 7896017197248293535772) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 882790749048438804) (lf 2056395) (lf 2056395)) (node (lf 16577781975) (lf 747674509326467084) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11074084997) (lf 3178761) (lf 9445525680646158417940) (lf 11074084997)) (node (lf 59926672416805) (lf 963869287243235380) (lf 59926672416805) (lf 59926672416805)) (node (lf 8486466154191170060422) (lf 8265042160611307880494) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 138000521166896) (lf 7852564517) (lf 7852564517))) (node (node (lf 13758603405) (lf 3522875) (lf 7305658340891777351716) (lf 13758603405)) (node (lf 4362477615) (lf 1008922877850550356) (lf 4362477615) (lf 4362477615)) (node (lf 130305886822541) (lf 8265105220901695832128) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 1099005862830047336) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7822230220957885309060) (lf 3260777) (lf 882796791798988838) (lf 7822230220957885309060)) (node (lf 16577388723) (lf 8855256894083166552088) (lf 16577388723) (lf 16577388723)) (node (lf 65426781003799) (lf 1130493675819008012) (lf 65426781003799) (lf 65426781003799)) (node (lf 141303419363565) (lf 8560081958509419560968) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6510092313) (lf 1008913529116033048) (lf 1062957271447437380) (lf 6510092313)) (node (lf 532543) (lf 7822320292945868685340) (lf 532543) (lf 532543)) (node (lf 15101304989) (lf 792718756635082774) (lf 15101304989) (lf 15101304989)) (node (lf 2007273) (lf 9076861010750892507148) (lf 2007273) (lf 2007273)))) (node (node (node (lf 4764852231) (lf 3162391) (lf 8707601875600417259542) (lf 4764852231)) (node (lf 130304007577765) (lf 1008906383028650038) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933166948361) (lf 7822284277342989189172) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 138001863278660) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722761) (lf 3260743) (lf 9076590807967389319204) (lf 9597722761)) (node (lf 16174817457) (lf 1144046257687216240) (lf 16174817457) (lf 16174817457)) (node (lf 130856783528078) (lf 9371954905720602493000) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856897071) (lf 1108016360619688046) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 819738705199775878) (lf 3309941) (lf 1153012772662607910) (lf 819738705199775878)) (node (lf 12953493657) (lf 7896125281440327368728) (lf 12953493657) (lf 12953493657)) (node (lf 48934106603593) (lf 1130533258238197772) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443662547) (lf 1044909887320621064) (lf 16443662547) (lf 16443662547))) (node (node (lf 88255274414894044026257412) (lf 954852741669879836) (lf 9445777909713082318918) (lf 88255274414894044026257412)) (node (lf 8657575985) (lf 8855446047466539712540) (lf 8657575985) (lf 8657575985)) (node (lf 17114587351) (lf 747687708499165220) (lf 17114587351) (lf 17114587351)) (node (lf 69826975227967) (lf 9076536752677232869390) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 1106053) (lf 8657969217) (lf 9076861011850404134926) (lf 1106053)) (node (lf 2617548809) (lf 918841537910636588) (lf 1108015258624950360) (lf 2617548809)) (node (lf 97926090784102505085681668) (lf 8855301941074556616748) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942183) (lf 1130500274633703462) (lf 942183) (lf 942183))) (node (node (lf 110511187370119) (lf 3375401) (lf 8707655918795945803798) (lf 110511187370119)) (node (lf 25841409253391) (lf 1080969474624847936) (lf 25841409253391) (lf 25841409253391)) (node (lf 5167996939) (lf 8855301946572114755638) (lf 5167996939) (lf 5167996939)) (node (lf 16175145191) (lf 1130533262130511942) (lf 16175145191) (lf 16175145191))) (node (node (lf 46732801122323) (lf 3490135) (lf 1098968476817162276) (lf 46732801122323)) (node (lf 11363464594523139899412) (lf 7895981166252251250712) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16309182611) (lf 1130493675550572552) (lf 16309182611) (lf 16309182611)) (node (lf 140203773452463) (lf 675614716265152520) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268893321) (lf 3408255) (lf 1044931877553176624) (lf 10268893321)) (node (lf 1466539) (lf 8855211860285916020764) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 1044920335231418382) (lf 1827037) (lf 1827037)) (node (lf 69826975162423) (lf 6493992581253686394892) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 872488965) (lf 3195139) (lf 9445471637450629873684) (lf 872488965)) (node (lf 3020251147) (lf 1008901984982138926) (lf 3020251147) (lf 3020251147)) (node (lf 12027736550504451858498) (lf 7084369475098456277038) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990851) (lf 1130537658029604902) (lf 1990851) (lf 1990851))) (node (node (lf 9887652997285959254020) (lf 3506485) (lf 1098960780235833366) (lf 9887652997285959254020)) (node (lf 131404458746023) (lf 963882476215304259) (lf 131404458746023) (lf 131404458746023)) (node (lf 59929625468997) (lf 8265042170506912530496) (lf 59929625468997) (lf 59929625468997)) (node (lf 9224444023324234301610) (lf 138004279394392) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339658901) (lf 3490145) (lf 9445804912619148918820) (lf 99516339658901)) (node (lf 1499191) (lf 7379508360984463310872) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 1130533257969762312) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129722695729) (lf 6494001586253917896712) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 188431) (lf 864774695835664408) (lf 9445795912016963928112) (lf 188431)) (node (lf 499757) (lf 7084369465202851627036) (lf 499757) (lf 499757)) (node (lf 6510321749) (lf 137998642053140) (lf 6510321749) (lf 6510321749)) (node (lf 140204310323415) (lf 792710505600253964) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 13221601413) (lf 3326217) (lf 1044916484390453268) (lf 13221601413)) (node (lf 90673421238059478307651620) (lf 1008913530995081268) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259987013) (lf 7896125293534955274286) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 1130533260654116912) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552966797) (lf 3473729) (lf 8707610890496253411364) (lf 112711552966797)) (node (lf 7583703085) (lf 1008923975214694486) (lf 7583703085) (lf 7583703085)) (node (lf 1062962225558880396) (lf 9371954901322555981888) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057627309) (lf 1153049058358591592) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832447000599) (lf 3244397) (lf 891803991053746214) (lf 47832447000599)) (node (lf 12282290327) (lf 7822284261949826400280) (lf 12282290327) (lf 12282290327)) (node (lf 135804116164807) (lf 1130500272888872972) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303419363505) (lf 9076590792574226530312) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 352291) (lf 1143997876692082712) (lf 9445777908613570691140) (lf 352291)) (node (lf 8523341879) (lf 9371846795140289593372) (lf 8523341879) (lf 8523341879)) (node (lf 1008927826794610844) (lf 85222218137622) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 2056435) (lf 6124994650483552600078) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9597689991) (lf 3490077) (lf 9445471638550141501462) (lf 9597689991)) (node (lf 103915460010125) (lf 1144014371850010678) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729796874249) (lf 9371810779537410097204) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798663) (lf 1130531062973005892) (lf 7986798663) (lf 7986798663))) (node (node (lf 96766553849992) (lf 3244363) (lf 882795692824231972) (lf 96766553849992)) (node (lf 3557187603) (lf 6641530511643681980440) (lf 3557187603) (lf 3557187603)) (node (lf 62127843418185) (lf 8855446073854818779212) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503584177088541573222) (lf 6051171642093026263048) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 963870386017198214) (lf 3252619) (lf 9076861025044543668262) (lf 963870386017198214)) (node (lf 105565331554456) (lf 7896161310237346398232) (lf 105565331554456) (lf 105565331554456)) (node (lf 48934106505241) (lf 1130537656284774412) (lf 48934106505241) (lf 48934106505241)) (node (lf 9224480056519836713138) (lf 1044909887320686600) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1026915284114751620) (lf 1008892084880695324) (lf 127550328864848) (lf 1026915284114751620)) (node (lf 141300197744817) (lf 7379481350381815316524) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338129) (lf 882795697320525860) (lf 6510338129) (lf 6510338129)) (node (lf 14093884494345342271550) (lf 8707610878401625505806) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1597573) (lf 17249067233) (lf 675621313334919188) (lf 1597573)) (node (lf 7046750217) (lf 963864884029186092) (lf 9445831971600308535400) (lf 7046750217)) (node (lf 117111747322053) (lf 8265042159511796252716) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 1130512369261789222) (lf 1892581) (lf 1892581))) (node (node (lf 13490135177) (lf 3375405) (lf 9445525681745670045718) (lf 13490135177)) (node (lf 91277957943850287122169894) (lf 918844286085726280) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758980235) (lf 9371846809433940754486) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 1153059506604736582) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 46732801187861) (lf 3277145) (lf 1062939679261392932) (lf 46732801187861)) (node (lf 12148170917) (lf 6641611576436974796824) (lf 12148170917) (lf 12148170917)) (node (lf 64327403610181) (lf 1130500272620437512) (lf 64327403610181) (lf 64327403610181)) (node (lf 1974385) (lf 6125057697579801018376) (lf 1974385) (lf 1974385))) (node (node (lf 1269907) (lf 3539327) (lf 1044931877553242160) (lf 1269907)) (node (lf 2056363) (lf 7379481341585722294300) (lf 2056363) (lf 2056363)) (node (lf 1810587) (lf 1098963530759962638) (lf 1810587) (lf 1810587)) (node (lf 13798700558169410289718) (lf 738667310608580620) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 747678907909849108) (lf 1409392645)) (node (lf 11745468587) (lf 1144009973803499566) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504384708614) (lf 7527136368864564609070) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315726437) (lf 1153059504457252902) (lf 7315726437) (lf 7315726437))) (node (node (lf 10537246859) (lf 3424567) (lf 8781695096670051434518) (lf 10537246859)) (node (lf 8781442908838841073806) (lf 1080976071694614604) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827885064449117683724) (lf 7896125303430559924288) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315742765) (lf 138004682096728) (lf 7315742765) (lf 7315742765))) (node (node (lf 99516339626117) (lf 3228003) (lf 792724799251415078) (lf 99516339626117)) (node (lf 11437260579116744491030) (lf 8264952076524132401176) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1098999269653364884) (lf 1107970729612066824) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70926084153425) (lf 8560036922513145774088) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 532509) (lf 918841536568459288) (lf 891820483728162884) (lf 532509)) (node (lf 12953559197) (lf 7379562406379015110684) (lf 12953559197) (lf 12953559197)) (node (lf 6241820749) (lf 1130531059751780372) (lf 6241820749) (lf 6241820749)) (node (lf 17249001717) (lf 891789697939456012) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 7231862348606289805445) (lf 3326221) (lf 9445795896623801139220) (lf 7231862348606289805445)) (node (lf 90673421238059478307602444) (lf 1144013269854871604) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120453641) (lf 8855392014166615818286) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 1130537658700693552) (lf 15906676933) (lf 15906676933))) (node (node (lf 3154239495) (lf 3195205) (lf 7231916400593078714404) (lf 3154239495)) (node (lf 11879702701) (lf 1080987063388209187) (lf 11879702701) (lf 11879702701)) (node (lf 16040681671) (lf 8855355999663247949896) (lf 16040681671) (lf 16040681671)) (node (lf 8855504637150434525356) (lf 1099008061853302892) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 84023517546404981246148614) (lf 3244399) (lf 91265371340838) (lf 84023517546404981246148614)) (node (lf 105015642742935) (lf 9371810764144247308312) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 1130512367516958732) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303419314353) (lf 882780299661443080) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1400995) (lf 819744752848519196) (lf 9445804930211334963268) (lf 1400995)) (node (lf 12953575607) (lf 8855355975473992138780) (lf 12953575607) (lf 12953575607)) (node (lf 794719) (lf 1062934734277804054) (lf 794719) (lf 794719)) (node (lf 1711438234930479196) (lf 6493992582353198022670) (lf 1711438234930479196) (lf 1711438234930479196)))) (node (node (node (lf 10134610055) (lf 3440927) (lf 747680006884605974) (lf 10134610055)) (node (lf 6936768500368374268044) (lf 900827140743299136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147973) (lf 8855355988668131672116) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 1130534361507938372) (lf 16577798375) (lf 16577798375))) (node (node (lf 11812323464) (lf 3178833) (lf 9002893903664964468772) (lf 11812323464)) (node (lf 12282405043) (lf 7526974227183351070744) (lf 12282405043) (lf 12282405043)) (node (lf 1513262256791060552) (lf 8855446078252865290324) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16175194347) (lf 6124985639985762959368) (lf 16175194347) (lf 16175194347))) (node (node (lf 13745439023113) (lf 3449251) (lf 7305793455477668479024) (lf 13745439023113)) (node (lf 516139) (lf 8265105198911463276568) (lf 516139) (lf 516139)) (node (lf 53332287234073) (lf 738675560569667598) (lf 53332287234073) (lf 53332287234073)) (node (lf 7852564565) (lf 9003056017858387312648) (lf 7852564565) (lf 7852564565))) (node (node (lf 3691372583) (lf 1080953531236483100) (lf 1071984262045827152) (lf 3691372583)) (node (lf 1153027620231151792) (lf 7084360466799689891884) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8657838161) (lf 90170356006948) (lf 8657838161) (lf 8657838161)) (node (lf 9445881521099734106334) (lf 882783597659455502) (lf 9445881521099734106334) (lf 9445881521099734106334)))))))
set_option maxRecDepth 524288 in
private def p40938 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c43d09399925e25ea9cbc1dd0421210e42188e492e726044b9539585ce1a929c9c8df130621440c78090a72300f497e9309a61202429bed37d22254e3e03484030a9610f447488ef13022584427887127154e364759312a7170244002815ea5f7146c97d538985260a4488a84e71fc94e1e1ac8210a70b100401e841aa5530654954537d8fa21f3c9be52fb8a3e148c87a92fb20554e0e07580fea6134c2446f5381807a4bf29bfc683256d4df688d87db222d4dee943902aa6f3100c33b854908794dde15792aea6eb09c413183a2a6e749cc475536f91e24dbc34a4835906a23729b8c6310e394dbe4978950a6db0d6c88c52fd8802193428f841a8ad3102c24092fc8acf159c2d08568a6d714342b240ad8bda01440ee85650b52145428680eb006610b412280c301594da603580eb1fc94d9e290841aa48310249205365830e152c5b253638cee154421e536180f202829afc68b00fa113a9aec97710c94d6e00d801702dd4d6600b8170a6af258443853558f561eb40b953538bda11042b053518b964d3e2f38604a4e30224938534d8272174c29f534b8bd218229a4c61d0f3624f44c18974a68f17c438487fea4fb0fa493e5345875a0edc5ff41778b3a165c1f3880282e705dc0118172a56b1eb495a479d8cda19043b58695129226044b9879ca687076c02a81f2a683126c275533f820e051299ec8290c151b962e586048dc31b9431086e0a677096c99cc98d114b25a44525337835e041c92241fb8cce07ea299c5330b650d56356871c869f0d541a783a2a66b041c0b853338c3e188438e5331905a182a997c5a509d548f691e82a2a4c3197c930532d820e052a995c5ed0b654ca68cc919b0e42465a993c2f525f30e0c97c898484271a3410953258b9a4b7a262c3e109894c862cb9320a64717a430293218b3613a2306c4090b961734219460b8c1a165c305531f933e233e1c188db119d4c761a1931b933222fe4bf88be836706740d953198a1e1dda98bc8eb12d7260c4b5531583be09040194835906a23a421d53138cf610ee201843aa62300dc0208f3085630ac43fd871ca61f100c03a843c92db25844b6530d83ba1a2431d530b8d1201ec107530993062142483c92f120d4c1e97888fea60b23a44c0884ea60711dc22e8d26a603149c97fc98b121f25fc48752fd80a210c23b8c63b0fae1dc42d952fb80b610c297cc9951189222e0e9888b03dd4bde1e683f0a5eb0eb43f052f38b761f7a20cc401083110de2018436a5e3260447452ef8b3e16c426a52ed977e070c57e52eb80ee01f427552e981024b92973c3b30fc14b9604484ea8edf1f5c3b752e38802190c2348418a5c3062c2908b78a5bf17a4302476f8ede16ca96ec107028d4b6e2e8841f09a94b663ea85ef0f76200a96bc3e30faa1e8c4108802a5a70edc36487e48b1b17ac96944c5847e0b7416044bf897e163426252d58b6e15e430052358b8a1b0491a52d38faa209c968c3e310094b3e5c2880b170d4b369668cd710163352966c817101e341a965cb85102e2d6a0a7c4a10fb217c4387880507221ada0a4c1490036053a964c1db009e199419681f89073016c2164837802a20e441b52c78faa1e8c40185a10eed21d64bf8874a58b0fa440352c38cb210aa960c65b0d494afe9498854a57b077410752b783ba4ada95dc2ad25730774347820ea56f0d5c10852b587ce2002959c5310a6a16ca958c68304214abe0ee8683041d4ab618383a2a557174426c491f80b6052a41fc83f123e1612954c10702e9201e3ea8806a54f077410552a58812076c02e8032a54714342d952a18a36161294fc65f099610ca94ec5d10b6521a64c1886892bb26044ae4843908625ba94dc66700ba10ba94cc92f11c94a5e2a38584911b04241d14847908e2232436c84710d94a560d080ac85570aac15383a2a527258448f52918b9a4a3e24d84d4a51b1b9c160528b8d1a0842944c10d02dd4a1e083816ea50b0f140d85283828204cc019413b825e04ec0195281847e0b020d8c5d3036149fe2e8853ca4d70674935527d8faa17c438d8804a4f707743478212a4f30efc1ff527791c249d64bb885ca4d30674934495791c621ae4b0886a917325dc4ab484d909a22e2939c98311bd49c63478210a4df255c4bb88e09227265448948a19312228248bc939122d49b648b8939118549ae2ea9269877e06ca445c8e5125e222a933c3bd24b5499646f8983123521de2ea8876a45b187491688dc90031f54400526391be260c4a552618d5a1b724b1c9630e91264e45a897f1315259e11f82bc92c7264c4ca8962909321244b35251876a494292fd22f130949760ef81e10745496e11f8284a4b349241f848b3931222ca92bc40d081e16ca92ac50b0aa948ce919874aa4a71b0c12d52518b92493e36187e4a49b0bfc925c23f07820e8a924c98711a9491e1e18137245149160d981af0786052a921c5c90fc549063318430911f2604447523f933e0fc446cc84d11b124ee41a893b0c3948f63fa923b933622be4b488ae915326544545239820e00ca91bc50d0a7d48d63a487e5246725944c3c989130d21ee4ca887aa4632674440c939110148be4ca8992a45b260449d4877833a035c1e281b29097212c43b522b8c6618c431085310a32006c21941b1833a04e40d85229833a06c2913c4a109d1) (ReplayFast.packedGroup 6 0xaaa9c4c8e91302213c048454583ba1512486c98912194d9e200864326cd4e1e88c87c3222d23d620188f48a6714dc299537d8a4a106e200841a85531ac415452b1a56e082c34482ad09d9084e04281dd06c2084a889c2af26f94446337843a8ab707742ad4ad78f9a446a4bed3e1109d23d62a5843c80e301c4793487380ce21cc0ee90d0913b07741ac927090e7019c03290d120d2156e1ab92708a8b1a349c3443f8d5a1b6a116c71b258901c61138011a2221514228843f0fa21f3c887911b002241a404380711e4e13c40cb902b0142014487a85410c1617f49704071887e151422891110d021f3c88b822d0fa2446c887846f21ea1964352821b21c61d6c9ee4011a2221f3c88b87c922321dac1168679221e10fc2a2845100e2153419e879f12fa2344439889120560044793807d09e100462ad90e322221f2488c822d067a19e403887cf222e1dac887854d0f3e25f44688873087e1a042a2845108de061c87a815f0cb2004c35287550eb64454889864700212246082818102bd156e116807122221f2488c867903aa0cf43e791170ed6443c2a6879f12f225844488205271210fa278c199279111f62ad939c88f713942d944318816021c2af844e845b444421f8681081610d42a2845121a2077404492b7089e083c10887cf20d217b41ac911708623c9c116889d11b623d423e847b0a3e15942d4850d06da0dac050804d01d640ac277818126ee1c345ab90e305b62dea218d111087e1a0404481dd04220d642a284510816113c2f692b7221e159423785990b52143428990f50cb210c4961863b0d4a015c278493d8ba214fa006c00d01c1004633986a90f3e25d44be898311a224f4439861d0022057a21fd1112206100c56b806125623c9c03c807b20d2434433d87c90f9e443c88c91170a960cf421f53e98eaa1a9221fc76b0f3e10fc4bc52b1a2061514231910e92ab260c4aa4ad7a206151422891110fa21f24887911b2232118c22a85491e4e43d402880a1032e0db483485670c1617f46538ad7067a4ac486853e7893616ca278c6cd09b113b627685a309e14f9632685250f094f8e050801b02e110fe4b088ef087d4f860708861930221824afc97712bd4f7e128864909724e9a9d0c5eb0c114e2e075820e918b265446283828a8b44442a2806127420224043807d21a241a479387c90f9e443c88c9117030e0cf433c854d0ed61e7c4bc897d12c2234442a887327154f763ed9112a7431514030911122064e8403c807b20d2434433d87c90f9e443c88c91170a964de43b5833d27314f6e1f1882507fd4f6608281810a42011c09353a1a222440c79387d10f92443c88d9119271e1524474898112324e829ebc18d0a4616129e9d3b726f54bee97d8090a7a3183c21d52fb90ae23444798439880610e22a2d2fb1e4e44442a2840b0d02120c22785470bda1f443e487cf221e446c88c91170ed64f5c0cb937f01424344028804d27a219e487a902b11ca237c290892f130625ec48d93d30f354f5e88d910f20d215942cc850d0c064f5c0508051009a43d4815852103022d8a9ebc1992056148c2fe8ce4a7ab07749384545a5f63c9c88891030fa21f243e7910f2236446488b86770a921dac2a29069032e4dfc868807526f223ac47888e9130624bc4c088df12f624643cd93d10142121487a851f27a720342c053d1806a014497e90f48a8b19dc201807326c623c4497897b0f3e0cdc19e90d103ba4ac22a0c5410b3215129e7c8430f094f361de827ea7970414290815f0b0a21cc4688922a793013405053c7a0d24f160db8fe4a7871ecc2b353c1831640aa9dfc18b221d4ef60c2910ea6db151c2a4936d02e94eee2048430a77310ec9dbc0e126ba23b29dac5d3035d4ece2d485a30ac14e3646f898300ea4e329d8c0470a42041420d815f11ba21be4c0886ea75f16a42b044cd8812015c266539991e24e643cf53ad86520c841d153ab893613ba9d4c8df0a42260c48d8588a74f1aa4365522d8d5248b237bc7eb0ded4e9615692aea74718b43178032899b133c21744c9899a13242d9539d8aae16ca9bed11526f719d421d52fba2224df430786130c7a1f2488c93a322261f443e792fb221e446c88b90d10c9a019c87a937b0d0219f4881911526f215243f5939ca6f7086c871875b00ce1a9423f910326f2152447888e911da24bc4c0897712f6213c432879f0f360cdc0ff833d0fd21fac83491150d5a4dea9d1c6470f9e445a9d0c18f273f17f42c342a9855209940558248a73b23c49cc879aa7231e8c31d538f80d24de29bed11126fa19543e487cf221e445c97d90d100ce086c871875b272243d49c791030d024e4e23f86a4a71f4df43e491190caa4bec868867900ce1f3c88b876b0fa2446c88793790a924e3c478867d125e44544bd87eb0f354e4601e939325f94e3e9be86550f924bec868821b21c61d6c88c867900ce07543e791170ed61f4488d910f08064de42a488eb11e223a44768983125e26044bb893d12f6213c432861d0f361e7c35387e90fd60cdc0ff833d222a41a49bdc71d05663f940708003012205ec0c6937aa5f71f3c88b910f223207743418211256e0cdc1b69069030e4e3c881840b272243d423f844f25f617b49b58b62a723061c0329390a71f061c33b938ea737260c49e861c8f4319dc20193630aa2)) (q (ReplayFast.packedGroup 6 0x24fc30e459592521652492c92b0b2923de4928594919b24b42ca48cb924e165224cc8f709310e0e4668382919323241c148c791960e0a41ec8c70705005641e8014907720ec00a483390660052420c841002921164228014a4f718c436e5271833a4ed2926c06f26f5490e205935ea237118c9c741fb83b607ea88cc1dd261544563eb9318a21f1f549a3510380ea4c4a41cc409107143d63ea92d0a1c7102494f50d188124b0a815c085256d3f9634192c08223067c08847778fae1dda124c1df04911ffe3ea87fe90071f5440148058faa2012106c1dd041906b60ce81ac835f06740d741b5833a06d20fcc1db03f107d60ed81f483ef076c0fb442d881210b2219c40908651ade3ec86b6889f102c227430b83c20c2a28cc40f0a3107ce0ed81f29f3b0ee4921442f881210ba215c40908550d860428360845b17c411644318d1610c26ffc08526fd0aa60ef82a890bb02049d242b787ce4b62108c08924f502b6204929a80e301bc03a8fdc802301c4056807910ba440c15b807521a244641ab92872056443c0c5885d22060adc0378fe500e203bc7ce9119015a01d4868801101e6438c1ab807903ba4a1c81581a502de043c1088689222a1cac87a83610d2237fc2b085970bce06bc5828b07038e1d9c4158afaa1eb446442e9103056e01d486893e10159083e019862d041d2396286856091bf218446e485d91be443c42e817b08824f0403880ad00f24cd246fc85d00e202b403c84f1277e40aa42ec85d221e01c4056819700f237fc00880a109e20144025902b21ea3e74290846d034a2d8c9da8afc912701e40cb80a090cb01e40cb93e290bb2174868855b015921760389119015a01e4220933508a201c4887848121ea004433881d5249a40ac47488e5043a24bc871889310ba081403692b090bb11440088071090243d43218671221e40ac47488e5125e254434a871f0a42237c4c1891b0b1223844bb885d043a438c023828b10ca3f9403880f51f3a17f405281a5223602dc1fe824b05e149362208337015a05cc88cc0ad032e01c2144c07b03ba0ab4107428385060e2414450698b3613ba298c0510816198c2b4842f0a6a14c49f34ad783ba4e2a105c70d0ec502b68878ad700e2077483480ad00e6440c03d868f26d2083a056d069030a41a40388ad7112a44642a681dd056e49c419b807b0d1e083c056801126ce114424090f5279640ac026866d0c864f1415b840b00e22b5c03d81dd20d2004415682b901c6438c88a80330e56040c34a820b02bd02b656b807103ba0adc938833700f61a3c107840b112a4464834854d1bfe00440cc902b26da43d424080ad089d2b5e8348ad721a12196008886524994e1e390869492f716541c1897b12594d9e15b936700e201f400884f1014240ac02890f526db1004321846d27614d9e20580710a8e15349af9118a66f1c343b348e9808e4d9a309c0eb01f90ade309910f27824e1c834810700e2013403c82b70022440c88784610c2605ec33784031bfe03d4079936d087a23a44c08919266e146c0e28580a66f041c0a39337277b165c9cfc59b09d54e1e88781850c250ade15b8011249b087487144cd8cbe133288bc3e5249925ee49c88cc856f4344309897b205601c403d817b277a4e7c83442b580f607749858689056a0adc9c3497ba77e184a44ac07b0a8921c646888948c2721c403881990c2625ec8348ad7a7da438c56b807092f70044881910f08c201c4438804d0cde100c03c810726da10f447489811232161428d814b06ce4a1a309c07121a201ec0089103221e1184438866f0a8a44642a4937911e224bc4a8897b273e41a42b386130d2a4fbc8718ad781e64f12309c07100f6151488c80110c2619043cf9117066e2b5a9f7c07100f6077400882db0e562d6488a836b0d1208429cfc357250d4e1e108928b86960e8a438d10f25164344815910300e221c48348197273d21c600884610cde100c2a5843d11d223bc4c08961123221c42c288910a460cf49c3539fa206443c94590d1205601c46ff939f22321f1c3e1911b222e148c9f690e301ea182c7ce85fd034a2de49da8b04a7db0874008539f802211842a4937911d2260448c85850a46445c3e6939f22354fae24d84d8a56303cc7f2528ba0560044881866f00e201ec2a29119221e11842a4937911e223a4477892f130225844a8897b123221c42c28523222e2b5c19b8357112241a256bc07100f6151488c81dd00220844344911515ae1c9c3f586950c261e6a793c5ef258921ce03d80a090cb03cc038436183ba0d84945420b90de2522038cf2700e201a4439910280e33c9c008821f21a2082c2ad906900e2438c0ee80890d1e083c15693c484173c9c887818f0022440c33784031e4e11941058547087a23b44bb886511d22604427821f21a24ac404280810ace3f9404893c700064d9614580e0a5630044793821f21a2077403890e30a8a159c1ab92b0a2270d5c042928684170044793910308ca087c86881dd00e2438c9b28357010a4aa4105902b222600e44748981109e4fac0bd8090a7d70044793821f21a24f861ab8172a6cb0044793821f21a241a49b2808127894f1e0ee83590d1a08329b2d06900223c9c8818465043e43440ee807121c61a44887848f26ca0db410582ad278d4f7624d84e8a73b0774108820f0696) (q (ReplayFast.packedGroup 6 0x10c985483590ca41c441a93b1120a1acc7ea94211fc62d942a887c91fdd41c69b4801110ca241441a907128354e2e326841aa6d320d49d8886527e541c6432938f10ca241441a93b127e601bc00880f5220623ac476927326ba06dc8384c9b82aa054c64d50719f260294070829b20e224dc31e865920ca010c9c54835906a3f747f49369043a3f7a9b4c83510ca3f5448286b300224da47f19411284306147f3541196ca152c7f3536980fa03d427880a11f1a3f4c0288fe102fa06942598afd27f62d8241ac865282206dc35980f526d22414432801120ce41b483088351f2601bc8818051014a23b49ae890301c20a6c8389421038a141427f8735094a4b44837542196ca50842808b69096a1d4483754218e7e41dc9fcc7c728314da63598865002201f4050803500a2012c0269368a7d343942a690eea6d306dc83690651f264fa405284b326d14fc61c28362a037406c07053bf80a2196421753138ce219ec883490580224c4c359801110ca24140db93be920b2414028807d01414f1638692bc928f0efc91446b3a7e21acc7f188651faa3f9c2a5894727f11ace9e280930d66507e341941d86da4e5a359c6b310ca251c9f880f5278a00449f9941b836e41ac83090630bf6440c47689030a0a1d149fac7d120ed4f169f8894702f6219400893c51faa3fa49fa8fe6a24715448915419a0d6152483a53f3836e419a9e2d3c510ca251c9f886b301ea0044276894122321c340db906b20da418c2fd874319d94f169f8894702f6219400893c51faa3fa47ee8fe71fc619c403a854b27e5505e21e941591de504e9498586a78b4fc44a386b310ca03d40088941278a502e0db940aa81f503c88e540ba81641b29f8c865128e4fc403e894512861acc07a9411836e5032a07c21d21c9503683690612817087483153f1a7e23f9a4a3c011120a00444a39313a6263f8c22d8fe6a62701f44a19312928f06644a3539f83ba1a249cb8033060a04424a3d39f0d66012c00889470cb24eec21785d1258650263e7853ea73f2194008807d12864e7a9fdc5d5035d4da69b4930aa0374d7441d46b38d662194008890520363e347f08fd51fce4fc47f180730a9650247f48011120a4feaa04c0430cde4c2c9b9843ca80f174429e85a909a94fbe2d18604a037004480d93b10d66241443293bd258625049f786570a764f8c0db906520e617ec28f8ce4906b3e4c836906720ca19bc0378043106a4c2aa02c54b0a9a4432a01c2af223150062fd93ff89664ff6021930b09fe4fde48188e0a0371acc4328011033206dc7c9906b20da406c9f49065014a236c01f84b326d349dc05c490592fe01f44a1936921ee11a488e46b390ca241435980111fce4fdc7f493fb9fce21947ea93b11fc6152c9fcc0110bf6250467553f79faa05ec9f893f59fc601cc2a5866f27e710f447792930bf6161a9f8cfd500fa490c4a28fef1fba0cf42a6836d19354fbe9d884ed126e03f29f0c42f085a198c29f4905920a06644a093e0a7db3e6c0d29028a7c31acc4328011277a06bc9f093e30bf633ac5e9854b27d33e4c0d2901aa7c706dc83553e19f36490481481a517a54f7e4c480fca797252434a53c5a0c2433c86985fb0a9633aa9e0c65f27d549062fd910492ef14e4920490580222194359807d26c6113c30f8051085e126c27785a10be217a402893bb085e174425284f10a7e146c0bd83750f9a25dc38f8501120a4a4c0db906b20ee17e42c44977836e25dc83b53b180fa250a359d3c100fa009402893b10cb24eec21785d1081213b433e86a50e9a13642d486b30c761e1c0cc853ea78303f49d889430cb224dc27653bfa0d6116c83353b180224ec498953b5893e4a526fecdfb1bfa16ca9d8c86500224e7e0db939ea74b06dc836539fa0d611cc836538f836e41829c5c4b308314dfe9e88418a6f7441c867821d21c14db67ca84b321994b6696c910708d243ca9b4c47308ce43e29b3c38924514c6698c9102920f241c4a853638d0e113a9afc06f0bf64d1e337874308764c669838504a6273f9c2398fe8a2531d0c3989128a61712cc97152d988ba114c87c496b92d61e12968c65f085d4b0e2d085a909d54b062518032a48b491487252b1817e00ca94fc5cf078606ca94dc81f0c15494e2e781ae928f251c882845d223949162a490ee932b4b7c2f49068931313b44c1c2af13031a2495e497f92fe441422990f692ff119c22d90f292f3408c0d28f9492ef17fc9664969866e05ca4b0c86b0029254e5ad81bf1609251e239845b220d2516347844e92871a042274941a5be17a49cf4531890214c249fc19d24891e8603987a092730edc92949378cfa4fa2497c72527bd23a6201936285631d5c15841ef83a607ba20ac4010829105e2008416883b100420e420583aa081221ec4030879236e23688e890f3236c43c48cd9272233247ec939126d234649c88fc908b2344422488991a2222242fc8d110bd215e4688856908324bc4204921925e2482478c92f11e1221e49788868ca725a432948fb92d223ea44dc969113522d64bf88b491972624465483d931220f2355c9950d5523de4ca88f69177265445d492d92c225e224cc9770931240e4bb8902910b25dc442485b9306216a419c98110651aae4a986aa8ca7251c329461d928a1872495c9430c3924a64a0861c924f) (ReplayFast.packedGroup 6 0x246c2fd931892371d0c3a28fe90fa23fc2438cfdf090608747f4460f929a240c86644399f2616042529410840b183c0378011120a01c43598451040a432c43890d521a617ec48d850511fe4bc421c937921b6152c830835b02e5246e00887450fa24372438c06f08a219bc3a1843b11da240c28285fb21a5081600880710c1e01bc48286b308a219ec88188f310e2246c2428b65052208149f1806f0cf6440c47688f310e20a441028903205243362fd8504a0531d140db93f496cb439486f85fb12d201bc03c9335204a062c5b2491b8d661144307910311e621c433d806f120a40a41488205123540a603890e500e2439c35984510c1e004488188ef252623b448184350bf6121c7c9850500a2129439a873f21d243c432f84330a3616043e392449fc31924052804304a202ec93b84188c1f241403886b308a2004430790cb219e434c2fd848300fa120486a90cd0e861414480927311b6408c99a938e911f4cd487991050022490481489411fc24b82307c6b3111e120c30793f2a2031f44305460f8d6601c4482888f090643841488011248201e4241848521e64414228860f03164402307c60f22034cd4814460f80da183a447c071281e01c49bd888f281525a60db9062923708749d2488f802201c43598451120a01e424093350bf601b481a8291043a43e4817818b0c1f1484023858912362464939888f0836183c102c969040940d681a90dea1ff172c96f5035a1ce4c2c8125027843a44727f0d3bd258614f27cac4b125c525e62ff850490b34fdc28047c1a20a120487b40718d66216424187c11fba3f8c038867b12f13e3629081810b0925e635984831fc63f9c228801112f23f542a58f9927fa10f24bcc0110d663f9c2fd84851fc2120c7f1845100f225e407a8f8d008612cc7ca818b204d3e5603c8f950a42409e99a8fd29f2b162493284169f27440c98384fe92f305ec0c98b651fa51f06359885909061f04867806f0022434c228897920c2152c21c93fd1f3125e635987c110b2434c24290cd002217ec04f845100f203d47ca936d014a010c99a897910bd2d9602385210b12246c48c927325e24f4420d47c190b21f045b24f918a42105a3e0c6b308a2004488188ef252623b448188eb10b623cc03681d50f823e4407a8f9f014a010c25980b9038213fa7c8c0110d6607540368451220623cc476890311de4a4c3e0809f012a03d47c88f930a963e662fd81850b0d3e4688188ef252623b448185fb09fe12cc7cc818b266a3e427ccd3351f313e4e7c985fb096613fa7ccc5fb09fe162425985211f211f06201848508a243dc2fd87c1012a03d47cc80a5036e419499a8171204e040c81a47c182f616242c3854b0a9241948808193204e148c3e090fe96cb1acc42c848509061144008910521e6027c04a80f51f3602942598b65266a4fca898c5cd0c052d967cd804320524fb429080b924ee105a42ccb651fce2d9442c86b308a2434c88281d500da100c88188f327c601e40cb80f51f3e02940b89335020640d48164b6590b21acc2438b651fba3fa47f1931300e21acc22880110bf644c47ea81850a96505a9fed29311dd44c603c801100a21acc2289130a7f34de42a49414a26317ec21d88ed11de4bc44819293129213fc9b484a51fd6197c219851b0b1216040c585491fa644c47f74b658d662164243845100222d9486a90cf00de19bc21d88ed11de4bc4481929312924da486b865f00a217ec27f84a50866146c2c48581030a062c2a490612046436c03c913186b64aa25b2c6b310b2121c228801103aa01b45b29107220623b447788f312064a4c20185fb27fa44c49fc906ca26301e407a8fa1014a05c499a8103205e40d601f884496cb00443598451120a2d94028903527e6440c47688ef12064a4c28284ff0e7e1cd4252913127f306142a58586a26341dc837865f0866146c9fc8580a06b17ec0084b6580a201e407a8b65220623b44778903252617ec28284ff0e7e1cd42529335226216242c0818b0a9240dc3e39034a263146c219865f0cc640c4291913096cb4cd45b252dd871206ca5b2cf9b014a490403681d527da40a40c5803f25ba217c5b284a5096a246488485890cbe504628d8432a803190434a53fd82f601442fd84ff0b0e1624252854b0a3641b421981930cc640bc291912aa6d318fc39a8694a0e3197c21948598d661144008848110b2435486980f50bf643347ca936d27f92166359848108a2004442c8fe91fce3f8407a94011f1921660ea86b3090201f4008806d10b2447487b809f01ea3e7c9b493e290b31acc228801110b2241407a9071274a50040db8f92a7bf238448185fb09fd41c603e933520e14ea6197853aa0e301f407a806d03aa41c407a93a8a0e341c47d053a9a6d23e44985c5fb03164c2a9b4c401014a21940218b6511b92166359848108a20044482885921f706dc832485980fa4cd403e80f51f32409c01f80a500da07542fd818b034a217c25284b521f64b745b2885911fe02dc282824b0e3e1b8296ec9a324a6273242fc4ff0172217c48450718966010c052840120e22d9428d852110b240bc05c804d03464b72838c401014a12cc5b29070a6174ea446d507191ba105a5b2c833020605c2482c09f0d65237e2918588906b038446f84168d6720d403d86b30142012c4a293de90cb)))) (q (q (ReplayFast.packedGroup 6 0xfe90b9209007e405c03785fb225900fe242921b0cde10e48da92090e863074899804f0cce07dc0fc83c108120254228921701de3f3c1429315219a040c2fd894b1292253443492f112060ad428390c7094a041c219905d0a36062c0d2803f0249307621c91b52242307424282232435307690b924524124484077843903c60a0c8da8fcf049a308460e910a9843014421c848109ce308432c93bf22464eea610d1b524124884398921b0ec611cc6105245887246d47ea910ba216431a920c50d265544b621c91b508a2120424291f1268e486a60ec151242e47c42b3854b08b63072891c5d127d5448689090c7242e476c0c28439236a078c9048467036e405c0778fcf0506135c891824d0966027c60d5123a3b6078c8da8fcf0506135c12684b31629448621c910b23694436290841aa217088c10a921b1bfe45da883c743241143f613b81f2a1f7152c22d843ca1e7013c14150cd80ee10e48da821d044645dc89982b925924884911872b28013f8e341865b272e4af40fc911703ed260633381f8910b0e441424439a412485c21c8451110a45dc03d847308ce486c8ed92af0d0619649ca4439910a45dca01922100f603cc80b843923e201bc92688ed26ba240c07a8fcf014a4824070828b255e486c39490cd242d21c633381f6887310e44c0485f8c8621c221cd209087217ec90b4439887241740d280f3202e48244429177007e0294057807b10be129425991db00a21204216894524e24d445e9488581e6405c4428fdf836e431a442c0f3202e3f7c90480f51f9e485c21c905d031606942fd803f110a47c47f1819715fa494c5b34885814a01b488188eb11da4c6442d935d110a1c7c05b80e103a2092c14583ed05e1418613681f69fdf20fc4774fe9809e07ca7efcfdf241125860238401020a25849ec4fdf88a203cc90b847308b6119c90d91f123b601f44a18659277e24dc7c9c5ed275510e690b80f3202e01347ef90c703263fa48f8806f00f203d49048fcf0bf6116c0529361087245dca019221249a23b49ae890301c214141458729255e486a21cc45b032601e402691031f2623bc259929323b6121490d93350a8e0864899866708713fa603c80f524123f3c2fd80a11fc7482422884810906476c9ff921a9fbf03cc7eac1b7202d3f4e290938d083504a6471886b034a04a27c8c1371b030f0c56bc5d52451241690491db120a485a4c0c0f51f9d241610e8219236a44cc027930b20ba0cac07a80f303e63f3c80b824b00860294259886524ee02ea26ec8bd0685135e26b859b09b923d60238f908d671a3c56b46118dae1d8a15cc2b913010ca6a0c854b22450ad603988f480e3184403886b308a23f7c7f189051fd23f540398fe70a9622547f788e911de4d5c2768d811afe01ec3449403056a4e5c19b88911fa6013419480fd030a06a40af810302893fb63b592fd0f3e24b44714fe980e201ec7f48fdf09d93fa634492b69fbf2414038807b0d1e184435984831fd23f9c22880110ab63f540c292bd05163fb4a01870d1fbe1d0c5c0854d0a8a3fba7f6c0111fce17ec8308fec906b02940218834a1b7029441ac4b31069433e02184b320eb140448088ff24e64bc49bf506d80de493414a93b6a0cf1d0c39490eaa0cb1a3495e50358d2a1e7c496894ea053091c31d4f9985820e5c1228033022226262d085a909dd1f064a586948c2301c47cc86111bfe4f8a308c0711f321f0403d86110d6525e62d385b109d518460378011086a1144243911d0cde10ec47692f1120625249b4911f0cbe1844892873f12f11846008866f00de10ec978894926d2447c476895f120610d44c490e50e861a542808611094a40a489086ad0e9e1b6a814c2950df13f7632a843e8a7314e42194f9980e21f0421a86b31f3210442438dff112a004403784510bf606dc83a941926f223bc94985810a3e1f3c8394f9980221acc7cc85fb00e21f04037807b08a222547ee84851bfe43ea7eed12d27f206140c5906d205e0d5c9544f998f8201bc35984510cde10ec47688ef12064a4c00886b308a2433403888950d6601ec22880110e863f743448983272e49141ab8f9920c53f7621a84ec9f4b18a436d488f8cd640a23e0c7c1111e01c403d84ed0d124e5c1ab93f29f431ad40548248911f01c42ad93e28f8301c43e0888f220e37fc9f9488f80e21acc241855b27491f06359807100221f043a1888f00f6114444a910d0cda0044920850527e623fc481835712ba25349cb92a70d2a1a2414586110df2442a4b4d40520cd223e00887c10e8601c43598451090217ec2828903129a223c32186950cda156c44a81b720e9223e0db855b20c91f06359888f0f824414241911c8f831acc44787c100e2004403d845121ca260c07a91211fba3e7a447c0110d6601c403d8451111e43842418481206a3e8499a89689f4340d40c98968911f0044359807100f6241407a8fa50bf63e848838485111e4fca7d0c07b08a2120c2408fa121f2029402184b310be0694817933527493e96038807b01ea260c27680110d6601c403d89830bf61144240868f257a0a2c7d290618cd61ca4282902991fe240c4ae894d0df2184434a4fa5a1fa4ffc7d24fdd8e522d9643284b310b1246e25388f690e3236c102d2630d2901c61028fe700221acc22882051fba01c47ef88711fc6) (q (ReplayFast.packedGroup 6 0x47c27efc03f1f0a0aac11391b49fab4af488b939686670164332833303f1339e02b842c8d6b199c02e84328c431c7c01f8f85202e0aac8da86212436482435a8ce71dcb08848994ce79dca3b8c01f82ab1fc6015407d46b59bfe431c866803f1f0a018c00b808923e2117c11091331fbe196c7e781f901224174186832d10a2214c082922310d2240c09385010a361494252843323b5188601f82271f090aae0308689202e00fc7c28ee51dc60abc95e820d0042005c1558755243608948998351069643f41d182610d6a0922155c061055e1a2495e808923e20214106803f1f0a018c7ea86210e3a17c41f3880319ce0aac90d4ce780c20abc34492bd002e083401f8f851dca3b8c112913306960ff487e8ce705e13f5603082af0d124af40428089002e083401f8f851dca3b8c922921b044a44cc1a8834b1fa949168f8803f1f0a018c155c2ab218e47c401f8f85219a1f441b6836b242e159c912854b030e2e045ac80911036504c42a42ab807e3e14228845905561a92910c32d03f144b602e93baa20f23ec492447b89c211ea866c03f1f0a00d401d8039226641747e7c65b183b0cac0fc497d8ca21062482c49d0d6d23d634086a4855719648ed4061a44200fc7c28061006a0aac90d88df11ea3f3c02b805500a6476c899905d042e08843289177236a21746ff9017218e018c482809110a249cc886921691eb0aac90d8035007e3e1447a91b5043608848bb91331bfe017402c90c723b64174032817f0122214c48192090e6212cc28048f58556486c01a8017007e3e144be9177042e44cc02e805923b641744be9177183a00fc7c2806711ea024260ec03f183a3e1247ac85124e6482425988f5242d25f601f8f8510ba4abc80b828b00c60294866897d0121433601f91071f090aae01a8017007e3e1410f8227044a45dc8da913300ba016402a91db20ba3f3c23882ab23e201a486690c706ae4a9c14582ad202e02949e950cd807e3e140bf8bd08557190c01f8f8508e208948998227236a087c8bb8ee51dc643342ad868f202e431c9ce806302fe09ac193809103ea2144332927326fa488a030d22100c23f3c46f82aaa2431a0c1b3820c91bf485c01f8f8508ea4822155c03f1f0a237c155921b1fbe44cc10b9177220f37fc0c190c69fbf196c0fc803f1f0a0cac82e8c1d831a485a155c03f1f0a237c0bd80371dca3b8c10f8227044a45dc8da91330556008c0448085010247c4863901702fe0294926905d11d60cac42d81f3028a092c0d180b6855743f49ce861f03f207dc18f826105560e8c1a892a691bf00fc7c280371dca3b8c7ef91f111be405c031809110a2213c42d8861183a486c10f8227044a45dc8da913301121a3c9ce90fd84d60c9c0f94c1d807e3e140528063183a44cc10b917701124d949574c1d807e3e1401b865b03ee092c05d84a5183a476c2599208983b11fc21748df807e3e1401b90cd243630748da920910ba45dc10b80672266024432d885503f24a4c195832d20ba488c3e89217244a17e446f50cd810600fc7c2821f044e45dc95d91b49fbf00fc5e88f849fab07e40fb832719cf09841d14c1d807e3e147728ee3043608848bb913301023f8a5e8c67500d200dc9c4843a80c300fc7c280612266085c8bb8221236a089490d885d202e37fc7ef4905807e060c7c24061807e3e140309177043e086c8da921b04da3082030d2211dca3b8c48291b500c24822482c90504da07dc9a1861f0c420c7c9ce82ab0042083412483510745018601f8f851dca3b8c113921b0cb63f8c6ff81f900c2022404090c7065647c480b905d08be00e40bf93892499241619390fc906b240c2804277921e1652092c66503f100fe01f8277024a45dc1b393d4824b00fc6738481024a486c5e889048873165c2b24277807e339c24091db242e3074899804f03f21994911851f024a486c30f81f3087246d49048bd100fa3b94771821d22ee156c9ea92bd0d66431c1a58351051608fc80b806b074609dc41a8fce99cf049490d8bd1007e01f460e9133009e485c21c91b5220e43340fc86670cca476c9118fd50a3e13c42a08ce6a19b10e48da803f00fa049490d8c1d2266013c86680a0a2170f0492d4fd58ec61a1c7ea50cd843a45dc1b293d49fab486c8da820b257a4332092c03f00fa3074899804f0cb6120c09281f89fa7034426b4bd1807e01f460e9133009e485c7728ee308a202845e8921b0cb64ec40fc85ed2412119c8ed80ad277614c42e8813d246d2f4690b84732411040e0b18110807f00fc90b91f117a2486c2308439236a03bc80b935f241100fe0818c1d2266013c7e7803f03f20f047ea403fa42e47c45e8921b08c219bc01f8c1d2266013c333866523b6488c02192fd11ba4bc415a8fd29fab040c21c925b17a2486c01f8c1d2266013c8da8fd5219b08748bb4fd580f64a9c1b280a097a347c490b8bd108b648225e8cc1d2266013c32d81f9007e3f5480b807701de02847e78103078200fc8f88c1d2266485c195819720ba06b48638567034a152c5e84fd5983a44cc027803f036e3f4e44990c69843196c0fb4103807e3074899804f03e6040c092c3730141040e03c80771faa431a01fd1f1007e025460e9133009e3b9477184871fc6196c8bb81f9007e476c2288c1d2266485c964832b2446417432680471fa5) (ReplayFast.packedGroup 6 0xb941ff547d846a0b3412d547b8d9217143f354798b8a4b4aa3bc49b09a551d645a88a2a8e70ea40f2878307e20df418c547185ea51be3c1935ea8c70ea4a31546d903a1c2c95a546b87520b2c97b54698e1a519e07584eea8cb1b9ca235463a4b24b4aa30c81f2741517e487852aa86b128ca1a545d8daa1b3c31d545b813204029c9c3e3077a0ba49c9545980ee0282a2bc3b30f061f8aa2ac9170aa9514e17593daa8a30f1406681ad025604d48ed859b012600cc98a941301e64a52a27c709100951362e68604a8730324a1c544b847e0b7c075871b07d20b02a24c2db07e1511e0758994a8771bc43fa5439818200caa1ac0e525294fce2d184d8a6ff197c9dd50cd919a263a64dd0cd19364dfc1ea9435037e071ca1d937d27e62d9c1e29285036606b467285b5022604dc1d68c7905ea1e0c9af831b102e22c4a1c8ceca8774334a1d942325d950eea1a81bf26fe50ec17a942306e62eaaa1dc37328755116360943f87e249243f2543ba86a06fc9bf83d5287650fc3e6860aa87f0eb4a11933d17562f5416d881707e22354459898706361f843f181130d721b042da85c1179a2f3c068853f0b521362a1dd42317561e0c87f8bcea86b4dfc1ea90cd19362d4c1b98c6b05ea50eca1a8783287d510e90484baa8834c6c3f9543587aa0dcc63582f5287650d4a1fd0ff196550d617a94350b824d7ca1ec8090c1550ee635937d196e0f149428cb30b820ecca1a878326be0c6c40a88b1197250e646282ed0466504aa1bc13d0a7d208e411860aa86b044c08f8bbf28670f149fa535f87664d7c3f15431917e21faa17c663085d50b610682110e2a13b2a15c6890419509e38583e9057a509604082c0a8470f14a115421a45e1fd29bfd0cd28424dfca0d83c5284950868668c9b2842508c9769427283550a628881109223085c8a1484d9222213418e5427a84650960df836d1771508e2e791daa84350845a981c716cd4df69be8bbf038e2f4aa10d42106da3272a10c1c728370db4646541994fe071c5555413819a504aa0bc33f036e0a72a09c1ad28260a12a0ad41104fd1f7e91987dea82709fc09a94118cc207e2a07c6b90fc94aee1de82dd2575502e2868562a80b112c31d53ff83fe0d029fac0cd03594fce0668bd2a19b0dd486653ed8b324b7a9e9c33f036e0a929cec08100654bce3788962a19b0ba464d939d16d20ef48668b6703822bf48ed88770ba62d845b186c125e64e545b552f3902a177c1ee93d30fea265c4c392f30f064d961b88b36a19b326c8668afd105a0ef41ff83df168e0e442f486090b6a172c9b28b62a7a71b9c37893b116494e9645788c0a73b326c9d2939ca6cb0ef41b89365166d4e761de82eb16ce070457e80cd035a4e7441583fea7a3263c9dbc8fd0c014e761de82eb07220a1413f86d52717016460e4c9b82f6070c0de81c526fe4e2c64d93a517a60334174817b10560ffc1c882e927394e96417860aa73b03f4080827f00ee485a995c6d701a20a1264dc2e9273a21dc5ea8bd32656173464d539da73a2f348668cdca73b4e749d293b7219a2f529dbc5e507ba0ba49db91db1937202c0bd882d24ee4c141b5817319362e7c168909ea76f16d42e7880b0d824edc3fa8997130e1f941d9837117554ede37386f1173e4ec607584c4a74b2f4c67691db019a16d42e981ad19ca044c40586c106d60dc464e8c7905ea0ecc3c1935f0fc94e2e976938b0b9e32da9cec2e9265633bc9cac3e3272720841ff538f810e4a1a995c2e926562f5c866c0cd2199258e4b187f4a7174dfc8ed92eca6ff0ef41e292eda5da06fc0de8b52a6fb07040df8cb6a6f74ce412b536d85ea07fc46388af053d4c2e3cc82f526154d9617a88b787661e0c08f831b116e22d4425898b034e1f9c05786b905094d7e4c9831aa68f143429d532b87c6209c1ff531f828648a298cc8cd13394c4e4878526a6174c7c3fb530585c64aee1f083fea56f1e643f952a985ea231293bc5e70c0d491688384baa4730ebc2df80b5244b047c0d352238b96181a90dc6830419485e02780a0922f245c4ce520991a2263a8f8d013036e42ca8edc0cd036546d613f917784861b6a899c05903e544b632d81f4a19b173c934505d87ca4a2c1624fcfa60a10f27c2c65b009e07da4bdc4832761237e029814d033a06ac2d9462180fe48e22c2c50b12f50426084830a85570a8c45788c680c314949c5403f8556018401f8f85057245dc10b858522650ae604082b88b0b018401f8f85043e086c90d91b521fa196c3aa905d11be1f4490b9225031a16140fc920906e60dc42fc860b259516163e7922321fa417490b8523007e3e140c687d1244a01748ed90cd0b0a238a155c03f1f0a0aac8bb8621042e3f3c02c9132a19b00fc7c2803d0f9e485c97e9222a18f231444f825a9f9f18841559177007e3e1410b821f22663f3c90d5017807211bc8864fe38cca07d27efc6592725188682e862124360aac8bb803f043e3e12772c6672259188601f8f850072405c03188df0fa21f3c912921724460634291809110aa161694985890bf24822155c03f1f0a405c03182ab236a18847ef921b219a37fc3e790c724463b9482e817f044244cc7f284510122485c42888550a4649cc949858525fa152c7f14ee59fbe486c15591b5007e3e1477290fd80b23f3a7f1d1db08fe))) (q (ReplayFast.packedGroup 6 0x1e0c7d38011032a066428390731e624c44484806510ae0242161d37d181a32dc1db82c31962175406781af196a044c09a8137196631ac2dd8a7903e6079400885ff0bf64b4ca2b851d13161044487852ea5a716ec3f3898b116a0db418d82f519193e669bf928e91bf197436e86310f1d147635c84d6858730341db86c9058513061f484a78f5617bc40142c3996e16e42ef8c0d26fa506425382c3197213e440a92d3295626144c688f711f612ec260851d015e32d465942c394f6237c17380eb0e1a03f407f84ed017e031c049803302560afc4a293d502c60f947cc42bf85860e4415f52238bda058c2b24cb5827249c246fc8df187929e609b81391969237e2dc88df25a651eca568a790b360e1491481b1026e32d6659878318d5237e4c688a5046a0b2446f4a7990122034a568cbb0b46513a46fc25b04ae02bc0f28c6b11a30f0c91144a7a6fa124c2538cb3027249c405781b107120e142e98cb70b72129460688df19721b8427c881525a6263c4c688d1114a12fca3e8411187a14f407585a12961237e2dc94ad25a6263445294a9187a1566075870d05ce0b02253c593092632dc2dc85df181a129c2ac94ad25a626144c5890f11be32d42b685270f060dcc63548dfa45e21ec2f69469187a0f6411a88c50eda32ec91c87f30dce13bc06d81bb0676506a3b6c81d0f56443a2acc51b092a32dc2dc84a50bbe29e453e8c0d19721b8427c881525a652ac4c2898d0ada48bc4528849196a15643f487ab296600fc61e83d9059a08d43a588c504ae19b43b686452691156665b85df197620c41ee87f323ba1e4421590d10cc61f4a253c51b092632dc2dc84a50bbe30349be84a7095a52bc65c86e1102a4b4ca558985131a15b4290922f114a32d4a3e85ed187a03aca598cbb106248e47e8905f1dd24064373812b026e237c0db84f30ab24322a59c7ab045952c690584ef0e3620c2a57c4ad094e124c2dc94ad25a652ac4c6856d114a32d42f69469295230f2a56c809101a32ec2f88709221e13a427787a90f56020c22754ab8b724f4496954a98592529e11a825aa94b1c2c5dc54a3a19a1f92a4fc791100552660a880db03752f3e09c853c979b20249a54bb987d2201243cc37310f12eae2e7924690f30db42c68c9b10f12e3e06781ae90f32d1c96f85cd0b962e3c6068c6b177e32c443c8cb2971f06fc1d68bab179e1e0c5c78bb9179a0794a4ac2f5292251eaa42c6c904ad51fe17a9498a8eb1a34106545f8f060c6aa0bc51502214dc6454889e915717941ee879911554d9604092a6a6ab08d40ff829ea5af4f5427652a9a8be262a946c6f124730f742f287f4a46322d418c458d86ea1632911c1370359412e36084f912c5314633081f697af1724361880b290921e61da92390f0621e44c8947a97ab18ac9b84b9f8b8a1f925a3c5cf25bd2cde11a90c693cf0b3497947738ee60422455c15d0fee48c40dd458d9936505c2c688ab101220b441089e719da07145b449e793ce071460f8cef05ae0edc36183dd0bca2cdc62782350de21fd44cb899b114222bca3f4b378bca0f741df83e105c60dac1b88c9d18f2054c17a81e5162608cc59b887b245e06ec3fa80db25192cde44f88b104be0c5c05794869627231444f825693cf2c4c5b38b6b076e16ec36185df07ba1f944c2922f0fea1b9c3788b2507c20b8c07582c106d60dc41198b4725522cda455cc9b282e16344f381c5173e0efc45582c705920b5c1ff83e118a12e7ea478c1e9157279c0e2858d282e22aca478cec9157279c0e2858d06d62e7c455934b193922ae1df81b30d8602bc0a988ab260a4d2c62748ab87aa08d40ff88ab053e1b9c378934b19de2f4e2f890f4915722ac45688a1117e51f41bc833e973f07141df836b0b9e327498283b7189e08d40ff88c705ea0dc463c4b61810a4a9a4f3c58d282e326c5898b69291e2d9c4f385d516c21b8436284f9102a482a4f3c3bf260a2c94166836b168e06cc91486c3015e044c9b283af05ea079418b947504bd1636a0b8c9b17a620b4a518371292a16345898b6903ca0b5c4f38b6b0d86202c5b1d0f1236e2bf633081f493cf2bf4416837107c617ac40192230f862d8c0a48783023e412a2c6cbd3105a326ca0b94a306d6527c1b89495037a054c5c789e713ca2f541d781e505ae2e7c1f086c3294a202c5eb858d0bd6200c96b87170e224d5431d90630cc2425aa52d09f21e24d6c0f954a385c60daca4f8371292a52940de94a3171d52961b8949506d6527c1718b1329470ebc5cf4bd397a62bf40e08b6697a706f40e28bd2a9431eb44015417a82e0efca508afd03824cf45b354a1837a071499e8bd2a93f2d1c0de8bb8973f0bd45cf81bd162652745924b9f971e2e7ca4ec23529370b24a4cc1ff118d525659b81bd1755231e1ea88c6a82f20ac64d82e506d652540e28b13164a2d1c1ec823506e22cdc1d782f5059207fc463c8c9118e22fc4579416a92b20ac1b582e519364cf460f8b67189e32740a983d9046a0dc4a4a8c78a92f1e648455495875e0bd40ff883d117a0cfaa49c1ff053952464c98318a91f173c9a552778b9649daa46c82124f9522e12b8381063152261df9487822606b2a42d4810fc9520e07582c0a90308d44c2898d11522294a3fc849053e095c10c8746914f229c42581a6a4d7033c93542e587c2) (q (ReplayFast.packedGroup 6 0x14f472492ef0966119c04d8cda97270174028805b1be634746d585a70b5a085c70a85451bfe1a0c9cb8e611b9e0cdc0328e4d0aca1534448935711de446c722847f1285256e1ce838b050a32744ad8e551aaa339472080511a3a016c6d58e4d031a01746f98253033a169c2d68225042e36147288e150a8a37fc3418e610aca373c9cb854d17262c5c614811f06ca300a6c2c0511a3a01746f9805b0b3e16b429f82250f9e3942672c95b1aaa395464e80350c9233941298df3009e016468e8dab1c9a11bc0c6901711ce215c048806900ce018c7228e150d663612672c59f0b62104426d895b1aaa395425c8c9d07160e741428ce500b23f84889c66518f13f866d584110b3e16b472e85431fc133962cf85b10822136c4ad8d551caa12e464e803507160e741428df319ca347402f84b90c92444c0bd81951c9a373c237806526121062889c4b9162a085c70a91131b9e061c7264ce5833a2e4402681a51b55256e4ad838b073a0a1464e93c51cf2506c69a804f009a3704672859f0b62136c6b68ea70966529aa0dc95b07160e74142941b044e3b1aa0dc2211c12196c10d81f51c5a1a0c1b39396a78b0174028944f1c1102ee05280ba92b70e2c1ce8285193a256ca418101283609440ce8051009a4f145fc8daf034a02645798215044605f470c8e751bfe37429e2c59f0b62014426d804d009e094425c94a71b4a36d439e8c27042a369c34493c4a94f0674a57541b8b62167c6848051009e013426d8ce5283635246ac859f0b5a359429e8521184552561108e04a90702340804c078d82301a7f0c525184535c625c8fe092b3256494c841892b70e741c9948312b52fe65fc805d00a234525fccd21009e37da4adcd7112b62fe468a937d044e4af43418e0497f3256c6b8937d0442088c95e86831a61256e6b8895b1a9a088c10a8d69255e35424adc59f0b62327402884db07160e741428d71292a3394028872512b637dc25c8bf9184e0a4ca538dee92b70144111821512b612e473a92af1c31256e10a864b009a1c943548035033a2e443658c2712b6211c04c94a703de2c5408c8da6a92b38341118215295935c664e838b073a0a142d8819f033a167c0d092a500b2136ca4a8e7d1ae2370c25c8251295f06945c854ad9c624abc76554958b3e16c40d0819f254a136c64e804f006a0e2c1ce8285292a342410d8d51257a1a0c1138d68a92b1c941289495097219244978bf9184e256414992990832529c68c846b1c41529e95e86830ec55256690821b1c324af434182271ce9513e1108d34841f07741074ce5a89e33946b6544f849a09447044c9d87160e7414285b10b3e327472a8d55292a13646f98253289e12d472454a3842e3472a4ac38b073a0a147f7548b8b4e51ce20584ea9fdf067c0d09472993b32741c5839d050a3fbc2d8859f09b2522c6a88215043a35346108d68a917067c0d08251289e506c25a92a51c4251f610a8010a8e707dc0ed86250065513e0cf81a1142a285c019541ba83612d42588d58a837358425c8e6ca8334bb4242937da6fa08541108d18a6fb37bc10d8d14a5db4bb4111821d1bdd4bb670282151c5132761c5839d050a3fbc0cf81a11c5a327401981db25d932761c5839d050a3fbc7168c9d25db08547044fef8b62067c2cf81a103ba00cc204862509b63fbc6b692ed03ee3822976c4091cf2093450b84b31d4d3fbe2cf85b10812136c7f7859f0b62102426d824f142e4bb46ac84b11ac14bb620484b9096a39b27f7c62508123fbc1288a17097207dc6fb4fef83ee3532672c24f1a99327631281f6993715247f7937898f30cb40fa4c1f8d9a1b4c31d4c0d8cbe197429d4b67848a0b021bdc0d50369097e2d485a30ac9096612f837b04b129e60e389ca93270b641f8497781d21134276458d8dc61d8a28ec81729450b0e2c682c325da21e45a3851c8a57142c2b8852a90f307140e38b528a3b32dc0e18b668587163464d887926fa0b0c1e781c7183e0ea428e8993181a31e44bb80cf19ba07943bc836d292a32724bbccb519ca17043bc83a914f2079466e85d5035e044c09a8977063a135c45a86b913161f9a606c77907520f0c09b88d1245202bc06785970b363374364947b131a22948399469189d264e3bc8c1f075233b416c8993019e337440b925928f5264e60f8ced05b21de41d48cb519ca205c36187e11316264445a88d911a251cc63c451d8586071c60f83cf26fa506428e8993181a33b440b83a905b21b0c65a8ce50b821f944c888d9131622d4a3953118f5a0f9c635c5f11005264e60f8ced019e337436282d90752171440b943e8a3b071c60f83a90a3a02bc0678cdd18d61b24a3d898d114a41cc627899325a7165c2cd94689327071c0678cdd1326071c05780cf19ba31ac36483a928f626344529073189e0e141c48558a0e70ea416594a6932706c4914899319c931ae0e380cf19ba031c05f8aa70d9231ac67281b10272174c1e18c790a7e150428880ad099a10bc019869d0126066c04281e51f4f3cb4893821f21ad31ae0e3878306e631e228ecc1f0a3a29e466e4c0d91a231e253cc6c9196a33941d482d5132606b41e18c790f060794a3d898b131a22d4452948a93270ea4089813718f21e0c0f2947b1213264c18e451d996a339438f8c1f02f612942ea81af026a04dc0f98c7903ca) (ReplayFast.packedGroup 6 0x39d46de84b3034a2f72a6dc477043e08947188d511bde19ac3308c7903ee38d402e86411c32498e34a926310c9536668c8d311a52067c0d08d2d08e60b0c247849101064a94a6bc2191a29535610c8010a9a73a8c10f8e2093eb52dca5a89f4a9a317241dc87e4a99f399410d8e3ca99b396410d8e3093eb10fc04189f4a99739442328e44a99311c423c8e70a98f365c2348d8894f3067453c89e11342073c4fc4a7994f253160de89b494f3072453c54c381124ae2a5cc5450ac93b2e70682251d9552dea3994b58ea203f43a8843f00ee040264fcc9f1c2a089c7144c9f8436087c7284c5398a632ec1678e1503fe327aa39c5b10b4e13ba756c025004e19f4a574e8d887e3a340748d0c9d1b036c07b4e698d1252da6d9c6550d4936163958aac9abb0b0c6c28d5d08ae11b47464d859cd239d42308e709abb35747484d618c4a189c0194d5d88aa3ad261ec06f1b0910fe21f8c3d057203f266dd473006530f621f839d072652d44fa49bf881613a221fc101087e256c1ce838b033a0e4c2cf8d61137e09fc6ae8db3057a27d4976865519b625ec24186a5269e1d641ff8c3d05aa06fc5c54c3d8b62167c5198c3d188a39b427a84d5187d36ce21f89bf1b6535764df843f25da35744ad843f020226fc1c5839d04fe4bb466d8655033a0e4c2cf89f512f6120c16782c90d4a4d3c3ac83ff277139b60cf81a1081201440194db3a5da35764ad86ad07160e744df827f0caa52e24f8c6350dc526fe6b081a1033e4a942d8859f09aa076c080804f006635744ad89bf1ab2114c161809f033a169c2cf8d650c0a17ec4f6c9cf037a27f24dfc1a1033e076c0278033254a19844df804f033a167c2d692c91d0207e41958daf0a8606944f885231ce126fe0ce84b308a627b4550809f037a26fa6aec40b020206746ae8e69096627b40d281bd1b6606644df4db583b6013c0194d619c423584080843f033e06742cf85ad0342087410a8ea30022076c952804f21fa4b240198e6d1b6a3ab42a18525034a27c2a60c19d13b206f44d34fef809e3fbaa5fc0eb01f552ee32a94baa97b39f46e1806118f23baaa5dc6ad29731d3436e4dc39c1a43f46e154b783ba52baa5ad2b90d660b02a58c7c90ac952be32a83990b5a1ab431d87cf0f921ddaa41c74d0db54f1632a8fa50d494ee660a81c1171941b603093811b713f3e7e7846308b239c27e7ce6908de3a327c6c48d0585361605293b8954b18c437149f58b62169c27448db814a41b241fc2231a291916356930c887f393421f8e511aaa067c0ce81a1107e19149e288db1cc22a946e78d85020222540cc8e151b5606947c68033081627d42a58e449f1b076ca414d859aaa10fc728883f1c9a19149e288db1cc22a942d385ad0ac6326e22082c2954b05ec0cf819706b634740bc80370a8e157c722866f00d23f3c04848db9ca2067c2d385ad03421e4446d836d02f215842058d8491b71e44728819f0b4e16b40d08dcf0aca153446d8d8502f610242058e411c8a12340398c9b033214846d548db833e06845518aa50065191641f8e4d087e39442d385ad11b638542a28e61295e373c2b2864508a211844a28e448c8b15343228d1d013a0b0a322c645033e06841128df3254a01647208dab202e49947c654af833e169c2d694ad86ae05e42ad8560907f393421f8e51033e20fc0b8816f06b616b49e29353058520fe726819f0342373c41f89c5081252b401981dd1c2927160cf859f0b5a068472093a91b5614f42908181138a270401953a9833e06742cf85ad028e4ea40a254ad887e39440cf81a1254a520e10c8df2a78b11cc724483f9c9a10fc728883f1c2a236e10c821f1be6013c68e483f9b9e39449e28051009a225446d8e411b563984471846d0a4206042a6883ea78b4f147228e510b4e16b468e9483294f15142b284911289520e02e941b844a37ca9e2c0351b9e39443378461056a01cc47588f324e6215c46d8d1d030e024246dc051009a390446d8daa8c8b190c3228e4100ba37ca9d1c1f104fd3f86034806700ca391470a855b1b9d30761128c1d1be5361601981db03ba300e6f982191c2910fe6aa895b0b62067c2cf81a1087e300c01984091c82392426a84b31c9a18cc32a8d850eb21b6a6c2ce490b4e167c73286030bf22af266ece4d081639142048e410b4e167c2d687cf0f92397429d8e610ac2147c2a48ac89807393421f8b9312b619541c5819d0b4e0e4c2cf8c031a3a337472284830d4a1d6473286031c9217e44fc83ff19cb06fc5484cdd99ba116c7244cdd980634746aa81db1be6010421f895b0caa337446e8ce51c824bf43e78e5c99cb167c2d684850f9e4eec278853e99bb077470a80750cf6067c97882b526f210f46e78e610a8e0d6c0bc4c0383b637cc0ee82171c292e4e0cf81a127452ac60c68090887f2e4c7208c031a3a39342378035003a007c4ad86551aaa392497784b319b62ac43a6843e956333747268e41080219542cf83990b5a39643518ce50f961f1472e853b0eee3984326851f25fa1dac31d867315622374353893a99cb392472685a70b3e399430185f90e5a33da66ece491c9a19542d3859f0d4a1d6473286030bf23372670c7eb19c1336e2d885a70cfa1a042744c039726300c7264c9d88a60b0a614c6290dc5300e720804d1b5635542cf85ad0a42))))) (q (q (q (ReplayFast.packedGroup 6 0x27140cb81990b4e167c2d6865f00a212042b48b930a7e113c3e18564980729e46018978993737047004c3d9ada3862601c0ef01e610fa53cc093138b16c42d389c5187a29e403b807b00fa01e46e68dcf043a377a53ccc3d138a067c21f804b01422e4c64d8c03090a4ea46b0817102de0d6c53c4d618b5a167c29e85a70c0a375c6e88ddb1b4617ec9704c03980640ac6e58dcf0446377264dc27b1fdd30f64e2819f1b1e30f46e5807902e205bc1ad80f513ea358470280111bee38042398c9a9bef169c2d68560987b37dc07a89f5187937de4e285b10b4e01dc03d807d00f2373410c8ddf9bba3ab42794c3d987a377a66dc0f309d530f64e28d61187a37dc704835706b603d46c78dc11c3a388405082c300a2336c2338d6c9c4308646b48dc10b6206742d3859f090213543028cdb1ada12cc2fd8bdd037a2dc270ec5ad1c524d4c16184731c4138262d885a70b5a377410c8dcd280615142b59467257137de0cf85a70b5a05bc6ee82191b9a15149ea856a987b03d40cf81711bba352c10c8dcd280615146f18de90ce630f4a0185b10b4e4ae46f5c2ad09dd30f60ee8e6d1ba2375422b82c31bd60a2495e8d7d051630f26f5c09b172535860cf87c91ac225ec0b88dd51bd2169c1c9859f0fa237ac4018ddb0c0e17f42a48d03101634126c7c04f18a135862d385ad14f223d42b04a798b4e16b42418560938b271453c86ad002e012c21f85b10b4e03cc2774a79938a29e400b804b087e01442d8859f01360b0c07984d51bee35846c74df78eb6195436f4d8f836e363a6b0c1b7298d23d63ad865511e929e64e28017009610fc02885b10b3e026c17482df05da135453c8a9f8c3e1b6a53cc9c5009a013c028801702a20e2c1c98399257a36cc36d865d066a0ddc1b187b324862a7c5bb49c58b62167c4e280f31bee028407a8e091c3a27d453c84d50db6067c0d08d6094f3169c2cf8e6d0c0a29e270ec5b10b4e0bbc17486e125de12042754e09833e06843198635006537de03e89c51bbf03cc4bc4dc19d6a08647124cdb9c42086475149c59bee377c6e081510b4e16b4050843f01de336c60184830ac64ea45bb8071042a27147264cdb8b62067c2d381a103ba336a6efcdc11bee028473681dd1bbd37de2d885a725d5300e9768c029bbf1214a0c8c03980639426e0c5b10b4e198462881f704f64bac21f4d9b8c521b7269ac45505852a7e2d6859f0a7a169c0a885631a6a35b46cd8a9f1c02086475a4d9b9d2208646fd4d6d9bee086473a4d359b7a08646d24c5184de31425bbc5ad0b3e14f42d381510ac6389470e8e191b4e2a7e2a5852103022dda42ec665244102f605e8ea68caf116421d40bd8b62169c42e84eb017a35b46cd80570812195c7048db51c5a2a7c10a8e54953f02f46b680f51a6a2a7c42e89789b6b067c0d081dd011200ca6cdc85d12f2195c2cf85b109a602f46b68d9b153e34d26cdc39d071606740d0804b01ea0a0406c4a9f90ba195c70485b10b4e088410b8e551c5a02244c184ee90bb02f46b68db50cae382405e8d6d01de513a32bc0bd1ada16c40cf819d0b3e068402a86571c5a217495284d301b209b472a8d9b01de2a7a6cdc0bd1ada068402a85b1033e21740ed948b0065217642e85b10b4e13ac05e8d6d1b3636d60788e549b3701dc69a8657043638b254fc21b1a69256e06d84ea90bb01f469a86571c5a02f46b6885d04da086c72a46578b62169c974865690bb01542d8819d0b3e068406c887109a5195e05e8d6d00aa076c2d8819f0b4e0684019840b09d602f46b681a100aa16c40cf81db0066102c2d382b909d102f605786571b36217405e895b1c59217642e8a9f1a6a16c42cf80af09b2114423580ad1cf102f654f8d3500ce07f442e80370cae366ca6990fd1b8202f4041807f1d2a377c0bf8091109e4bc447487c91dc502f642e90fd1b82196c54f8d35006e067c0d092a51cf212cc0d2818901222144939885b00c202f476f824b18f1217654f8d351c1221741128ec692b702044ad8ab1855a02044c18ed690bb195c6cd80af156238b442e8081087d2ac67048a9f042e34d254fc6571b3602bca5b4937833e06846da46578cae16c42cf80af09b22ac469a85a701b613ac9728e79096611442418ec71d724f7c43246578b62167c05784d9156234d42d380db09d64b9473c84b300fa256c20584ef1dce38b40cf838b073216b40d08a9f006601340278dc11c12086476389370cae3b7c19a8543062a149463d4a9f8c4e2a7c49b84691d8d4b9603e80511cda1204313842e9dcf2ac469a80db0b6202bc2d3807b12b6500c2774ab181b616c405785a715623b9c972843e9dcf2ac406d85b10b4e3b9c27754d9810a0d5c9534ee781b616c42d382af298613aa76dd22103f20cac29f4ab19c5a00dc03180a501b616c42d394d30436085c72a8e0921fa196c6e08edb01c24d7442984ef0cfa1d54352845115623ae276dcdc10b4e0e4c2cf85ad03fe0a6c76d87550fa21f243e78ee70c06200c76f853f1d7217e429192cd06d63292a69ce2d043e3b1aa5bc07701e6256aa5ad3f708313b5e2d885a729a527d62d885a7296a52dc4fa8ed7055a534ea6184e89daf167c2d389f50eba52dc304875b296a1c7c17680f329b2534c2d8819d0b3e536c6b48ed71c5217fc10b8e050cc207dc02e805909aa) (q (ReplayFast.packedGroup 6 0x167c2d6869b0fa20dc429f937f299e3f3c3f58c52811700e401d843f002e308432a81f9004e24dc74681db0b4e0e4c2cf83990b5a15943e890fd1d5a0cb4401853f0eee18ec36786d11b661ad41b3837301da5334a6787eb0116020c5bb821b067a39142a88caa811710fc222808a81db0e741c980810582083201dc05514f100e649b8035007234746ff89370fa2350c68985a70726167c2d687c90aca34b469f88030a9a00ec3a68d290c0634e42fc87eb1a0900ee49b8d2d0a9a1f446a185a70b3e03b46944039926e00d42d385ad007237cc6ff8dcb0fa21f242b28e011c1e153401d8e011c22169c2cf801101db180c3a285f91a0500ee7008e110b4e167c35180110c0611d42fc8cea80730884076803b0fa200e201dc39d07264f1ca12854480730e4c2d380ed100a399472c8dff1b9e074c34181dd0caa0e642d68e6100721f3c33987eb1c8a15ac72e8777080615443b5864f007503b634181dd19ba52ba01dd34915ba1a9c31d40399cca169c3e78e611bfe373c2cf85ad081602246da843f1c9a159402b80531c9229ac2a685f90c0614ec67d4035a6fa3854a518df2801b02f40068039007603b409483930b4e1f2401a86e7100e1d6c3e88d7f0bfa167c6bf81290b4e05641ba8607031e4b3a0acc59f1afe169c30392cc8253389410b8e0081db09bc628806300aa1d6c97786e0806b1d6c32a85b10b4e0e4c2cf80350d5a19f46d987d110061c7436d86dd056609d4275847f251d00d601d80390caa38c46c78ebd1dde085c628826f00c6370c01a81f51cfa31e4186846f1dd620cca5e403b8b62169c55884ef1306009c73440398caa24dc1cc85ad007207745588b930d06343422887c91bfe1f3c3e88d3f1a261ddc6a1806b00760cdc9ea9397041a34940138ead051619dc474863b1a7223b435387eb12be1bea01dc9370f9234fc01c87cf1a761dac3e88d431bfe344c5c98451156200ec0448ead1a4a34e43f587a080774ddca394039926e00ec01c8d131a2234b40c08d190b4e0e4c1cc85ad0f9215941b18d3f067a15340cd8b4a807324dc01d8d131a3234b43ad839d0b4e0e4c1cc85ad0f9215941b18d3f0cf20cf42a68ca9007227147568d39100e32ac3788c3901da0b1201cc9370f9234fc696803500b6348401c81b8807724dc68c803b126e34b40cf87c921fa065469f8d150cf204a419b81591a424ea401c8049002e05c42a381b98f9e3fb469d4159833e067402d8367028904a62d385ad250e05cc0438560807724dc696875b0716169c1c9859f073216b4688803b00c634543e487cf066a34ec29f8523062a320c3e88d431006202c642406380ba314201dc9371a421f3c01c89371a5a344402384011a3207543ad86551a76193497e88dd11c625b43e48d3f0cf21dac9f2893b062a1a9c64d8d14807324dc696845108aa23d4692400d817a24dc0cf800d03c61984628826f00b2015463c8017006a01740fa830d007200ec5fc8d311a5a344469d864308da443429088e310d64a4c4b693d927ca344c3b58d3f06b605bc0bc817b252d00ee01d80631b7a35a47678e75031a14843268129202d018e10f94c91aa2369c71a8e19270206346e0403b9d6a087c7124039817a0034330826f03ea0c3463c8c5100ba01642a08035002e01540f182c7126e169c2d682b5156215142b2803900c600ec6cb8d931af6367c6c494c902b24e02031cddd1ba2368c6ed8de91bca190c80b85210ed64f3a01dc06300763ad47388db91d8253240bf930920d900ee01d854d1da63a146e38643202e05664ab93d88077067401d81d703b2286c4f983b503722c4a01dc1591b8e00ec6bc415980c6213c6de8dc51b5e3524a64866d27023fb420080a511ce0564422484f807635a46ba8d5929924e04419c76b108500ee0c38063014a258473a8e8129924f5c95f80908073169c2d68565006a2fe46968d111a12344c6868d3f08024f642908105014a01ac2a68867158a20ca006c937180600345588d0d056a06dc689400d926e300c15a8d5d00723ad400680891d22152c2318e050076061c03292fa801b24dc60182b51aba00e4702803b1d6a061c03285a70b5a15147698565001a213c048845108c62514748400d8a9a061c03292f110c221bc88d8e9129864f5414582ad066e3584006815e856b067c2d385ad010a0d84a564039844a380449b8c031bae377c6d2818d08f216c42d38039002e015c4c18d4d1d962f446fd8deb298500e603282251c0224dc6018dd71bbe36940c68039081211e42d885a70b3e16b46da8dfd0cde4e2415a4ddf8812380423c81dd0b62067c2d3859f0b5a068402d8db5006637f4042866f1b96061c2a582b511de4a4c950848f26fd375e1128e0108f2300c2d385ad1f1a02242ad94a69b8314840944d8f9c62085c7064d7f9c22085c71e4c3d81d603e2601cc3d180634c26b6c05301f1210e42193e49ac3365c1128d7e9abb37741128dca993709bc36e4c3d987a38a410b8e04987b087c1128dee9807535c68c4b938eb61a0c6d94a798cc209ec0fb4a6d838a070c54a4a6b9b56148472049c5833e06845358a6d006524de2d385ad138a065c53c893703ba15147368565283e027c4a28d5c926f27140cb85a70b5a300c49b94b112f524de53c8c03081624dc4e28c9b172630f404f82c308ce11b47514b9394f2) (ReplayFast.packedGroup 6 0x51527a7c19d24ae175455e4ee78f1a174c7734f2787ce5282777d3390fcd3bae4078cf89dcf050c91b4ee38b8a1b043f3438391020e0a2c9c57d0826149c2c984ba9dbf01340a3433987b622a419c4ed780fe05ba753c3e31d4d095611a82549da712c44be4ecf8ba2134a765c3d307b632ba763c7031001241637e89049d8316ac2ce853c9d4f20946f549119d4e439c4888f4e9d4f3a9c10f822521953af6a15914a9d7322e44a64eb58e324e5c15d4325872e0c941404ead84f606d2742cf592296085c878431f87820c7c7424ea79e42086479b47898d121c72181c5130f4a1e2418146b7a8ba1adc31d4ea38e360b1274ac59d19093a467a28f59043a3e02746d09b0fb6425a742c26707453a061e0813f01a606b273ec985245e239a73cc07902dd39d62208e718bda13a2712ce251e8935a62f68d689cdb07fc65646578be21e8432b880486470c8c1d14e69917e0d12732d42b28ea2002730c2c105761a2472ec07b272d39668d1919f0e42468272acf591a62452a728c5e1183939362b892549c8b1c243b34d118ba63442720c7091b85383e2f683e70f76383a71ed42b1c5138e62e284b50fc91e5e3ca879712764f2a71ac5d527d538c696185629c5b51d410892a7010a159a714c21126ca13b2712cf3504323e02710c81d1bd538760ab87990689386640b8ae49c2b1eec4034e0f8e12201a6f2c6e71bc9241636689049c1b1a143de4e098d46123a702c717258937f636b8282848f091c35b4d699ad2158a6fdc441091137de1c882869bdf1e448874deb8e1237026f4c5f12755379606d93aa9bc711042764ddfa7aa159a6eec5990b52136a6edc1e11af1375e170823f07d21c2c2638d650d1a259a6eac20912cd37462cb93f29b9b1f6412183a286730ce414f4dc790121eb46354dc58d8608d412b4d0d81ae34326e1c81d256937062f888049b7b14349a64db9833e0c04925437b827e0dea6dad365285936be3b588429b4f49bc3654da3826204fc0194d218ba234826aec39707120e746ae4d9f82ba2dfa6cbcb4d02aa329a6c9c5c10fcd0c0e18187769087210c0304d8f9442289431d4ae595c22b9431d4d898d8630926bfc3030f124b1a6bec5c50b922f726bdc7ab1e4d1ade25086b69af30c040194d758d461d82686c5d503691ee63dc8d0c9ad316a42744d65857a35541604d6180ae12426aed25d20520e8a6acc055184135361e68d4c9aab02049cb4d518d4620743b34d4d879630ea6a5c4090816121a64dcc9b066935261d1925d048618ea4dfc40d137d350ea6a91629a7f015c2194d3b8be21ffa69cc1ff229534c603d92a69a5b202493e4d2990ee2fba692c70f0db5348620f84d29a33107c2a04d15863e0e8a689c5c1249d34460a181b49a1b1ed431d4d09903a49f2675c243120933763d6822c99571de42a04ca980aa41824b0c3c312c12e7e3608b9e993f21c40fb804f0921326e1cb82868ef71dec9cd47b18f4e1ec431d46ff8dfe1c1431d4c85878648a263cc441090d314e2f684ee8e0f11042b347018e021c1c31d49e787b6279a628c86728a130e622990ce824f01140934c1d87b650ea435c49b10d5213e2ed884e8c3719ac30d4bf98a2a488a5e7c50d179d2f46176932a9727117c5e84b7780e643ea359c0890d652d2e023910c8933101424c48ed8bca23b2473c3d711cd2b762f493aa958b17a489847a18be21e82558c5cd27d525f6024897c94f31704a2b4a6b8d023f7a50dc46f27010186023806093e70edca3d49c5878a476a4b0c5d3263d23a603988e892bf49649734957877e06c229cc6630a7121c602e8870928b12149df4937811225120fdc05d03f523ce05684cd04fd23b61ee87f291cf178495b48e38f4e1ec460f45eb8bd60f9c40145578d16155c227486ba7821352433c0cd11a1218e0678cb48fe3359c6b285b2867348bc3f883391189214e17483fe909f15b492a483f8f1a50da419c2bd0582029c9ce47a18e2a1ea43ff47458f561ffa37dc05b0a664dfa367c5d50365195e387863a898f0fa4385880086fb1ea49c84347898e132c2d94345868e0df41a241278a460c54093453980b614e230dc63f270d0ad64bd85ed090619642b493bf0ba214349f341b98ba2126c9204159837e3302076ca370382276a045c0d10db500e607784ea806f070457d400d817a003401c808b193e03b401d843f011200e404580ed007610fc64f8081006d03b6076941b1ca103b61139494806f022c2d885a7006e13ca045c039126e3a3468e8d31007620fa01bc6ad00720e642d68c9f0d1240ac045822704423a446cb8ddd1c0a100c0348661007610fc6b48027002e00dc052930d03f207dc195832d049636f43bb817f020a4f1c14580e110c64d7442d883711da214c05d861b0cae02442528e7508a202b2045c0392996373c7228e511fc208943378df30876198401d88f3087e355442b8017006e024460e817f1b5500e63e48159007200ec21f80170caa07e449b8e8d0116398410d8e391d5a1a0c1b380ec82b300e401d843f1d5a10fc04385b10b4e01fc279412986ce0dcc0b9408b926e00e401d8e8d087e022c6e78d4b0436373475680890102378c6ea8d7d1bb6118c46d408b81160e641c9868306c6169c33e88070072195401d843f002e07e449b8e8d0d060cb487e867d299a0e741c982bd0d02))) (q (ReplayFast.packedGroup 6 0x49746bc83a28d9f033c367543b838a26d29ffc98728f13ee67dc825321c94f4e871849086830f2c1a04bf797ee15fc585535587a64ffa92bc0cd020113ce2d484f2a1eb2c44a3c8b549d97174c4e24ebd8bc605740dd4e6d8f0e495a5b1c49b01a24aaa429c4ef0b66143c7f6437f870a200a155c37f0556214c5b18c0490a70f8c4294b63a4fa30d42f890f50dce0f8c4018f2718d2129c1ec81ff17ae22b445f8791190e05741a242ab86fe0f8c5b182ab077e49ac93c82e9297a1b846c483e324fa39942f88803094e0dd43e481731b2e4214837821921790aae1bf83e310a60dfc93e85f121ea0f8c5b18e6d10061b9c1ba82ab29ca2e92155c791299a0f6416883b305564db411a8b9485570aaca6a4e6d86fe49f463285f121ea0f641f188030f221b9c5b18cad1cda0bd49ff88c1115e2f5c6178853877a214a5ebc2c917ad2d8e988837f96c60efc7658c8919164c141ee85e5186a0dac634837f05d2202c75e437f986a31a46448c8b180a4b3c457899b06fe3072765cb63077e3b2c683930518ce0f641b594e318ce32bc17a82d118624b9e0f283af046a4f4a765cb63077e538c1b5935516c60efc9359305297a3b2ca1d837505a24b9aa1dcbfb03ca2fec62c86c50dc2202c89a52e78bca4b9c17a943b03fe2c640a9833f117e2664a7652e7a5ce302c65081e5075e1b1412b889f245e53b64058c1ca8770f5c16b83af287553ae1749278a9d30ecca67535596c60efc935930507ba31941b58cad05ea4d54a71c0cd05d206b493c839104fe5146142805928214d56a278c2f075e0b2411a8d8916252d8e5b1935506ea2cfa9aacb63037a2ec2967c2d70de24d525ebc235053d2d8e5b18bf1037a0dd45c34b6386ea4b3c5828b6306d62eec17a945117ae202c9c8935d17ca2fa42f6850d29c60f84075823f05763ad49ea80850ac5538e5dd8ebd17492d8e967945117ae2e544058b62a59f0dd4a71945117ae0daca6692cf2576539475ec2d10de23af2a71c37528a22f5ca7154e783ca0b5c81254e3a59e2d8ca6a52cf837a4b3aa28cbef037a0dd45c253d38d862c4a5ebc36b058e0ba417194e306ea2f5a9dfc8a911764f4a5ebcecb17ae2fc46188b8718ce32bc0f2823505ea4efa5ebcbd717762e545d2945105ea0ebc11a88c697af2f5ca72c1bd16592f5e5eb94d4a9c72fbc7368c2f18ca32b41d894e1846a0bd44634bd78de20ed45eb54df90e22bf4a6ed34309ad536e03880f8a6e34dc412b54d783ca0b5c8784b6383ca2d8aa6ac1bd16312d8e16b90f116c621c457e934309ae3622155c2cd046a0ec41e982f511920aac45f81b70685534e60e94cfa4be2e7aa66cbbb037a2d32a65d25f0fc9532617a93e4a98f1b9c3ff54bda68644cc0d64d979b3e365a5e7c5d3179d52de2e981b2a5cf4b9c6054d9f82a6367a736ce6d18c952c62e9853ca95f034c09ac135035952b62738486a94f0784017802502e20d8aa51c30b07452ee62f78bb8a94305440dd52258e661f6c8d64fef87ae1e647f7931b27fd170e1d885c324493af68dc81ff1d7952561b98c88a91706b49afc78302264d7aa16c5d5026a50b291fd23f11cd51ee1d68a7928e7492497b546f86e22cfaa33c15d25c150c617a85e507b61e640ae93ff286206ea686c3c51a19517e10f914aa8af08647b7545587ae3fbaa28cba503fe2eea9c0c1192701513e0f28c2ea4473f8c57e934303f644cc911543b8de208d49b654378536452a18dc3a7063550b606a81aea84b0eb43f253f78f4a4fdaa0fc5130b65506e3d285130ac150663d287af28b950162e99240a7ef1ebc60f47718a2a04441cd85b28d171a2c3b8452b823a14aa9f9c3d507ba32ba9f2c235075e20f2014c3b30fcd006600c802902954f7e450883d0622095a8edc76f0f1d36268ed86c11b11476e8ed8c2ea7b30bd40ae833ea7af09fc35693cf8cc21b6a3dcc3e70be21ee43878806a7971eac9b553c18f5a201a6e3c3e71b8d4efe08c83b1263f4c7c18b47b98be218ec3dc8715100d4ea63dd936a8eeb1dd428a830a86330bd418c50698b2e41a29cec7d706120e8a9c8c7830b8204749af4fef8bc23fba9c4c7790fcd4e1e220848ea5f7044c97d5381823a2f929bec3b3173d4dde30f871ca6bb055c9705231a4622322682c5e31a0938561f38e14a6571a0431d531f916a2322765cecb18760f5c63353099042200a97dc779246d4bb60fe80db05754ba64048dea98d70f9c3d6882118d54b9e11a8c3aa5cb0f4c37885e126154b861eb8799263a239a96bc27f258b198415252bf8cb607e295cc307222b1e1c88a437f9912202c64542a5809e07e2150c2a506fe0a8295bc65b05054a960b485ed26d54a8e08f945ea5431c343b24d558d06355294bc5c9023e51ba93fcc73101e322a937c05d1301495e3c5863aa4ab0a14140812580aa0492927c3a904ad492e35784f2a447174426d85a90a85482625f920928f1488638693aaa3b71b2467b4e31888217b471851a3982a44364078c30a1f74b5c15f50cf883e49fa836c65d0db94186548880f15d140a60ef81dd0579405ea18833e9fdf1e643fb4fed8e261c6431d4eb59d6a0b027f0c689272d3f7e2e892a289fb4fdc27e433b867645221bdc5d507860dea19dc33b11893f3e27784ed094250127c6cab9157a00ca7c0c5e10f32239c2b8850b02ae) (q (ReplayFast.packedGroup 6 0x4bc421b85491ce555f621a80f31a46087c70d82b92a1d44460379110aaf70ae427555798cfa543aabbcebb00761fc2986d30d2a1d55d63ec87d703b6196c31d867f0d321b6c01f464d8c8619347685573871a16741958199029203d40d955538086554aab8c6db0e9a543aaacc0cd0291352e3518d4aaaa30cb4760878e9c77152471d536fa96a19bc9b753858c861dac34a894b24e64e1420d84152ab234da981d36f11d120fe4a5861a8f131f643ea82af0f111196228883f08ca02b4981955108be116473755519a56114c6915303907e114423280ad2aa2349c735846b1d151196232956b24de114477290fd260555ae2d7859d09aa00ec26953038b3a16ac3c6853e88cb119441f95511a663a4c22f8ea488cb554441f93031a561194745483f907e01dc2d295510b5e13aa747ce1b043a390a41fc451009e0284aa8859d0b563a3c937883f1dc9559e239845b1d253a3eab3956b1d1e114c750556b88ce115474555679cd639bc22d8e72aac30e7c1c681f303f21984142555188a25584ab5956717a25544228956b2ace013c03e80a10b3a16ac333926f0ad204f4964853e97a3013c03e80a12aba0e7c1c6839503b639dc438866724de55242b480ad10ce5484343813d01a22f447158ecd1b7e35ac9878e53057a0a4c7528731034a2e9aab5d5612aba1144ab58e77015a4c3cab7d55d03b6199ca90956d9c56086c729530f8b5e1674031930f09b155aeab08477043e39bc0ed86672a42388aab4c6a90e421b2aab3d55d1a5e34caab2cd1b043a347aab1ce4f043a389aab0d56108225542ab0d55d1d4a557e2338eb6aabb076c32d932aaab700f47ca55218fb21f5c2059520aab31af4003939aaaaf1d0c3948e5a906b20d44a6555588ae0182697cd2b08e634ba9c2c64308e24e12995c7d90fae102c995555389721062aa8d5511ce611a4750555188da11cc7374953806e254caa7c1c3037a2f1aaa6c7af0ac1552e71180751d1555263ec87d703b61024333863a8c8f191c28f84b1082952d632186411d053b4e2588649296a141a27eced3096213f27cfc24f1f3d551e1df81acaa8b147c32687848877152433b879e8003114c25886490876000420c4d6d809a35b2aa1c3bd05d60ffa984c3e326114a7624d929c883b194420e4125865a0492aa0c90312394c3e136887092b319ec987492f8972010c4ac892e83df01240f7553f91b25122a27d44f191154ee1df94b6aa6f16a42cd853aaa6b13d40084b6996f62e142bc8b689117174429d441d91161072a8ec07b257952062d0860692bf0e9c16c86c312bd4d7617a935ca5830fa44004ebd83ca0042756ca790f064aa274ac081255d38a61ee81ba9afb54742764bf783e607d400b861f272d02aea9a881d06e62fdc1fe875f05ce1d5c1b380ab018e03c41e19069245204c419584ed2a4e2584714819d07d64974960953729c902ae1e180f903664c841f580aa97ef54d41b9881d10561f441b38d7d0e1a50ac08080cd018e033c7d080ff09ce0fac4b08e95091e2fdc21694ff058535f63e887cd2a6a1d8c08080cd018e02fc067803b060203fc074953a863f067418f859d1d592fde5a98bf712211c4e1ea8ebc873b16ec6be42478e26091a1c5c39d001a1ae41c58284916f170445b536d87a64db2814c2d1290120ce81488328a3b0eb428e530b87ae4c2aa09c3c5282541d62299074aa7b01fc99a4e95833a0cac74a8326aa7754c41e18da31bb60cd25a9d53b196615ec5a9553b8afe15e45ab4bf7859e0b545fb5539844608548b0539d833e4e72552c321154926960e081c513494ebe2f693aeaa6f071ca7e5535905654ce1b98036aa63189431986e2aa5f3d7c2348f76a9ef0edc3f1543b838e50ea564c1c729ed04b62b985791591040e0968102aa5b3d2c10b913eaa57198c2195529926e13b2960c40b18a6113496055278b4a16bc27755258bda158a279c5a109e5548e043844eaa431a3c31d551f80ae10baa8ecc53089d34562678d14aa370d842b04c9b844a085c8b046b7993610b2121c63b04861adaa8cc7e5130e0f44a84c8d507e13ab61e0832b1d5953fea838f5f2a123dda79ed4ff1eee087479e55178c3e113aa8ac5a90b3614faa89c21504423ceaa85c1db2a15544648883271ca6347c10f8e16aa1f16942d784e89a230f0c688550d88e24712a83d507239a11648f3550b83be0a02a84c4571ecd541e23284712381541633086e2aa073b9426b55018d720032081c51502053f1e127824d1f8d53fe10d822722d553eea7d842ca8830f5ca208348a9fb53f45ab8575198d53f62bd856d16b1326e02e8c9a864b0f0419254fb878604fc02b81ac954b43948a082171e9927c63118aa486430c8479e82151e510c86110821b21a502ae1e1819d0106102c0d681b3064216741d1925d0156368a109c2130ac1032e06580328603189c4f841038602040a614c61f185153e60b98110a99b0caca664db5810236d26a4c3c11a9153de0e089e0a9eb0e1440354f3809603f2a78c01b086541968f091f708ca3db26dac5f11b6a41941f38806a9df071c0e08bc0a75f4ebc2744037838e071401b4d3f8cbe10aa68ac65f1a7d0c9e1938d14a9cb5394a778219044a3cf2a77cf29043e434aa72d11d1eee085c8b54c9b8782015c02d8c9aa9c7121c32f86e2a99b02b419685409af3) (ReplayFast.packedGroup 6 0x3aa4330957f2a42392c10e8e2280170004745955d1d4a185c757800b049639bc321846500c2388c9ea80890ab60cdc1ac8dd91d621dac33680e11d56260c72587370d2a25244b9879f0a9a3a82070c66d0ed6190c20086a90e42186c3ce894b12921fbc3f6895524e64e6c4b9956903ae001c0ec879f095612dc3ee8585083501860008e8b2aba3a9430b8eaf001639bc321840108ca075433880610c3e1a2c75586a90c36252c9cd876b0fb60382345d55d1d4a190c232868b129649ccaa98d6304da0874725468b8ce21f643ea86950e3e1cdc38e82df1c950186aae8ea50ce207543218401081611943ec85af0fae0e842d2859d03b61a2c9c5863b1d6236dc343876b00c248b475546178fae1994199955080170004745955d1d4a55ac232800b1ac61934754861722263aba326c7d92a09185e73786432aa649cc4a584b90ef216742d587db1d661f1c7588ea10a7619b428f88da80170004745955d1d4a39bc232803b00aa4d0c75481f7061a1994757832b1b6e210c005876b0e66038675887c71d65002e3218061108649cc30b87c08003119421a956b296a00040708ea50cde190c3268eaf0ea63aa400588ff1ac64d0c1958db72aaa49cc4a589011c961cdc34a4901886a16bc2d28c3891ff55aca5a800101c23a9421a864d1d5e1d4c0058ea90cde119447f832b226523fe321955324e6252c25c8eaf0b3a16ac6db85430a4a236e61186c30d291d4e232803b0cc255fc7258227043a34ac711804f112a4e2cab08eb11b5e36da005c24b296a00040708ea50c86119475487531d561aa4390800b1ac612e4430cda72aa5002e0008ea901c23a943a98eab0d5210d4ab594b50c9a3abc321866f080611941368e4b044e08746958e23112a3ac43b5861b12962524939939b25e20184005843d11d249346db85471bb236440cc953c8ea7000475494b501c23a94321866f08ca1d4c6b1826d1c96089c10e87371a56388c44a86891d6240ac9818dd88ea70004754824b296a03847528643086a11941cf85af071a169405780430972554c14288e12af649d4711821f1a5603cc05d8d908c9b190c23285af0b4a19943a98e4b2afe32a47548d630972554c47088b92226092cab48eab2af6388c10f864c8ea7089c326d2c91a5503863e7800108ca55ac32d80e100063aacabf8e4b0076358c46d8d910fb21f5c0ed864d0d0602049cb863b003e0d9c0fc464d80023abcab5865b01c2000c75587d90db61d64759957f1c961ae4a5a8465073e0e542ce87d50b56388c15e829321fa36dc2a1852518c2313451a87eb2ae9038621a950f00023aa432d84350fb20e7c3eb838d03b619f431d801f184203843aa8753050a3acc00081250fb63aba070c7d90cfa16bc2d287d50c990006a5a956b086a11943ec85af0fae16943ea81db2b06000432d867d0c76007c610800301c2193638e80eb09d503861cf838d0eaa0a1407084b12ae103863aa8e572afa0ae4717821b01de34da001c7d929050006a5a8001096212cc0018ec9007635aa001c0032b0652d400084b324c5000eac194b5000212c425980030e3e55ac232957f1d9235bc65480f10cca36749b79110800755ac21a85af0b4a4f3c7648d6f1872498a000d583296a55ac21a846500024f3c0018ec901c24cbc729873d19be122c0778c1b1ad503869e78ec90c9211943c48e2b2afa03c467a8d6a80070004ab5843508ca000c0708cdf091603ccabe40e1ab06000400187892ad64f3c21a85af0b4a1cd4717821f19b634da001d56b00024f3cac194b5086a119499782b91b06219446e88e125e2240c88185010e6a38ba000d5832ad61934000803b2afe35ac4ad8d831a8d0006326871f2b0652d42328d0f0eae4e347648e531ad600046cc82b91c56086c0778d3280031924037850120ea240447f800312aa49cc97888610002038430a82c90d954e36ac18d0f0eae1934931c4350b5e16942758d838572360c9318e17044e03bc68d5263843e08740778d1e9b07355c10e8d529a1f1934ac184350b5e16943b4957b24c6256c68780f11aa6087c0798d0a9a1f360c6a3821f01ea343a4adc4350b5e16944ad5263886a16bc2d28d6b187303c4275464d8e3e560ca5a843508ca16bc2d2864d2af630e47648e2b0c9233d69c69552987352d42329262983702bc1cf838d058e0a1421a92631d9209442438c1a8c9b52d438f8c390086560cab584650cc255fc3a792631ca63b643268d99057238aa326d4b52ad611942ce87d50b56086c69992c92716193476885431b7e106429288e119ea240c4068506a4c719bc3219262987301bc61c4d879b32361c10e8d82ab0316bc2d2957aaae31a8c55053cf8fb24f3a6d7c30d1b5d52d6ab584350fb252d473b865b2b0255c473d5581a96a39dc73784350fb216bc2d287d52b021c7c391873d1cfe390c159c67d0e3a0acc2755581ab02560e21a950eab0355f435c94b51cee196c737956b0fb20e7c3eb838d03b619f431d801f03ee56046ad8285096a1d545605581a96a39dc32d82b91c3632a4721821b01de348aabec435265f16bc99754b59cde55ac232866f2afa362c88888f112a252d4721957f26d239eaabfc7d90cc209bc37154b588ca089c3a18d23259252d434a557d8cde39bc232957d1c86089c10e87431a46386c03b92c90a8a52d474386951292)))) (q (q (ReplayFast.packedGroup 6 0x18ec2448aa080ab1c8c9d34047800239ac00580031d2e12c4003803d08ca192420c88dd0cb610043ec87d703b644b4610801f0c7607541968e9a800f002cab5800108ca076c003865b2aba39ac02380031d2e12c4a8787d90fae19f431d95711581000e000955d1cd6196c005956b08ca1f643eb87d503b600ec9e780031abe1d6474c84b31d3e55c431d867f0d32338474e40478002001caae80471c8e002cab5871f0e7a4f3c74b4047800e0004aae8d271f0a092c735865b001655ac23287d90b5e16943ea81db2afe32a474b8d5f0c9212c4aa988e11172011c38f872305663a62023c7d90fae4e9c74c867d0eaa2b0431d40078016000423280071cd6349c74980471d2e12c439a80551abe2164432405581ea00047498e4701c25604a874047800239ac321800b2ad6119401d957f279e19346af8e470e3e092c02184b310ca23849399275129602ec6c680e105723a643358694800f55ac0ed8007008e015469b86612afe5484ab2406d843a346a02ac40b0fb21f5c0ed807d06560ccc02a841b1d763b74343863b0cca3b8428f806d1ade111c2c28e57043a38bca6188950ab612dc01f8de10a9a1c3467e45858656106c03680f51add111e005874301ea395a036c32b0666106c75d81db0fae1f642058edd0d0e18ec3328ee10a3e0154321807d001655ac23287d5008612cc43292731296111c38f87430e3a395c273828b13063674717806d21b5111e23286950ce21614717441b881655ac3ec87d703b61984abf95210c761a1c20d433388161f643eb81db1cf639fc33086870c750caeab581db065639ec330957f2a423a3a195c66b00161ca423286430d2a252c9398865065616bc2d2859d0b5655da195c4650cd6002c39486430c1e1a5202ac59d0b563b04199853a808f001c205800b2ad611943ec839f0fae0e542ce85ab03b63b2473b8d3300761984abf8d6b2a4218ec72984b31c561a1c76682bd0526312c223809f1d6e315c59385710c2e14ec62a40078816002cab587d90fae16742d581db000e01540238e771d9a12c4343863b0cca3b4475b853b0a3e3adc2d2859d0c0a1d4a023c0471cfe076c3eb87d908161a1c31d86651d06002c39a863f08ca16742d58e730a760cac70d86710d2a253c949821d1c86002c23295731b6217ec291818b0b110cae0ed87d70fb2102c343863b0cca39cc741800b0e6a18fc03e846527aa0cdc2ad85451ba63a1c336876b0a9a40d2023c07d008e530c19586479306185615695268657076c02395210cca0cac77682b903b654843328da1036e156c6f3432b83b6011ca9086650b56167429d800b09621cd435c956b06561d8c3458ebe865711942d785a50b3a16ac15c85850a4a147c6dd8e4f1b2a35c43f88199065655649a14585a9861c3467944b78b4a16ac2ad94b8808f002c25887350c7e1ae4205956b08ca1f643eb859d0b56076c023841b0d0e18ec33285851c2e38dc713853b0c8e147c25b88e119e6185445c876910561b2c16a8cbc8b0b19c410e8e5f1c9e12de3bd8646883738cc10e8e5a808f002c39a8465008e3afc07a8d73008617ec7694047801612c439a863f081655ac3ec87d703b61a1c31d8665008e105671b859d0b5614ec713851f19e61d5c3ed8e3e808f19c40ed87d70fb2102c343863b0cca002c2328047040a4b8a023c465008e010c1028465082a146c20d851f0fd9106eab98dba80ab002c2328d331a461cd42588055106a4da202acd330ce219b468d889d1a81001e0058465000e34cc691866b00aa347c20d8d0b0ef6219220dc6e701e2549a02ac00b000e348c25884011a6619ac31f87230dce1ae4205956b08ca0e7c1ca839b0b560b1c20d892f0ec6316c68586f9057a0154041855b0a8a20cc30b81111a8234f419593850f0631fa003c00b0e461b9c35c956b08ca161431f8007058e1d8c35484b1125e1be407787c11ace199425b8d768df30b1c373839f072a0b04a618c5b052a361a354c2c70e461b9c1cf83950d5203bc16094c3043a386a354c2c70d720e7c1c682851ab612d41288c26800f1614335800b0e461aa4ab584650fba199439080070c3625244a6895d12061be46c580f11ab612d428046f98df20a2c14d94c31c35001e232800b2ad61f7433287210b0a19ac3ce84650016001c25b927310ca1fb607a8d76896f12dc3234007801612c4335863f08ca3b0c00384150ef749cc3ce4007880219ac31f86a908ca186c4a592730ef6001c7ca47218e461b9c35c859d0b56390c3b18e5f09621c8472747dd8b0a013c00587230dce1ae4205956b08ca1f643eb81db0c7607dc3e0826d1c861d8c258844319bd1f0602781f7049618fc00584650f82356c25a861b1d7255a23e0c04f03ee092c335863f00161194258956912aa1e764a593688b0b013c00587230d521ae42328e770c9212c42c28e530f3a07dc654824b10c235aa3cec6651da2002c73b84b10e461b9c35c956b0b3a16ac75b853b0a3e33cc3b0851f10521d4e2fd8cf08b0b39dc373956b0b3a16ac16387631d6e16143328ed10e4314ec345c51f19e51616232956b19be0b1c373839503b6548464f8e2b12ce0a4c62d41d58cd219f433f86831d323a7470f86a90ed6075449d44b7a4e620fa20dc28b0526530c68d40e1843a387a030c2271c8d002e00081db2ad63a2caae8ea50016) (q (ReplayFast.packedGroup 6 0xb0a323c223042a45aa196c32d2319183e8c790e104a63ed2096c649025a183c3e886468c93183c233846d08aa04b420587d123c507662e78606825b183c0ec846d08161154233812d23c507663078647025b007c01381d908a2183c2058409112613c43e787c90ace1504305812c8c8f102c2048647238611cc8df464788c2116c8e3461b934a27b2307c1d908a21894013801f0142183c1b981f88c1f11440ec862d0c4a102c204860f2382186c8f386a50c8e46343af80f50eb647ac99e91e11f7e135c2ff84b31579191e228840b0c1e441400f802703b20284316840b004e0854a0e91588c37102c3078409238211a48f0460f8812183c22886250c5a1a9430d81d908a218b4013840d0812191c07987551af9191e8ca8453230518fe1de94528c37007c01381d908a20284316840b0812186c229897f042a0db49cb91508c3718b40138011042a50748af4617849a3f2a308c22321ed183e30791c508ae47da307c45d08a64732232c031003e1024207846502951616a83846308f211bc8e1450188aa11847b044658a76174c0a241d983b2119220ec049083912de319862d0c4a18dc57286c1157904b60968adb0ade2b3a232c40b081211947af8f6708a63db2232c40b0812119422f846b238111962058409238a11648f044478bd226fa0ecc1d9081610241a88f5b08b63d721a8c46708aa3d920ecc46f06a1075e0eb81d91079106e2e4944329a1106604f8488882b0eec1ff43518816102423a8463237d0cce0258d60865b46942a89092865707140e08b06840b21942348204863f19b4236885e85672f7c0df8cc2855b0d4494541d580f613c2092c3bf05c903861db86c30b761f9205dc4f529dd01b603680bb01c211cc85481b72011038685381b7200d02ee22d845d23e101b603681b7201a402c230900480db42b485284612155018635693770db5000e16892f28003000c750800124de0c34aa4866710e211942ce85ab065a4e2c757853f1b6e1ad4291930f1c960384752864100c23aac395861106e6062c5bd40618d0e1a243428e8b2a960184758400ba4de1e34772400781a203f2001c00b00060004333859d0b564b24003400b8006000433384090fb21f5c2b4930d0015011e30288308017000433380030ad2543c00086b5261e002cab180010cce1ad4987800b008e01b49c580ba80ab1e6401f40478b4a000433380030ad216acaa486850ac21ad4987800b00aa19a4937830d10e21194964804680db000400186b5261e002c29192c900d902ee6d6821d1b5101b672f821d1c6d011e0368ee11cbe1b5c023406d8c8201b43a180470d2a1b5c4a48e971c5e00fc978807526f101b67238e171cc6018e03a80618ed64de498b8784808f1d0c67e821d1c76387a005c00300aa0004aa4926f0cce21c420485a5072a16742d5800b008e12147648e931d6e00ec0318d6b25924e2c18f8ed10a7e36fc35a85230dae018403686851daa15842a481a517c501b67158e53073e0e5415e8ecd0e620a4c62f40618fb21f5c986404780023b9405680030cce16ac96480ba80170004208848117a1000e02a8001008e01b4001800b2aba55bc0318ec880170004aa48e971d26018c3418e470436387a001c06d0002011c02a80031d2e018c03040038002002c0ed80010cce5484348800300db000402380550cce076c69b8d2700c65574156404783aa10d43ec800108121f5c333930d00aa0004aa4806d024a011c72b8e53007619f46ab8e5b172643f46d6818d1c9d011e000954900da0494159867d008d0ace02a821b1c5638bc719803b1aa62e4c87e8da9031a389a092c4352af234ca001c00324dd01b6348800124de000cab240558002552433385af0b4a076c02a81d501c204946998d1f055a13a4344806c855b347c699952100d9049600088710d720e7c1c681d5050a04942d785a50071049600088710902034405640e180020494aa44055811a1ae4000954900aa0754ab79579091e03820eac00100174c3c00586b4824b5574abc40558d720154070c0010cce16bc2ce85ab015a3b9426c812501774e2c49e40558d22023400095490886123a005c0010cce01742ce85ab1db5001e9c5853e800702341cf83a1072a089ca88400180020154a6180890c8e076c00080552a4218f4001955d000e002c23280bb1cee394c01e84b108321cf442c40bb83b6000402a95210c7a4f5400180070016119439a80bb2ab649cc4a5822706b2398c33686948177001c1138e4280ab001c000955d00aa55b410f82271c2d015600180012aba001c005846500aa39dc01e86490962106447089030faa13fc28085f30e3e1ce476c83fd106101560038055043e386a02ac00b00061cd4003956b08ca12c4aad92731296087c30b93690cd610547194047843638aa001c007011a0004aae849100025574003956b0b5e000cabf8ec9043e38bca61868f0112260c1568d7c8007000c000955d000e076c7298e57043e1984a908e1680070004aae840b000e55ac3eb81db044e086c7648e2b279e1934347945c8003001cab5800100063a4c0238e972afe0182023c0011cd6000c749800b000e11942d785a52ab649cc10f894b1c3e55ec30d8e988007001c0008e6b007a0234005956b08ca1f643eb81db0cb6000c74b86490962106447088b9008e092c02a8e990cfa) (ReplayFast.packedGroup 6 0xb0a292c001044637e222ac7d100e50e6e1288d4e83df000470b8df5042e347a039c0011c2607bc74f839b1db2253c6e480731d12194476284551696237497885251c7e150c4ac452583de3a7c1cd8ed91d8a253c6e480011c2601cc744865108aa2d2c46e92f10ac6351429085ab0b3a14f46ff8525112a37b43128ce28ac7446c3e48ef280e7007c0f78e9f07363b6432c87c91de619dc4a78dc90002384c3ec87d70b4a16ac76285610a92158c0398aa311de18ec9ab86831c7e085c03a8d4500a2224c6f6833d1121158e762839b1db219644a781ef1d3e16742d584631a8a0144a0493ba8a871f2477985491d8914962d285ab1bfe158a039c959087a38fc0398dff1bd90e6e0f78e9f1d660a2622e82c283df000470985af03de3b641118219044a399c71f8d45280624dc347828918a507be4a78dc90cd23bcc0008e13071a16741cd85ab0d021f3c7788335062a256c74485430a4a293499586551dd23b143b5864f2a8a25c434e884719061b0c0f7495b803e37240008e131de20c541cd838d066a1f643eb859d0b56196431d8ec50a7e148c52646698cd21f2476c46698002384c4ad8d45112a19a24adc001044a384a4a7c01f0002384c3ec87d7129e351411282171db238fc0ee86830c7619647448eb312ab11ac161494f8b5e169497584f09277136437d928e80bb0174438910b130124be20c93b9037e2e523e0d2d900211e760f282588197007c06180ca8e3b007c06392b08cff007c6b68033017e0512322c2d505b6309a223d4fd088d190e00f86610c89182600d93588973182425c8fc309623eea25cc4b509724712304d1f91f9612cc8e744479992333c2b88b5a82b353bc0ac8bdc883307040e38b8c825b07040e28af280730e9ca24401f888e00e40e386090832007c0968a7e8c6708fc16f82c08c4b154477942058c860812304c01f088e1e7401c40278b3a1694304401f86ea111c01c89a5004e0ba400f86330c4a033493595470db64e2c141464d8bba307231bcffd286e46e230dc3e105ba259a00fc375004e0bac4158027077a111c312801f07fe0dc41c881f90c3618b6066827e8b1b08fc6b2440d901a51e2205ce25042e08948ba44098d86279a107c3e3100100c607582be805b1a8c3b34027804e111c3e04027881a18cc31286e3088e00e449d8027006218dc01640318e3a19fa013c93b0c6e18b431280272a621a94016c82b125d009e31986250dc6193449d8637081610248f29205239247f422b80270b1a36148cc40278c4a00c4013801f005a0b8c10781f71a85193635c8637129e19344158764929f0bbc326494d84a609348cc49499eea085c8b4458d8c6e18cc312858c9277102420584890c6e13b4077863708164c842048489088e00e404f926913491efe1cf87be925f0bbc3b249018022544ca9648ff8b82142c08e8eac91c3088410a82231e7d236e07980708c933ebc10c8fc48c6f18dc6a58648917320ac0924865a1e22186897821d21b9217e111801090b30edc41ad4cb24711f061ba861a8f7f0004140477b813e03fa38ec4fb09ea2b0231bc6330c5a18dc38e877b0c92111c01c840b08121224243809f0f3a0efc3e893048ef71924204840b0912027c223861a8c6f111c01c877b0c6e1e760e281c7137118de3bd803110420f8c63587d50c6618dc016927d134a06741df927905d20dc412494a28ef704b420c82c28df30fa43e04699a27246ec10a917c881f17c438e84ec80731a6454a83750df200e43bd8699152a0bbc207477b8d320aac54a40398df21a6454a882b0f7e00e225bc98d08cb21243bd403994ae1a6454a879d13fa0efc01c86330c4a1024232854124522b3c2ea87830db612dc82d440f8df2295c4e78699152a1e744fe8409081e0dac53982f510b220d44049391159e174c29d48358d322a543ce89fd077e0dac53986f9139e18b4018802707fe05bc1f0939702a628ec0ff9079106a0b2451248598d322a543ce89fd077e0dac53989cf0c5a102c01880270f7e0ffc3e1816f07c60f849cb81530ace2bb451d81ff292e2b6a3dfc9cf0df2295c34c8a9506d629cc2058031004e202441087bf15da4d7456d816f0acd1be634c837115291a6634c86f89087033407e46998d320dcc52b477b8d261d2a37cc1c3139d1a6634c89fd03921be44e74699861a00e431986250062009c00f8637005a1dec567878f0f061be40a588350ea61b8c7c6869920b51dee0e189cf02721dea41fd46d1bad20d6018801f078a20d2206c40d0812175406784d4906b0334765814b03591fc60678d108fdf1a8c05047ed83ca43a23eec6dd09ad1f0638582c08f3b0dd40de89ce80731be430d81130df2273c3ce8acf023a295c642859d0b2e3d3c2ea83c3035a062c0c486330c4a033437186991ef2044c37c89cf00721e7608986f9139e174c91483bf14d900e6567811d14ae0f0c205840d190a06b42cb80388ef7102420794b08ea717545c74739973e1b044c688fb097d1c8687690d904363cc237cc12d08322aaa365c3b324b229e2354c21b1f0d1a663648a248d171a8c3b4467f954213e45564669843238fa303c1ff22a1106620584090831111e99e85e90c6618b4205840d09d6111c075929b0e39169e2d386068ccf0b74933466585ea4d7a326c64d15821b24514464d8d821b0c50b4649825a))) (q (ReplayFast.packedGroup 6 0xbc1df801d0776051462a89e513a2277452989cb13f2079408c821c93bb07740ed89dd122207941648865038207740ef89db101a0af43858a0293cb0eec1df8c55005e00740a281db13a21a8c4f28a53139627e455381e50232023c77e49e583b627740f281c113ca2684047857f1e51277661c89dc9897003492e83bf07760fec6288a7b803a0094600837501421a8c4e8c9d1189627724e8cc55005e00740a286350c5e189c31c81db13a2272c4fc8ae50232539a4e8c9d1039627fc40a8a7a93a3076c4e8881529ad315662d89d898a3003492e83bb077e0fec6288c5518bf2764600837518b728840e589a698af409c8694c2783ba076c61390ec843b07740ed821c98ab077400e802f03b630041ba814518aa272c4fc81e5023208768129023043a40ba62ac1db03ca21942ff801090cb07740ed886498a30efc1dd89dd18020dd4625ca531873072c4d64c27a256087486c4c1f8d862882603c1df03c20ef4a8595010745073631386390f1e07346038c1e98472b2467289f8983f30044ee81c114a5073660f8c1b18020dd461189dd14a607345224c2386ea047c56489f89843088410a8f429837306c4d641cf9842073c0e589e0984327e40e48a90983f25a460081db1842307c7858f050af61e0c5294c2183ba3bfc0c7903e983f063c10b902c980f07740ed8783180e3c2a60dc11f1341301e8198217208930069988a4e9697062c0c78efd1e0e086477f4adb95b62d2c0c1818920412d2e56d8f0502fa3c6256dc18b031e061477d49ef823227ba527cb47149e06f45a54a4f949e26d45a38ada97fb2a5c4058a9a94f718d431386dd03b627744ff8a7b13b22e4e0f2913494f71b0c4ec4a4f949e189c00e8375172629ec30587d117a2124253dca4f06ea4cf454b862f0c4e29ea5c9d33d152e18bc313809f14f71a9453d869314f62a5c313801d0bd24c943728a83085e2a1c27b8413238d293e52781bf079e0eb499e8bfd07e223544c38b93173e27a699292df0b9e27a25c9c3ad07e223544c38a5913fe1b2ca118ad110c62e4a5fed33d05b627fc16a9423144d293e0df933d149d2f8e2f3944c97a3183496f4b93944e51e455f4a4f9012205c5c78a4f13fd2e3e407881715dd25a608d811d13b90ca6194896922092d2e0e189e095db17bc9e54adb837e2682567ca09134e04644ec4ac18d862742559c6350c4e1b72524ca490f062aca55ec07f010e4ef22c2c42f06a31614a7f83510a023d6a419c001073e1efc13f874f10652ab62f6844126812aae2e088ca95472a845de81bf192d2a865a38cad1542071c64b47178f521c5c96045938b7e164a550c375169e2a8c4168aa0954707146564aa19542523c6564aa186ea07145a746038bd215942cc8602952b4f7c0144a7f88825492321c23f0576496c321827e949f173c9d04a1d8e2a1c3c31d426784ce09e41d1409d943a07945274097813a025c0194a738db61b7413a928e94db4b0c9a94053814e014c00f45eb8f5a17aa52bc6ad0d0e18ea3b7c76f25661e3a211c4d703f6004206ac42301aa135251dc50b0bb6154a51ac16102ca032a514c5f109421c3c277462191d215449cc401f803e1882512c01f1a91090e00f8242942f007c6ed49fd803e35e24f6c01f1b45214e00f885293cf007c73649cf803e4fda4dfc01f28311ee600f87b89373007c7f649a5803e3f3a37fc01f0dfd195e00f86569303007c6ae4833803e20ca1bec01f06f9238e00f88e292ff007ca2e4701803e1c023d8c01f0f6104ee00f813a92e7007c60f4967803e4a0a4adc01f2871256600f8c50929f007c9cf4895803e4c5231dc01f0c7500ce00f80328e8b17bc3a2489185ce0afa42fc05100fa120422785690cef06e421745a581e206ca2b1c50b0b823ab2292c0510859136692f88ec88ab11546038c0088ab1b243618c7e80e71a0c72e406980d2118c9fc406d825a53545ca4047858601cc22a806d008e394c1fe8ea50b5e16942ce87d51d6e119c23a95671cee34cc03e80510c0a1362023c07308aa01b42b18525008e19dc079952689b320c4278875d01ea1362423d3e511a9011e0238e5300021e266fa82191c2d011e2d2859d0faa0ff43ab80468cef34bc23b84791d41158e036845500e6158c33b87570f1119de7298e4b1c9e189623982c28ac7115403685628c2b4ffc46a45638586158ca8786152985158e72985259c9611cc727406d88aa01cc2ce85ab0a4a1894028806d26fe0b0c2b181d50f9a14fa2b1c0010736004433b8e0689b31364423406d80da0b0a1cdc2230ac501b631285af0b4a4bac03984550a4a18941cd80510b5e167444984f1108e1364077806c908f16742d593e08737211c02882c70ca20e342d2859d0b56224c27880a12452217c44888950736549c9b188dd8f8e159244ace2308e6389a448c5a50b5622542b2893690bf16742d286051d92093c4978369042a4f54715439b858e0e7c1ca84e70ec60af4077839b2aae1cdc754439b8b5e167426c839b184e2ff41498edd1d5612d46b948478002004470382c30cef11cc701462588aa000433b82230c4919de70382271a2d0e6e00086770736382a33bc24f049a35ba334c21d0002088c6f8465180020e7c1c6827f099a1efa312c2211a65158e10a8e2a8a4b11542928e771d4a557c16145258002217c292854388d2) (q (ReplayFast.packedGroup 6 0xa6c7c44d0b9a164182577c815101a2bba695c59d0b3e4972693c7091bd1348e2dd93d114f1347e17a883c9a370f140ce88310faa268492e4d1786e23002687c1df03b60f141434d0b9032203454d4cf385ce33ca672c9e719c933f63e187b30a1a3b9c9a6837699eb21c402c854099e71c3467585ed01d6143415f8cf327aa25f4a054cf3857e1ecc815936a99d714342f6844b2a9933962e98967246d25f69ea951a91d350aca3a87fe86bf1d9c356876883e307c450b435d86be0d741d144538966114c4be937311d101ae03580a52035338e18294168a1f143c94e4ce18d92482266fc2e124b505d600d801702e9336e027887286970d5c1a581109953067c4ad838a993f49bc26b4c7f8bde31fa641c7b3254925364a68fb6947f219ca0945a38b4628fa51dc56d1475099e000826681ab175406a450188c6140263fc16927512ff61668bfc8eb30bb43ac464d90221932635c5cb268d31862f28e28873f0e441cf4bbd95422ef22f5c81f0bd50a9632d82a48f7f0e343df4c5f8da233aa62dc0011c0531560008df498a3000470940e1902a0382625c3d9277d30e61d793de934b17b44d24c218bc24c2a35bcd3f0d6d090e37f824298370f4c967473b8e764892603c3b925452ff61db8dc493032584a7d432780020c9a1cfc39f130125e60dc89790342067c22680cb006610a49774acf860e1dda553c50d14fd29062f6922094570f8c41084a693b7077451549ab931622d418d4833803a00bc4d5930507c220cc52049ab93b60dd40de89aa87372a9c163839b159e022c1e081db03be18b45c7cc0118452b3e1638aa703b60e6c0ef862d267a308a3acc0d11bf90e6e16383bd2a161ae40068acf171e1d640ef81e107360fd41d14b8f858e076c1de950b159e1b5c31381dd003a00941ba88650d460284161842f0642240423a84671ec52b3e1de82c701152b260ef81e10faa0f8c1d14ac18ed21f1c9a9462d878a18b2553c2c7006a283c16d8a27267a28860e38a2094f72e3c5fe408b8c6a189c0ef81db04fe022ca854a6d952e20543058a9094cb113c2764a5d85ea519a526c9f91499053600e802f029921960ee8865149e452c10c91ae949f08541119174949b53144f041cd980e00d20a6c14d03990c6e17a831a93ab07740ef89d494830f8416e8c06947f16a426f85609463110453649a18c6a18bc15883f7070a077c0ed89a114620a1c0668995184528c613a89a10c6a18bc15883950726189c276906901f2217c53949a187ee0e1407881df03b60a1c51f8a311342278251fc6350c4e21dc36d4a31834618d431386db15924c9467249d587d22752517c7810efa1872515c36d294d2836012802f02de180a504c4f70585169e2cf85a694070fb41b98a4e93f306fc4d0c9f9038626824fcc37307da293c0e389f893df427c19e91bc93bf0bd49c849dd9ef642ec0bf905893ab1c2c15e49d185360a5489f49c1874e0ea450449698bba1fd22d6d021216e0c54835428f851e306c4e0428f92d227bc526403586e216b401a83e107c60f2460089d513a228ac5048a0714420ecc17a85e50b7620340ff87e313ba261491788c5051e1fd24e8c9d5006a0f841f189d114ba26bc51f49d1876e275460085ad006a0f844ef8a2f146e0bd40f2949113a1277e4ea8c0103fe26bc529880d0592277601a81dd07ea452a4eacc01006a0f841ef83e303b6283453b8a41146229bc16481e5101a0fd487849d18b762034a7b49af83ba076c16481ff03ca432a4d3c1e5059243c2334c9af14dd16b62d6803507c619a41ba81c513a919a62d680350cd20dd41f081c5135519a62d6880d0bbe19a42dd803507be0f24012802f13a21fcc91c89dd06ea05bc4d389af838a26ba4d3c3b303ba0bd44d3914b067a427a4d3c1dd03b60a4c14790dd211a233c0a98991134e093c3f249dd93ba16b24e8c5ad13a227761ba81c5135927464cb8987006a0f7c4e88a0d081a0dd453289af24d6072c4ef49d1932e00d41e482f527ca0dd40e289a68f1308d497c466987ea00d22d6cc01006a0f841ef83c9144229bc51b8a530f062b2c17a93e5117a16b44fc89571396054c2d8c1ff067d16b60de8375139500d601a838d07fe00d4269c7d1087f07740ed839b0f12394a1cdc1dd03b619a41cd8e0687f71c8451386c1142905f65108815144d00d64ee803502fa0eec1df83fb06ea1ae46008a7b0ed227420becaa7006a277435c8627003a077c01281e100560e8c1ff85ad0b3e06742d8843f01b2134c1b88a030f9a05f404f893d277505f60ed819d14060094017836b02de05f44158ac082fb2b3c1278da502fa372a567cdab02fa373a553c1df03c22a9c1b783bb29820e8a553c1df03c22a9c1d183ff033a20b41ba8c54954f0efc62f4a03803a00bc0cc81448d3307740ed86988e431b243618abe806b277401a8a03077e0eec00e802f154e0dd40a2821d980207740ed87210f9e24444708f3d043a062c4e585fd10c92a9e6108375159e1f6c0ee81db154e26b474283151871308600e802f06ea30040a28c2118a930e679a821b21b930860ed87db206e093c8274aa7954e093c0c48f34954f06247ac4a0387fe00d60ee81df03c2076c1fd803507452776006925d18960fec1ba89dc93cb07740ed821b044e43543a690d68e431c846109147042e3d524eec3bb1802) (ReplayFast.packedGroup 6 0x427c082812688fb114424292fd23110fee01381dd2072413419e901c87f30f6c91e43f793aa103a015c3e700550fce01381df03b64f3401a43bb8c16342a1c9cfa7072645c410b8f7c8727089410c8f4086a30d44161430187d627f2158c14d1595027604e943b0386272a0bec3c30d9d00ae15b87ad13b5009e31a86270056009c0be86dd05d20fca0bec0270ea20bbc17683010056202431a86270dc6132c267817d2696342a0bec49b004a00bc31c87d50be237ac8878d2709d20e4c23d847d07ee155a013c3010056189c00e83fb004e0bbc0be84d11a164eec69380f1224505f601382ef07f60c040158627003a1344217402787f600ac40482c7081e107417182e917a605f437382b1004e0e941dd82ab102a4c4451e8a5914ea08d49b642b180560fec207841d0be21f5417183010c5e00941fc93eb01ea03c41588a6b0992107c515844e8993189c0ee801d005e18e40ed93bb155a146460184c887f300ac1fd840f083a0f8c1fc8d2a89a3202468587091ae90fee180802b1012189c00e860d26950c061fd933d07f60bbc180802b1012342c3848453a21e1f243b043fb860200ac40483fb09362b1413894771d9e135c1f9841d0b3e03d456483bb0556053440a8ad087f70c0401583f307f2009a1f9c8090c16103a013c02b10120ba41fd80bd1592107401383f324b9107657786350c5e189c31c8ae910162b92207c6350c5e189c31c8d371c322a42180c30105da0ba401588090c6a18bc313863908a61b6c69b85cd1c3229b2180c40f0602134422982ef0839114e31a862714e51076067802b10122a0a207c02b101218d43138301158a4a3c36e82ef1a810fde96d8518856318d4317840f268109c60678e34813b50ec548402b813a107401580f305620ff41fb84fc8057107404e802b08a60ff413880eb0dbe508c17843f78faa34f41fb8d3305e11b7e07583f70dbe0efc69592688dbf346c1784453856210721fbc3f708a50ac61fe8c23149a0dcc6004271813a107407c802b803a00ac1fe86df184617a4158932501b209c469592de856303c431a862f003a00ac4d082b12756036236fc3fd01e203341788d3d09fb2d1c418445393420bc220ec41d05d213f4066845289fb13f420e82e910ee114a27ec09d0c6a189c36d841d03b6077c14383c11a1e0ba45c744538c16308a20ec09d0c6a18bc3138025005e13f407980f50e421074352809f090612149de928f0dbe1f24518817107f6482c7e891dd23e600fc22990c8883b1c8431a8627083a217c3aa859d0fb9217e31a86270b2e1f7636e93ea883b18d431386df08391d56317862726822acc9f584d70b3e217a390c6350c4e00740ed8e1100e23144390912f0eaa2ab40dc93bb0fb91d560ed80110c6a189c36f91351a8e1cd455f472183b601c431786270d4a1f2451844fd8c4e027431a86dd09fa182c3aa8721144e288436081c1141e285493589d88e431d5439086c3038e070454b926b13fd1d5660f8ae089fb07740ed9179226a085c7c3409d858e077417382ed05de27a456e89e11a92027405780f5291e35146a18a2104a634bc11a84fd038e2ae227ec6c91a9e085c8bc4253838e28da04ec9e901f22b744f08d491a9627a417782ed0e3e189c00e863903b635743aa809d0ba64ef421982530f1e10746a38a492271107620e821924063f346ab921c883b07746ad425383ba007401281db061a23441e180a1035a11041978071083a08648b491791f6645548b7825322f910769018fcd243a475c909921f04a712d4129851f083902760ce81b3035e0e3427e81b3078606bc0ee801d004a00bc0ed84f1033224fc1bb84870a721f4c1ad8cfd00e202746af8219242643142a591ee9abf45bc846854b22b913f6317862703ba00940ed885f09e2114422080711abe45a48bc915509fa45ba6afc219240648748eb921309fb17ec27e4d5d804a41a42768761035e354e24184f09a970bb41804d4993c206744f4862f0c4e126c06785d527d613543a88d452a4e217c27649e193c22b741778a83958a308a4f0c2ef05da007401580d9150627e44f04a8395ba27a40ee81db1f663ea410c8fcd0eaa41a46a449e1941e278405a8a8295bb27a43ab906915ba13b407a8d49035e549c313862f033a217c4c4801d005e352c04f893f0f9a14ea6a5c02509e1352617792df18452b764f4875705de03e46a480cf15ba308a6a4c0af05de0bb417382c71a860eb4414861594420f3c0e383f10c2a2ae26a1ca33141e2a0c11a83b70d924ceca3c49e99a96352407880f305de076c6a28d431aa6351c4f44d5385de03c40798d451a86352c17681dd1aa6356e8bc91691f66355e12984b51429354e17780f101e635146a18d4b1a92085c77a8f751f0e12d44f44d4b8eba352407882ef05da350c4f486350c5e189c31c81c7037e352c6c78b4713b127a60e381bf13d22ae26a5c3a9058e0f3c30a83f09a9303c407982ef05da0b9c1638a33141e08d46a28d43150635246a58d4f876e51e4364937a9a97079452280ab10522a426a4c1dd03b6351c6a4821722f2094c7d94d499dea094c7c34d4780223ea425a91349a8b07740ed875d0eb6102e2058e2521ba087c8974d4395624fac6a0c5d5184534f60ee81df07d23a8a69bc819102a2a5a699c19d078a4972697c1dd03b638947a28ef90eaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x106a390c44126a61f14247471d88822502380c3ad0b8a1b0440b9443173d1bfe2fc89150aa51b7e4c688fb098518be2f18407080a15c4555862e8d3311049d98e748c5f245431746058b9e1812323c7ab26a5176699e863b264a17a4a1e85d9080e101430285b50b9e23dc34c898526622a6431b89e28bb3182c2ec85e30c0a16642cd86df0bca191a36fc8270cf22a3234cd331150919fe04f819a8cf339d43fc93528c7706fc31d46698f76159a31dc407080a4b7c992860b0b6a173c4f5933d103e280450286c10c75195e04f80f88c8f4cc454e463b8bca147231cc5c90b8a27aa31bc6c129a1106e360841a8c6b4c4c2ca462f880e100c0aa85528c4f0d6415788068c43191c62b460d99d6174c0ce84410c19185667585ed0ba60674286856126a61836226804724821284251801c8bf3101420388ca8b4f1a8c24845578106250a291cbc910162f2a27ec2e525ba4a52269cfc71299132e09582e4817702ec16144c980fa354a23ec3a9132505d60ba8892887f091494a441d806605140a580c5296d103e02c92be87f70f140d943f78b8251c2107c821041d0fd6356924a87e719743578044803b007467243bb803a32a21cdc01d12f1014e00e8052812f007404b437d803a28d2197c01d14ad0c8600e8a1c85cb007438e42b1803a19fa065c01d0195007e00e801e851f00749954243803a090a129c01d13d9087600e885283ef00744f341ef803a273a0f0c01d137d077e00e87b883bb00744dc41db803a26920ecc01d0dfd073e00e8656839b00741be4171803a238a0a6c01d12fd051e00e8700827700743d84127803a04ea076c01d12e5027600e8966811700744ad4063803a2562022c01d0c7500ce00e8032806b099c0fb402f87d20f9c1064027968a2c3c1658b20803b011400e8a4d168e027200ec373008a00744048027006a0e6c01782d70592291454b8a3303ca275454d80630f9a30041b68c2714c21e0c17a8a8728ce2a2c6de8c2280c71f4400e4045803a009c2698062806b00743e88035148a00743e68045004e07740ed8911028e065c04583150f8e0db4865906321de0cf4530408b804e07740ed90ed228e08648d64063803a009c1fa81cc808b007401381dd03b606640224035803a009c0ee81db006a01163e88910806b0fb46008c230332300400e8809004e077c0ed87530c5a270430a402f85aa0e6a015c2211e89009610d8f34803b00ac1ba808b008a009c0158035077a542c35c800d15920fcc00e81df004a00bc0ed814d083a0dac09381710142018c077862d05ca05bc07681ff039e38c403841cf83ba088c3239161210617e40c289ca82e3009c0158035077a542c35c800d159201140a6841d01160fcc0ee801d03be00bc0ed862d06e224040a2821d0ef205c435184cd064215042fc82b082e3009c0158035077a542c35c800d1592011420e82e506d6049c04581dd03b623843b380ed13ca07fc78f414d9a2e00aa093ca77101a29ba045c02b06ea009c0158035077a0fcc0ee81df004a00bc0ed8127122210fc0e6862d011603bc1ef883302de182c33481ff1fe606dc83c4147804e07740ed9025207208648244127808a009c0158035077a542c35c800d1592049c68b841c824f00ac0138063006a077c0ed862d004a009c0ee81ef039a00bc1ef816f006a0ef4a8583f3003a1f3c3e486a306e213340a28541051e05341fd8a6680c7007401287ee808b009c0158035077a542c12583f303ba077c0ed839b10ca3a14316808b01de20cc3a68636805700ac0228127028e2a44031817114c20db4a1d4171804e21941cd82d7152e1a8c3e481dd003a076ca1d817b0996079489d90dd067a086c83b88931e69051e09380450056009c31786270c72078460081470faa27541f48a9705ae169c5128a0e828f049c01583bb07360b5c99e8a96824f00ac16a83ef0735018e01383f71a150116015802703be076c02282d5059e281c31689f8808b00ac51982d1152e4cf401381df1466076c1648a0f0c5a308a015c171008a018c0158127039e1eac0158c0106e62832031c171008a009c317862703ba007401781db03b2051c53d88651d0a018c3e786a5090a05140a585d3268d0766022836d06e6049c6008d0a828f009c0a38865267a342a0a3c171008a009c0ee801d004a00bc0ed86a309e23a1468585e724ee07640a3417182e20114129812706e630040e7425382e2011400e802f024e073c87f92df0b9e051a0e7c0271a16103c88787c91c8905c6022802703ba009401781db066e00ac1b6817106ce3004685914b10ca3a1484f87cf0f9213c42418699237a11448c986790ed61882093c02703ba076c742806303320dda031c32f061a009c0ee802503b643c48a588651d0a1f2434c864f09e2121424191bd234e11448c491930a3e018a022c045024e1f0c305847d081d049e30581db004e01140ef840f1a16275401581cf024e308c3168253146629844d78a0e84a7009c0e38253144226bc53741cf83b60784186833509920f0c0e744d18f9e43b2264c1e103b6132c26884c9135913461b98a03024d132e4da83731489132619a83c313f111f68878d0a824f291440c8a52808b009c0ee801d004a076c82790f110ca3a1402287cf0f921a648de91a7062a148c327876b0f0a25c44b7886d253211f4050889302f6) (q (ReplayFast.packedGroup 6 0x71c2614595813e0402261ca89150a4a140078a10884315b42ba880d138626f42fd800f0f6104de091856d0aea49ac06781c7151232d44db4123826e048c55b41378bba16ec2038405219a20342fd800f143e0f142dd8401080a108425e80af07f606b42e98ac70af629e44e3813714a110862dd85dd080e1014883436f8802101c202924486d32a342b68a888013002440685dd0b76101c2028369036236f41d28779219a1f8a1b4c00900260dbc1b44403826e040c46882e502ce024c0cd436f8af20b0c04f837506de04dc08188d10336059c172436f901a17742dd8407080a23dc4c28a79038e291a1b4c00906ea1b7a004c1c5001109de3f987f50f221b9c34c40b7a836121c21081d8801320340098277137a17ec00489a9001f1b242fc4009802617ec13b89bd0bba16ec200800f0012101c30c8403080a092c1e28ecb019a06b44e181130af226ec1b488f9121612f425d852d016e1ae4360885b13a6252c17686a3280203f43b184e723c50da6203840511ed09de935875480270da443685950026130c0e2827706de18e4a1989a88c7309dc3a9836f137a16ec2ee8407080a4334206436f8ea616ec40685dd080e10140e388f7130a0dbc1d283c5077e1f9450886c915090dbe40685bb080a101c2ee88cb132e48e437388f7126218044c288f9038e1d4c91481ad0362166c05780cd0dfe18e455a87dd06de292a31cc40d09ea39d450942778bba044c31c882504ee1b7a412c1390ea91b7e0e38a888c73044c2dd85dd080e101493588f704ee261431c840d0dbe20941ba89c2904b2f3c3d846dfa4d614e402d86df1b7a1ec676589a88dbf49ac21986b51432197c17480cd0505130e40684c314a21f7456381c7038a2a344ab89c6898717740918ab70b76101c20281c511ee271c4c28867081a287a091c1c724d62a32009c59510da0d9426189cd00262a4c1b2880f12b22aec31781230c6a219465a8acc8c6b0d9405780cd104a1b7a091c365026e04e449f401386ca21b42ca84c3139a004c00483ed12ae2b342f281d124d6220c3d888690c6a048a261c36503862a4c4138a2306ca100420384050bca49ac55d862f0d9223dc47c84c3015e49a4aa385d302261ec2413c36503862a4c43b85e51d960334a4487b186ca10042038405159a209c3d8482391ee288c47c882284ef101c20285c104ee1004203882e904b1b24511470187c620942ec459590da0da41b285950e02249456c8a2b152524964928a8d06ea07144e34925945624943b68a98924b28ac2dd8407080a20542ef88f71262261430080e109f2284443b8a848e030d942008403038e2b644928abb0eda2b8c38086c109ee2aa432384410b52144c73891c123d2197c190492586ca259c571881d124a129a4b3c365102e25644adc1c3139925661b288631f2224fe56687dd14a924961c286ce8b2b21b449f8ac306ca2bac2dd8401080e10144ac8a9d0bbe24942ca88fb121e256c93495470ba6044c2948ad492b70d9457585bb0802101405780cd09861b24516495986ca071c575484385da210a4a6d479059651ca49fc36515d621b493581c715392456075839a91c71b9c0758f9290db0d944fd863b90da278c0e2837513450da61b488e313c60dd431d48e386d221b61b281c713f51b7e20084050dbe5092429c3c503590da6429863b06d2255c9428cb510da18be1b285bb0c5d21b605783650802101c202886d1576288c2f188938d9223dc47c84c290db02bc20384050bb6071c47b88f90dfd05960b0816505c9209e1b28827159a16fc55d486586ca100420388d1035a29541e287831446217e29392ff13e50da631d885306d1209e2db85b915690da62f183650802101c2028369248e234443385b5015e23dc47c836f0dfe071c511882315751bfe20084051422208c54243698bc6217c2dd88270dfe05741b4863506d6290a1b4c36914d1217e1b2885e90a718ec1b285d510c649ac92388530bc6217e566863514a9214e2ed8827838e2a2431a8a468fbb17043ee46358802101c20285c10f0618d231dc3650c7627342dd882713620d944e685db080e100c429815d0aa5214e203840511962452413c365139a0dac3aac1c7136d18ee0aa87550c75208e36484c28eab176c2dd86fe8c770d944fd81c30bc6055454983bf06ca1b3c4138aba8c5f171455d456980fa545c2b445eb80fa4d8a2ecc2ef24f1106e0ff834486cb4cc4305863b0bd62a7420d8a8d0c5e26dc41185d914fa15bc40485c10fba1d54523836514c517ae41185c1083618ec54685d914fa15bc2f186ff02ba17ac531482f8b8214a2317c823083618ec3178a8c904f171437f4823a66218ec87f8a888c732ad44ab89bc88372d1c20d45f9880210142e2944328f1106e992863b0bb217e431c841b10a6278a20dd3250bf218e44118ac3140a176420d8aae9047209c30546398c72182c417882715e118e631d8a9910462a722fcd3250c7217e2429ca7d150a106e27b860b1012106a2fcc5e50bf2265c43e83dd0bca179c96f860b0b3220243f992390f221b9c2b2949913291bfe20384030dfd20ce4048ac48ff3126c920850d0342067c3f78167089a502a3f7c127006610a429e47dd8802101c53c87bb8f064c023dcc5e511ed1ec613b85288e03100420287008eab101c20285e12632239a20dc401080a) (ReplayFast.packedGroup 6 0x36d2445cddd111527ae028804d0a7927a603c807d2815050e2f6814293cf11049de49e582d6338a310c62121ca450410c919e93c714343b389e30d0e55324f1c76906be07840fb87d293c3452c8d7821921e1276e028952a93b31f6495949d78c3e3e924eac36b0f8e274e8158dde939f4ca44e691fd0e5648124e6c7250e6e47fa446c19f1119272e8da8282938f1f243b449c38bda1a8c22087670ed2506c382814c938320345b549bf965215e459249bda0a63db40bf90aa9377166421c938f0ac11dd6142866104fd034e28680d28b5716ac2f693531372011c1d145ab8b561dd41d145af8b5e39d402349b98eea15842b2844d251100a6a488028936f203466249b5809a4cfa4d8c80d18ed26be23c846d1eb926b640c880d102a33624d4cc91191e104c64649a5890e014424749a38bde52924d0c7670eca1a5c0a6499383b2112c9ee46b78856198c35b45bd888235a2043c50d0ac2021c9b545b799d6090a05bc5bd0b6e2f0a009c5ed08821a8c05b801292ff1e2c190497980a2016c0cd4973891e122432c843286ff110473a8dfb06fe123a06bcd0d033a175406b849b127525c60b6816b006525be4b78bce8873166421c496fa85e36f24b6c6d90da201124b3c49f01390c8e000832292b711eca92469b8d361a8402249598afe15ec67447778a261dda493c47b0ad51836279952487f7143430695248757059c49340c5818a0eaa069c3c50b3214541fd922901a6052a4a5ccbd14f231b249fc07d0acd24ae27a92d492531c2c6bd492782c600ca492c449091124862ee8a791a4626142bc922f04ee0b0a48fc27f050619548bb48f98766533c32648cb901a20545c44893930a2d4c9178276805700ac86e47038046005c0a5420f839a1c0c1074883860a0d8a1d5c0d3006507b61d583a7175d07ae0f581ed04d521b6734899890d3188c93d43398de208d419c898490cb0bd494b4845878a52ba420c92110451f8e99c893887f31bc41fc426b8fc6208a130c26104d60e8a085c10b123d1fe62e094248f0b1e144b687f890771f5c956406b822200ca004c00900d520de0048a2e8f2f00243cb482f801220ea00ac0090029209e0048844904b00244934823801224aa30ec0090c391fe600489288fc7002442047dd801220da3dcc00926911ed62e0878300511ec61db8d128eab107c2d346ff930e30e497a46df902a2064668469985ea4d52321c3db2991101e40e84068c77203440c8cd28c730efc9ca4267a4b609fc321830704cd18d62ee8815209518be9288619a49211f22fcc11d0639073e2f888030f46073a261c82d158912f63518942880f443c38487a30f420534121869d0ec1101640f927c880307cc7f18cf4826b0b9409a437f8cb20c821b2c15115d9002600481c106c90dbe3d787a500890d961b2800906de06fc549436f86ca0dbc1ba89cc86df06f4004425f87ce1ed440341438ba21fe2009c441093639c2004c405080e0d940048143159a0dbc56c85e3155621f40098571139a15bc554836d14e21c4c06d809f04be03e21b7c36500120dbc1bf89cc81ab175406a436f880220241b2800902862b342e089fb097a2bac1b7898514f2130a25ec40110120d940048143159a28ac40e8a9315c60f3c1d684bd14aa29e42fad53f132112f61b28009080627ea200c3650012050c56689fb0802273425e8aeb1456129c3b68a9307d22b8c51c881705a651ec261c40314a912f61b2800902862b342e0836f130a0dd4549880f14f20dcc52a440180120d941bfc143159a0dfc52a81c306e22a4a1bfc5c106ca1004203811d0f060dfc296890b06de2bac515876d1526205c57140d5833a126c2f68aad01aa16cc07280e90a2a00ca210c5ed089655342b3949909e50dbe20384050f71050e0a1800906ca27ec2e9836f038610820dac3c5019a06d2210c365001227341b2800913f606c41c28cb512ae2a4c431825f157618bc2f185e50c6a2b645758809094d0dbe4a38a9284bf02bc1b2800913f610042038405019e033455d862f1045050e12f80af06ca00244fd8139139a050c2e98401080e10140e18a9306de27140678aeb14462aec31785e511250dbe4108ea70555097e1b2800913f6174c12f92691525097e1b2800913f604e44ad4009801218ea09bc50d155a126c867805325b5048e12f8c52801f107ca9b84d48013004c004800f0bfa048c2fd81c513ae28ac41089c706d626c40b9815d2161048e0e28754801f00242dd8013080e10142fa90cd001e17f42dd812312ae06c409c83a50fc61de46de81c7150a2a3468c857314f9048e00781c70245003e2fd85fd0bea16ec2008407080a1294007836f0d721b042fc84c311ee23e425e80af196a234435a8421026e18642b68a7914a2282c25383c51bed130e2fa85fb0b76100420384050c7202bc88384bc826f04dc53c84c28c7317d42fe85fb0bf216ec1b786c1001e100465a88d10842186453c84c32395186665a8a1915a618fc36f45f98b76101c20290cc8987207452d442195aa297c51683c5290e0dfe20084070f0629e41b4d2ff0a5904de40e8ad28247048c09b85df0bde16ec2008407080a28ac5448a850baa21dc7c88a11148e23dc3d583b70f06242c4c2852d0fc6044c404837f245104de1ba8a9c82470dd41b44009802600240918137084215b440685fb06ea))) (q (ReplayFast.packedGroup 6 0x1a743714775878a033416f925b0db60f1411f80cd0ee918b611f862c94d31c3417380eb21f5299e418920a94c70f941e2823f019a0b7c1b3862d04ce06b4000805901ce223420e483b85ce0f940ce83c5047e033492d8775107605340a38dd494c304cc52fc0e301ce00ca52dc0eb04cf0f940ce83c5047e033416f82670c6522461f282e711222d9c103809c94b320345e5407f87ca01fa345c2e3047e1a2a519c6e713f303ac6f149e7819a0b724e5c0eb0e1a43ea4acc3e10ab1249e16b91b68fe713e4a5540d981fa03fc02580d88af70f8403fc23f0ab1000e03f8a2b00050d7e0e281c115fd09de1e9835e8007000c2bd8277038a2c9a2bdc00313f10d7e0ff8bd684ef20340e2800303822bfc03f835f16e619344cb898701c22c54765827716d90d7e03f81c115fe0d7c58a8235076e0dc41b58b3916920bd4a4d435f85de27140668ecb0b36551c5b68277130a48bc91c86e712ee39d49e4810084ef29e41b88b388007000c13b81c5166109de00181c503822bd41ee835f0fe6204427c85dd124e2c2c07094ab130a48bc47687910c2a09dc2bd4927838a000c03f81c115ea0d7c3f9881109f217747658b2913960dc42bd8d23163d1fce0e28b2e800707141af88cb06be07140018b8909f2177c52c807f0fe62c7411a82cd145a0384a5586e7131a229449c80af2a7649a451989588fe70714001835f171213e42ef807f14b23b2c5be89cb06e225646918b42800720342ee800307b617740e28a59033a0d7c03f8a5b09ea0b0c4e58a13130a21ec91787f50fe61b9c3c885af124d272e22083bf05d22714066810113ce4c84aa38095009a0394999825303f2272a52dc35f038a0f6c2ee8a590be6296c5098b1b130a52ac91787f30f22185413b8b6894b70d7c0e285dd00fe29642f989c5019a3b2c2cc954716f60dac1b88b410e06348c9438a7f16d129661af81c5119629242ee81c1160e000e27c86c10005295e1dc8a0c8c6b1bc41668634872b0ecc506435f872a01fc1778a57077e0714415837107fe2c7c1c8868b16160d7ca5e81e52a6a2c9252bc1c503822bd2529c1c115ed26fe2bc8d228bef08d416486c907a6294a1cac07f10560bbc1b58371038a26fc0ce85d907220e541e4868b06be0b0c27a85f7101a2c745a88b4314ab08d416483b728fd17de17785f7163a2d445a182350d920edc1648a5385ea079458945f794a651e42fb898494a72c3c0ff8e2d22d126fe0e28a49101a071403f882b05de17cc4df806d06be0b2416184f5233926fe41582ef06d6070457c89c31c5a07fc16184f522d117de2ee887b245e48e447686e7137e1e442fb89278bda110473a8de32642249a528c235149b0b24525c1e51a9d29260e08b08924f16a406d94a1124d278e0ec8764937317641c883710d170efc066862d28a2551a2dbc5ed0b6d0d7e22086a30d160d7ca7147a5815e54ea2dbc9e30d3a16dc18187a50f0e26e43bb4a398dce378a4e8ca3913a23fe41498ff4942751e458d49bf8dce1d9c4bb919d255e284a2bdc9bf0afe15ec626495992b22dac2bc8b7c9473466c8b28291201d283640594d28ee3067c3b8462f902e18ba007c5d1001d04d600d813482eb065c0ba462787d2189a01ac6610069273640b8a38934b283471648ff8e7a2732198c19d28090c8e1988322841f18a4107450f8fae143a3b7c57111fd15a64d692cc864f12042b442dd847e0f8416e838b077a0c9a331c6630edd000e1ed800292bf205c4af46f78ce61bda03fc1c700fd1ebe38287af08964eba055c0c9020101fe03f81c516a901fe055807f0bef13d4161407f838a02ac03f84410bf617fc2fb8b2316aa29145af83d90d460dbc7048277090e02544cb86b51416261c30f9479257a2c44176862080ff17b4220941b0f56191c38393b31462145473a807f0e1e1a6c4d280e50065291e32f8768948b2d5427c8b5c884b203465d436f8a1a17b422086a326a6506c243842506de07649134a43901a333251ec80d193128e63609424946f03346884a35a8f23022519c59b1ce927a64f480a0945f0b2c58d4a2794d61502511c80d189102ae0e380aa943b0bd4a45494d875a2532055c1c50155281e1e280cd05da06b407e892181ca03a412940ab806e2d5459183d90bbe289c5038b5f143a02ac5118b5c81572d5c01b8a270bbe224c517892116222cd41e280cd05da02ac0d680fd00ee03941294a1d943a18543d98b44945f00dc51385df16ae248459a88931622033417689c31d0203f4a2c8100912752ac449840c940f177c51385ed0f561db430a8b5d16ae281c58883c5138a03342cc81ad145e348c59a8367137528be3238b52940f52ac5168b530dce191c2208a06945b0edc1669234944f203440a8b5f0eda2d72511c6c1000528863738a1f892613ba09fc3c3027e06b250ec3d31d9625845888b35046a51e41db932694331f1c2b34a1590121f1c2d542138422084ca924a13852645a2508c36d1c59283e2f782b711d12836a6193c706ae159a501ca030021282e02884328427084410948f3815a23cc1404227844e086c8ba4a078b5239c2502c3ab14fd280ea9c913f0432465a500d29503e20a1a02fc197032a017c1d54327864e09fa334d4c31c5a05a433449ff8caa4ada088c397022222524fdc5ef1c2927e60e28b748a27144c1a349ed8572) (q (ReplayFast.packedGroup 6 0x2d5458a83ad0d86205c0df8aff0b9e18a459388170bd2101407586e5269e2dd45b68b6f0bca1704285883514421472314c6c30bd21b94a308b6d16ea17042dbc6f1106910fe09f843f0b6e2d7458d81ab165e173c5e685cf0d920eb42e29479130a17a420280eb0dca4d3c5c48b7b1702179441a850b0dce287c47b45b7827e10fc36085b716222c8c1db85c5080a03ac5af8a7f0b8f20d437389948b6f04fc21f85c70b8a1b040df8af50927205c1d685e9080a03ac3728b091602179441a86e720d213bc9a784930b6e2c0a2e3cb47027d16de285851c887f10fc53e85b716ba253458d45b78b8a1b0437885b710b22c422dbc6f10d8217141d68834887f10fc94d8b5e887f2d1c0df929b16110d2e61c88d484cf099c5178b5c84cf0b4c1668b1083572d740df8b06827f04fc13382ef03560ef431f8b8710560dac17583712a864aec5a68b05167e0e4459682f5116e2de41a583ef0b6e2dfa1f7c2f528620a547f7434b96f20dac5a68b2d03fe20ac17785b71c7a365c0b9907883572dc409f826716320dc459f836b169a0f540d582c90abe2cb21a2c70b098e1ea46b241ab85ea07941db86c9162608cc11a8959165904fe133813f16e217145ad8953078a033476589c5035a2de4089834507de0d2c5a69471167e0b3c59681ab01ce210a1a5cb5b068a04fc4a9826710760b3c5964345827e254c5ad83cf019a0f141d68b710b8a099c1a28cdf06961ae45c3880f287d0d1609f89531d962de406683c5035a2d6c1e789c5075a2cb41a28b870bca203ca3d83f1167e234ca1086e7124241a21a2c13f080e099a09fcb5b04ce10fc4078b871a122dc41338b1916b610fc40483ef101e2e1c9888b4d12a60eb4596823503fe231c17a8b3f0e1225845bc83c3165a4c445a681ff0d921d146cb8173068a227c4c2907313e602bc09f81b30b2e23a4842908121c6147c83d434583fe22ec6f78344898b05cc84f443f96e22c645ad82d5098906ae2cd81ab04a6038c21f44c58d9217145ad8421875a0c3e3f2899111b20f3c1f8426784ce0c3c5b884210af62c1495d8809170a512c0758b87098a1b9c53d923888432cb41338b8516e210845c385e5141a0ecca37442184ce4e4c187cb1916e220dc58280b5076a171c3148b870842099c17183e1170a1b1407583dd10162e7c41a8985131a263c37388a510960b040d38233118a0974187946e906f099c1f681a303a2222421089fd10120b8c3148b87170a2dc458c86c513921b842e283b7106a0b5c1b887cd0dda1ba459f8837236518a6210948d04cd186641089fc88432c645c28b2d16e21b141338421170e1bc42e283b7101620d2210c37110420aaa133c95314ee186416f83c5019a496c3ba86290d5a03ac133842094ef2cb45ad83ad170a0b4c9658b7128e629da548c8d925ed18665ad8b8516e22c645488b8710260f4430c8a7695232a4454bd27d15271f1c1164a9196322cb45ad8b71259625320a7c14f0399272e2f28a0c8f8307943e0407f80fe272a29fc5cb0a7d2a3634e86d50ed126860ec89a09517044c3cf4325864a4952544d1c723ee11bc7b74a87a39a47542a690a2950b00447b8822523fd2a0e1d98d1e94ff29f45af8817171129f6405880f16b929ee92f863694ef2e145ad89cd8b8a273253ac69d008929ce40c8815198529c645688bf0835298e9d2827694c31b0c07093390d1529265248bad023a2f62524c119023631ea522c815179127f61df930493cf20345f949b985ea268a2d2cdeb070a443c38485f109da489c99081cd0d3a16943b34255859209520abc1570f323932295c7830a550bae17589b8907f0b4c5cb434b903a20fa172c34b05c92756499898726f9268e1e985b092531f44a7246f985be1f541f48db9047e0f0437c942701c60eec04593a313f920461de93948f3f0e9c16a81e5249e0e0418b479d911a052a345c2d70f3915ee4f3868a894303ac03880fe802b02cc3cf892d00290496074857a8007049400181c5038e2d521afc3d10796328a001c35f077e128409281c516e6000c171837116721a2ca5e8b150dc216ae0f282d70d8643a21afc12506bd157e1b58a68881b157c3e94125838a000c0e38125081a20242d58b5d102213045af45ab80060f8440484a71195103600194b3024a071c0e280030be6103401b8a4516ba20c436085ab11271b8490545ab85be03341e28a630eea496c31486ad01d6108615f8e5d01ed103600183e1024a0714171840d033a0efc93c836b06e21a2c37094bd0b561b242108b890fda2d0a210c00307ba0f8417192790f8e177ca3c898510f648bc91c86e701d610844ea82be8fdb0b5c3f645ab963a2c6c5868b0f07ba0ecc17a8b9f130a23141198a14881b0b8c1f081c10bbe17cc5248b0707ba1b04206806d01c2261443d922f247223b4373879101d6108415f82c107122754982440d801a0f8411f92bb077a0dc43e3836b0b5504960e381c50006103440489a31012224c092880d16bd224e4068a48881b000c494840c8af7025407f440d8af6071c2ef81c5000612845af8b1107ba10344c2922f24721b9c44984f513f221e2449ccf3112522460a08a61112128ce51992388af7000c2bd803725a62712537c81916bd1286001882b0af6128252cc81914b129b640688191831128617385ed0e1a51a43b387650942) (ReplayFast.packedGroup 6 0x2d45d848db813e024c0798a6491a3234416d82cf18c9234662282d119a9077607581dd057d232604989248ad717b41d5856a910f0b4c14f485985ea1fdc98d9354905f287466b4499893220ba0abc5e102ad2146173870d0061208e0fd94dc8fff038c5b347dd860a04bca1447959fd2236a135c0df01ba09aa3c9d14b28ea46f2376c1c318e51ba69a18fe901ed1aee60d923b251919961ee815d0f324c74a2a44db89b6536a330c2f101f9194e63381ff195d18f62798ad68c6710a426a44db83f62bf426d460d87e24bdc1e88c668b27179468244218be203ac210409188a20242279c5ed019e067424d80d51275077e43581de88431c6c9d5431b89ee164a0e8c2f526da23243f588bf26a9017e09f805f03a109d616f823f147d07460e88275047e0b7c51f815884eb09d463e886702b109d666083cf02b233dc62c82d3102e4a1412cc6cb19e1074667b8cc102b20f3c6c48c2503a231f416c8817075a491c2da943e83a30b6440b83ad0c5e1b2c1f88bdd19e2235465a88a1015e1a2a0b4c3ad0dfe54220b2ccb519e1017e02f87e90ad209d466a813f06362e7c4c2922f0d8217142f28835141a1b9c62280eb02ca0b7c31982bf07ca325447381e9199d059613a805f19aa179409f831b141a31143f485690d82171441a80eb173e1b9c4c688a5106230543709019036e432416b91b702ca210c7e8825901ea3e1c27682170ab645e20b2c5c50d820c6c5cf898d0bca283441a86ed0dd2261491788ed182a31140759019036e432454781a303a2221c0b28c9511ce1e5466788230c7a079c20181f5226905963608a8f02d205946678cb511a2195c3c98cc918e632dc411878303ca1a4c209865286370ecc1dc83b718e62f1c4338c1484eb017c1e887e90ad204fc13a831b084208fc16f8a3f13e510862e283ad1b1230bc16a943e86371fa42b485c50d820b6c210427580be1fa42b4813f04ea319418d89f307a20f140318845019a06b409586ab006603a407b82c713550c6e4a68c2e84eb17943f48569063613cc0df827489e70f444e285b505b60fd61d69444868303a4019431b8fd220c42b486e11b121aea13acba5075a2832136c4f701b61dec65b423ba8ce0de408a41e9a7aa13cc2f6897d0c1904561e8923e80bf0c6c66a86c1027e0d0466b944b188a0db464a81ff05a204544ac8cd528963114168836d192a07fc2f881e90476450c42c805e84774d94a61820d07ea2a7a02fc1e919aa512c62282d100be00ec48841e98be21f443e486551a4a1ffa02fccd528963114168836d192a07fc1b98c7307660bd44638233147e2f1c3558fab00be0694330938b2071045609f831b19ae0d0466a86c128960db46228c9503fe09d471e81150332018c07a9043178e06947d84115a896311416881ff06e631cc1d982f50d82231c11d8a8f1e82199406680f104da2f1c7fb916321ae037c0db84f703d24214048819510a2410c08a87dc8ccb07fc3608f4105ea0f644e48ccf0f56199401f916d101201a43a2915b143f139c07c4275a89631141b68c9503fe335413a826f0d56017c04f8d3101e632dc51484f70d261b6c32a916080bf32541b98c7305ea31140ff83d919aa17144e48ccf0cca202402f8d250e89199617a85c526fa261445d833f02a22bb4332819a80bf0dcc63982f50cba195432f89c9199e1eac02f87d315da066c40486658cca33224e4c1ff07b2057419f88c311021c4c06d80f892b338f48a248598d26027c65b434199ae2a5c66a8c4506da32541e98c15046a0b341db86c50682210c86382f510b10d061a0885986e631ca1a0c3b70d8a0bd486388cf015e264465a8ee30f06332218dc13f10b2256418d86c11a0d0c6ea2586c113921f6c4e48809143e32b463289f3059e07fc4e283c510ce03340d685971912044c17a831b116222ec1a08791298e312a4e4ca1f195a17144e489f2943f371c63283cd059e27cc4d5cecb10ce33fc3658c8892b325642b489ab05be08fc51f8a1c93570eb46838b9f1322236463383cd135628760df8bf09357219c01c8c8a92b3256450e88090b8a4c4465689f3075a3b2c1e28867019a33fc64481ad0f06044c4d587e6943b171450e944b18c928761d683cd059e50fa4f9c1bf17dd272676583c510ce033467f8a1d19112566a25881705b60eb42e2836d1a9a50fa490c3e7278121666c488591a0e15a42e28c3105b2108242ccd8910b230bc1d485c512420f3c16a8d2d287d248642c8c2f18ca08d416583a9027e25344049311154607fc46382f52929216642c927d1526216245bc0930065216642c86e11b12205c35d4859911235346c48809116e2fec1d485c5284a264446c8858916f362416983ad10121714a39942491130db409f485988fa0fc41698bfa8d770bc416d91b68d570904a1a4495892a1bac35d823d0d55210e60a80b5178d20de25e87668c53057437090c88953057457c449387660ee457b413f83564cc409f443f9c7212a486641ab827e4cf40d544059cfa51e20d5c13f080a508c0d59423087e2d5457d85c50d820ee494d8b5f14fe179441a8a0d0dce511c591443fa84618a440b83ad284617143608b9f130a48bc41b8817037e2c24249928d087d20de1d68817173e264446c9423289610fc16992f68c5306fc57f451d837e2c2221fc1bf15e9101609f843f16e6)))) (q (q (ReplayFast.packedGroup 6 0x70c60a8cc1196e0794364808f1e59020617382ef05da0b1c04081d102ca0abe12c82a786da070c0d54259982a079415741d185ce0744a61820d254e187c00b848f0b0a0b0a040c2ed05ce07440fe808105de00bc1638177111200bc17782e705da0b1c93f88090ec21b9c0e18c15198231141d781e507b208d45eb86c926e1074617782ed04b207440fd82a6855f30541828cc0854f0db40d584910586023c10bc41d0db5074612c82ed05de0b9c0e8816501020b1c187836d0356070c10b425983a2020417382ef05da00bc16382a703e63f8c9a181fb02ca12441618cf5083a12e4660835f04b10a9e17682ef05ce0744040802f058e102c3e6837702f60594494830f042e05941e783ad07e2234c91782a705860abc0e9864b017a07941888c25181630c491c88ed28ce1b2c35e877d0ce621042c142af802211d417242a7879e1c7c22882a7123a240c1578c0b18621b2c11d8c2b06de30b2157c1e500221b2428342a78d9616220e8c08105de00bc16382ed05ce05dc1b681ab054e49fc0e881e31fc644cc0e18c151982311465b83af07b208d4364808f16263e0c1898f08854f00bc40482ed0ec207440fd9343143e122a0e8c2ef05da0e4c0e88217982a1b2466041d187260bb488686c91dd505de93f8177075a085a0bbcc15075e0742040c2e705da1d44614817729864af404084ec82ef05dc17689f115fa30a43ae875105de00bc205836d035649fc15387b306160abc60a8cd7196e07940478f2f0fd63cca157d10d055e079404780111e5611cca72430b8f661ae4006848f09221f4c32f83f30a721e3c0fb85350fb2198c2ae8ada854f00bc17782ed05ce1d7457e840b24fe05dc1b681ab18521d4438f82c7054e0d6c304834f2a460c2c9688c150f8232da1a7d27f0d720d3c60a8cc1188a0ebc0f282350b8a095c452898d27121f4a1a7d27f221a079400884510d7200344f88c2929ca123c24887d30cbe1e3c0fb922b0a6a1f6423d8505031e3cac78f8f2f1dee0a6c44742a7805e0bbc176875d15fa102c93f817706da06ac153830b182a32dc66781e5011e0554787430b98524434157830b03ca023c22780111e56005c23492d11e450c2e88682af03ca023c0088f2b08ba3c92172c4731e550abe4078cee85530e1c9f842a785de05dc1b681ab0922197c153843300b62b6a153c2ed0922197c37186b10d5e1f6424782ef02ee1d741b681ab0d7200342228adb0a7214cc29b87d309ca0d3c1e3809d026613f20bbc2ed13e22bf4614875d0ea21ae417382ef0e3e00bc1f58377041a102c0068177032a5394153816306160abc161841d099a197c21580f924e21b8c15483c70fb20e8a157c48f092210342ae865f07e61e3c4ec81f6854f30a41068afd29ca05ec4f887bd0fa619743c781f70a361a9c1538451083a4b440bcc01b002e05e2153c589123224744ae89030a0a2a1437b920122ce087c7b9417785de0bb41738afd185208341bb94e502ee0b0c20e897925a105de35c82ef005e0bb4173800d07d627c4248865f0dc61f64358819b12f210cc084813902ed085e886880f1916319c657865329c1074660a8c4519ae31cc64a83d9046a07420bbc3c7074502f605e8219044a3d0a05ed173042e3dfa017c02f104200bc17782aa805f114c02f802f01ea02f415382df1b121b840bd83770fa21f3c3e48f27256a0adc0bb85a10cfa1c44567869b008a0b0c32c808f0a7619247bc42a7805e114c49241a982f6254a05ec45300be05ec01780f5124a0b7c3708d89268602f4280837705be03c43ea82a7055e081c313905d0b420f1c0d482e48a0314047d3492580be05ec17888db819a254a446c81d1452220e0e6910e861f3e9c0f28c25182a17141d9830e88a72074229931106ed114e139802f05da0b9c1b68c29041a114a400c2f51625114e3ad82ed268603d40788a290dc6197c24882c329ca107620e89af15111076233847308ea3d82139c70904e50d460a786c1050f070c660414f838633520a5c6c1191100be22982df005e0d440178453029e017c0bd83770f5a0f9caa783c51d9606b4026814b265a220a017c453029e017c0bd83770f5a0f9c01787d52a9e03e41e28ecb138a06b42cc85970e06201c4c18801050e223402c841c90030e5c1b1933509ce1582376cf6f20ca11847b246dbaa5e3db2324c57d0aee33ea1a8d11906a1114e54b84528a031bb40e181e51829114e178814f88a61d7c017869d029e443a229c02f0e1220743b04351a98627b42764305988a08d46a74165980a31f461a894d18e505666608159079e1b2c0b24273903a114a017c7d50d7200bc176827304ca09bc02f89d702f60ddc00683e70f5a0ab41d18305069a4c443e885f112421ab436d865f2a9e3b2c4e281ad0e0610e40a5804d125212440c781850586113c2808f14816b026c04a8032805f1b84614875105ce1d7401780b502f6370c1bb402f805e4f1c40040b5827e1b843ae875118521d1446d86e10ea21d7409f87450eb630a407c82a9016a32d46f585a501d20e14227813527a606ca05ac0f90e8a1b844fa8afd18521f544978159016a19242eb910f01d21e8c492844f1a7e0d42492c48f092211ec32f94f10a31192607c813f0e3e146ca7285f1221e03a4a1a87c3024e54540cd84e9086211442c495410a0902d6008864903ca) (q (ReplayFast.packedGroup 6 0x335463981d7182a05dc36180af019e08c4345417783ae02046398c15029e079405282031062314466a86c3002a05dc07c8fe91fe244d40db9077093624542f68f9309d6237ca5d840c84632f1c452898d24a1083624d85d12556498494741d78102075c00a8877178e0b7c62283d9014a15a44048c73058e254c10680db2622325411582f503fe333c3a286e718960a8445888ad180e22fc6648365067d08ae1ec8c73192a0bd40ff822982ba405c389420d814a020416f8c45002a034463983b319aa0b1c07c8657011a32dc349836d192a34c417a81ff118e08bc44b8c4b0e5a0a647fa41d7814a075c2b4415987661e0c2e081590a1615bc95441778f2a03e20b8c3b3130e2a52007c41f001e4b6a040c081002a05c46028877010205920b8c2c701020f3c0b883ad014a3224361943f0b8205dc64041d1a86a0d0407c400f893a135c836800e829f02941784081874e05c40528015058e07441e7808105be1834469922f029e21dc41781bf251a2e920efc411251d02060ef83cf02e2005416386cb0101077e1638015014a05c40e883cf029e0bc441883a7125e00e4361862f03ca1b2c46a943f17ca314445085b5093603ac48a868b015e136a0e8c3cf002a080c068820d02e20b1c3658877037e1eb45f285d12572077a040c1d1010230aa0e8c0150baa0b1c0b883a707e2235445988a1014a053c36181d0829f1b2c0a7420d874e05c400a82c7079e0fc436588d31176080c16f8877037e2e945dd8be503fe0bd419f815102ba2bb45f44203814a075e00a842105e107460678a8b035d053e67f814f037e2e144318bee839f21ac0e741ab8baa18f20bfc5d509e505c60b880a5002a205c61781bf1a5105c605285691012092c0a5d27d05e102960528c730296322c1e882ed268a49fc00a82c702e21ae40bf8c810b8250fa0bfc0a5002a31cc0a58c8b24fe0bb49a281710d720f440bbc015058e50fc2e48bb110c6070c59f417184e205960df8bb082b31e0c6c940a5802a052c05282ed182a07940ac84a5151e0b9c6228cd702e2208c163827112a6004438f816506da1afc3638c9503ca07fc3218997113223b4115822908ee1e5a0b2ccd7046a0f6c1d78b1305ea059464a4171846a0ebc38f82c70d721d443ae8afd04ae44dc45286f30dea26340bf4159858e052c17682e702ee00540ac816586da09c44a94159858e052c17682e702ee029466b8c15188a08d41ed83af03ca005435c817104ae2c4c44f88a305e60db443d88b516b6056466487830bf1056624d8b5b0ba244540768ceb199e05544a98c61019e036c26d40a582960b1c17382ed075a056430688d5130e0f3c00a86cb02ca30ac0d586b929a202920d5c271125d05fe35c8afd0fc200443be8781035505960a583cf02b20b1c17382ed075a183446b889b11aa228446988a9002a1c7c25281e502ca08d412a86ff015e1ae435f86c7084605fc0eb93e505f206ae2818903104905fe101829f0cd608aa0b2c16505ce070c1b68b2c82cb052c1e78159058e1b2c17382ed075a1834469922f002a05946188c0b038630ac11d9239163230b437385af028505960a583cf02b20b1c36582e7075a183446a88a111a600540f2816502fe0794454823504aa02bc6e881ab03fe09dc6f2829c8357448c652417f8c1a23544598c671876317417a823b0632174418b92fb18c5059616386cb02960b9c1d6860d11aa261c00a86b90dfe534411a8ba506ee218c62e415985da0b1c0a582e702ee203c0e1836d170d052e40e801504e61b4c3668882817b211ca3540a5972a02060e18863163100fe05e8f312256087c86c402f8dfe235200ac015005e020401f82e905c630146128bfb185e30c402fc3b3139500fe01f8015005e0b1c02f8c7d18e6322c1d685c50296546202fc015010200fc01782c700be0b7c6c48c25186230541d980a480bf005402f803f005e0b1c1a8805f050e0ecc2e287e5130a264491788d90c1a311466a928d19ad020601f8015005e0b1c040812387fa0aaa040c24b1b121b8402f883102f60ddc040913503ca31f46398c8b268a02962e29518810344cc8968fe920be48747c3817f043e43241ab9178807f00540178809055615a200ac2e705de0bb401782c70102023407a80f3002a1a443af803f02ca09641e783ad07e2234c46b922f113608bc11881e5184a2fec61892390b8a0a6ca1f9011096a3e3a01fc69124fe05dc8d1836d075e07940d58231038622646608c45114208d4a424015810203cc07a82e705de0bb401782c7002a059412c82a702ca09641e783ad07e223544c388d3245e0ddc0cb803f181630c491c88ed04761b9c3c88123185900fea3c8158802b020417382ed1012005488c807b0ec230a495e4015858e00bc17682ef05ce05dc0408fe901e649fc8d181e500e21ecc2a383af06da06ac19b80f503a2070c5478cc1188a0f6411a86c916263fac89390d71f4600fc17c82f7014a037c338801483a302041768fe9005e0bbc93f91a303ca03cc03882c705ce05dc1b680f50ea20744834897709e206bc4a941d19fd207946f1807081030b9c17782ed005e0b1c040875f0eb607440b28259079e0eb41f888d711360abc89686910d461a5c161820d05ca25240f28bfb181607fc117847522dd0b960088f3508ea44920e8d12d24fe05dc351836d0356) (ReplayFast.packedGroup 6 0x49a232c65726863af205dc465126902de0e380b703822e742f9892f046a192ca77865d149a1afa05bc64b017602da325c65d0d7e17cc49780b7038e1b342fd94df03ca44941be81c1173a0b2487287570ebe3e4c27680710917530ca72437d8bf63f9c17380ff09e601c40b193e2816f070424581c707ba2f245e185dd0cba1afc2f9892f016e0df4a7786c509f21a2c2bc856d0586192c1fe468b979213e43628601126624d4450884905ae1a2c3a580af0d26195c161437d8cba1c140e38bc91786122c32e86bf0be624bc36c84fb29be0b0c0f28657155a3f9c1fe81b7050e41ac1be8bb68917071c0e086ff0be624bc5ce848b17911bfe0e381c117962f245e185df0cba1afc21094ef09f2348c2b686fe8e230b9ca61461d904e1bd4379861c8e0b17ec36640bb8cba1afc2f9892f05ce1dec05d81e50dd2004237fd4b307f919865ce848b8916198237bc36d176d1b6e16a86ca8db31974366c6bf0be624bca6f8ebc8d7f071c0e08ba88d7b17442d9849f029d14f609c85d3269a14f43c5951e8d631b0460746a79796239c5db45638ada158a34dc2f50f110c2e2b68d22853b0a7418542af98320abc609466b86a253ba246c55b1bfe1232331c86d11cd197618685df038207140e3865d06e20dcc0138b1115f60fa40be896100062d54a7e83511c422d7232ec1c7038a0dc432e817d12c20dcc5af8b5700060d7c1438367168919761b8953281cf0dcc4a940cb818613cc07380cb28b600ca288c19f0a2214c2143c15d050d192e16b8a3912c503860708bc88c932074a52463d8e1620743b246338d464e1a313c6a3013e4e1a306d3d5272e1a0c24745b7a7aa16dc9cb45f9a3763e2c10d917c848b427c8d3854d2379038e40c8a4281870914071849f01864a522dbc68d0acd16be24d8d208b1f27842c78860884b206421245a9901a29ba2c7ca4f13c1161620f84868aeb1f1c4e3455d88be479a29dc48f09224f544388aa4844f3a44113945f235d14de72c85370e4a1cac9064537a42a1cdc907402788a60c4c1b880268a6b094c0d64027838a151c2f9803712c2071c22380270bfe0d9c0b98b4502ba42aa013c5db038a00dc2f9830f0b76071c5aa854712c2111c5ab850b0a6a14dc5af8a07162208d41db947929561b244c2898d087e48bc452825b11ce0d9c0134537806e25840e385470be6111c40e836702e62d140ae90ba8a6b071c4b08b570786143c5ae84f906a218045888933019a24340d68113026214a4355841304a621e407480b501f114ce4068b50854f176c5ba82a706a22c72072c5d1093603a407280cb0c6600ca298c7d50be24f9a287c819102a2d72283c1c503822c0a281c80d170514061f1841489df083427744fd902a279a279c0ff01fa024c06544e9a86a0eaa0ecc30309b6076434e86d30ed113960ec84da89bb026445b445386e2114a26dc7650ece12f634b80ec891702bc23dc235059a1f8c0704453878e071c1b9835e885707145b74423903a126c69387090be2443c3d080e909d21e8c25e8422884f08d41649492884703b43b0440d8baa09c40678f98854717b415183a102850a8606882ed0b2a0a821fec1c703822f120d5c3c303550fce36183b70b6d0f1e1e3837300050d3e32385a9069d0f1e2f98373061d0dfe068828286bf07145ac431386be071c619837506250d96068859486bf0dcc1894351902a1fca1a7c09f06fd0c4e18981c5163d0c9e2798d0c86270dc40e281c716450c4635c8b62861f05f44a9430b97160b645d34305838a2d02179c80d16850b961ed8bc9171a18d45e042af926224cc917898711ce28d464741b98ada15cc6594137962203845ae40478372011c09b8aa6853f126c14f8d2127564f742ab8762854f15d42b68b7c854706e414f85ae8543034436b95030eb10a7e382849b0a1e076407684271d9d0a76165883e850f1e644738917109d09ce3d392b884bf034436b8c9f0eb109665a68b870f322dfa12bd26b024608ee37090e88463092c8db8afd29ad08ae2f2815d0f325102101c2f507a64f9426e41d785ea0f4c98f414f8ba21fba091c3bf297901ae04c819900d502967778256802b00541778122810329e43c1811f121100fe1d8823524a20794361937a802b020463980a519aa00540eb814f05be034462283d90406036c43b8bc70b9200fc35c8fd316c64fac2088cc914f21e0c08f8985131621ec917890f251a14b466b858f0a1606ec66781510f5610e201fc081058e00540528cd518e6075c0a782df188a080c06d80f310ee2f1c1ec800d29a2261491788a9251a335c3ea85f10462332401f86e705460e0494b403f810231cc00a814f040603cc0528cd503ae0b7c62280db001a21dc5e394d1130a48bc9468cd70faa17c41188cc90f0627b424d84e9007e3f4c9378a6b072500fe62f826f0db208ac47a840b0f9a00fa115c5f10882110c667804504be08aa118c0d10ba22d8c94e928f04ca144421481d0840702040a7801501a231cc0528cd504061ae424d86ab16c64fac07c8fd31ba213ac66483270b3a167c028853100fa120415a8783014232dc1d58693218206dc80a42038102053c00a8877178e0b7c62280d103ae029466a82c729a226144c6922f10924a3466b85f127561b9c3a3869312a6195c65b417796c6143c4b6414f829e03ac00a8081014a))) (q (ReplayFast.packedGroup 6 0x10a4132821c829f06840a744dba8960082188c02110ee16ec06884bf038e2e745e48bcb0c9a1bc44cb898709b60ecc53c883506222f0a26dc02110ee132e1b98ba8898f2a444cf44bf85be184a123c5c1048d02de2ed80b689771e6433143f390160fca114c3d504510d7e001835e81030ec404044a3879a221a192c3970649126640e85a48857143c965437d874e0df2211c8630845109e001842a84c30f4c213400180020982246c25f29bd0bae41582ea88cb170429544498ba21442205c5df0b250ff616f862c875716ec09f420f8c3e083a1a8c3131869009e186802681830304355431f872e280218cc59713750abe269801084af039427942558936174428880e509dd08e611c8fb904a23e7a11cd11f0c2e468211bc235149508b604f877b0202029c06383ab0336132c464844908661a7c247413985921e4a08bc1e505ae095a037c2e3270500861ba81c700de177c32e8bff04aa303c01081170846304453c898f11fa24ac161809f0c66071c03785df0042095408b84231822303c32e8bff14f2263c47e892b058617cc60b86e10d8213e425d411780de071c32e8bff1826045c60b8139013e1a8c704849103f60db460493d505ea519c205881d183104e603781c7022e305c60985df04aa303c2dc865d17fe008416184f50ae626fc3008c11126204e41b681b124e2244c60482af070a14f40ae881d0a121684a4f8554822f01bc0e38c1304aa303c32e8bff26fa261445d836d18120f5417a946702ba0d0c19f8c190f2207fc11640b789ea08da037c0b7022e189c037802104aa045c21181c70472177c32e82c309ea52ac27a8c6f03ca00440fd8fe9225a107211cc117016e01bca3c86c9131a263c47d88fd08ca189c1614117816e008403781c70cba51e4364898d11f6045c11c809f0d46124420881fb03ee17ec00884bf015e32d40f28c6e83ef027c35181f7091d08e62ef9479131622d416184f5047252ac2b98cc702720db49388c93015e33840908411195508e627a8c710bbe08de2b994aa822f01bca3c898f11fa263447d86c9016e071c32e84650586027c351848f092210440fd8117046e17ec75e4237813e16e4123811303365394221902a822f027c351849103f6123c638856d03ed02de0108255016e108c0e3806f0cba045c63a8ccb0f0651e44c588b506da048464b41178042095405b8423038e01bc36486e10cba17cc27c9479131a263c47d88fd046e119408b423798de51e44c688a5076e13e436485f303ca0b5c5fe923518821b9c6bd8a66822f12ec16140b784aa1b84010806f038e197405b813906da06c493883a5015e4d0c11b80af0d92045c63a8c9728f20f540ae82f503ca26144c69135223e40c445d88fb0fa217ec1a184bf063e449a08bc5db015e13e41a885730586027c0cd87390822150424687cd0f9e45e47c3821f243902de0e3865d016e045c11bcc7114c2334208bc1c70cba045c6378a611995045e2ed81c700de16e432e856d0a16045c63a84a328f252ac48d8984816f071c03786c904aa1b8432e80b7198e31c4668878309f2481c3e6920a816f02bc0e3806f0d920954370865d0be6176c11b8c6f19960ebca3c84f906a226142b9887b0586299c32b85f10b2a036c1638713246a02dc64842378bb6071c03785b90cba15b4285811718ea0ebc21f94aa822f0d44037c65d038e0954010806f022e108c6368cbd12961e0c4c588b502430ebc0f2831880df071c12a806f022f0db4647406f838e095465f80210cba31b41d7833705ea01bc09c81b124e20e141c480af28ce33145308cc307fa527461f406f997e057463682f507aa16ec1d785df150232f44a585630a1626144c78121022e233443d8913118a06ec51d8237047201bc24c44bb94ce0d3e2f7844128360d3a251c7bb28f1119627a85b9082624ac2c884ba884704e45e7927100ae02fc4b783ab0cfd0ff640e82e706890df61e583f083ef07dc38894e485cb0b541f8422d845a2fd2151c6a30415095604b8020848f1e0c53c92ff0a5d08769da88b701f1025e36783890ea604aca1680cf10c650d40e88097081900860e081c70cba2ea45c683af004203ac5ce8235059251fc37b41f78d460db429d416182c21f720cac76d0845030e40e82e70e16131c3d184da816f1b9c4904021816e030c0708195038e19742f9892f0d7e53bc01081c114a22e72010c19501860b9c01041958186071c05b865d0be624bc35f86cd075e537c0f2837d03822e7415183fd00e203e40578255113e48bc1b686a681c31c248348989103a223434e8c0d0ec100863bd82e710a21c3406c84ed0042128c3478d7c8187071c32e85f3125e1afc0e083af1792030c2fd8195173a0f6411a821d29de0b945e585f101c228b44c286e7118a0bd44908bb6832b030c2fd865d032a52cc23286d907f906562f9892f038e07045e4821d29de1b1406185fb016e19745e58465058615cc1fe80e10dc220c42f68ceb130a091c80c922f03ee06dc47690c90f2206543e98a2711c9119635f85f308ca24ba10ec68b0187071c0e08bc90be624bc2ef866b038e07045e485f3125e19840e381c11792197405b80c30ba21afc2f9892f09361b34a6f81e509f60b0c04f841f0b5e12242488e0118b6195432585a1043906860d086bc8db315cc161468b8bf61b62325d0cf088a) (q (ReplayFast.packedGroup 6 0x70405b805507c6002c00181c5004e037408b8b3916822bdc360882106d653ac0b986291665045e06e80b700aa0f8c0e2800b022e04e459383b310420daca75927916922c54163823528fd04e605b800b00aa037408b83e3038a2084a7592790dc20b1c09c84f90d82482a09cc171165d045e0e081c506562bd457f84f90d824df41d98985131a208442483c703d5037602a8ea7016d015605b85df0016000c0e28055084e141c5c180dd17021b0409c82e306e215ec59e8117162d04e60138b2b072a2cf206ec2ef10560bac45c837102462c5c59589a71679015605b81c50016037409c815b05c627f41b587c706e215ec37081a116862ccc22a80548343071400581a116ea29745a441a1816e048c0e2800b03422e2458e86c1022d068637081c50376297436087ed161d056e09c80dd001607141d585df004e056c59c8b4316820c4c1ee84f9251a18d44ce8b0d11fa3b2c300856d1675056e06e800b038a02dc0ad8b2716ea2dcc1d981a106d62d220adc13901ba02dc0e2800b02b608dc5c48b31163a0a9c3d2847a846f177c0e2800b07ba0ecc11b8243141a2d3c58d869b1425090e5858405164108de1b580b682e308dc58d415b8272037405b81c500160dac76580cd02b6551c08981710ac62df20b8c1c50756177c0b88e5109f2267412193b6827303740e0800b038a02dc1958b0915fe04e41b88af682734df44c2922f11ce0dac57c40dd838202dc0e2800b05de20ac1b8836b04ce0bac09188b901ba2d0c1898b33161a07fc3cc813884cf2c2457b825d94ba2be20f5d31115f106ee0e2830514ba2d3a0b8cb4f050e2dea0adcb3116420a1c59440dd81ba297459089a7161d037659889a7163902de06e800b000607142f981c712a62d541af80b716ba13e40ad83e902e22c4436286e119ba05cc5a2815d215d05c60ce800b047e03341e283fd054206b41918b3482b7002c0e281c716aa02dc5ae84f90b720d7c2f9895301ba009c5918b3507b20a841338b11075e08d436285f1173e28b40b889850dce259449083c7168902de00581c5038e2d541af85f312a603740ad82e70e1606ec58880b71aa221e20ddc00b0df20a8459a415b8016071c1af81c50be6254c06e802716462cd41ec82a116220ebc11a90f5130a231417a8e41168903760e2800b0be6071c4a98b5516be03740dd8b5d09f220c4360889300160d7c0e28ecb14b6056a0ddc0dd001607140e38b550b722d7c1af85f312a6000c17381bb0cba2c4459a83af016e1b2443c88350d461b9c3b18afd03ca12820ddc00b06be071441d8ecb02b72d141438b5681bb002c0e281c716be17cc4a9800b038a009c59a8b2307ba2d542dc835f1366177c1d982a1162243d411a86c9130a263441a887b245e231445286f50de623b417c82f701ba06ec2a6815b0a9e52ac47b843f092e07ac12e40dd846a037406f829503d6353a150c00b019a0f1476581ad16ae044c2b142578d3a1da2121c3b3038a090c2b68b7b141a2ca2121c1c506162db2114c6e12331073601b800b8382002a05dc5f101a217445b1844910d61b4407281cd27561c54190817707324452005c02101760bb4005813d80c6495a093c3a7059e4bda005c0210176101c00540ab85ea08a2005c0bb06ea0084176807f0016027c2d3877b0b2a095c351848f0886139c3b1827d04d234540a6939d02c20faa005c021017601fc1768375001604f42ee81c717822efc27a8127015a090c34e8945015610ba121ca0306da38f2093c0bb06ea00840058bc1177e13d403f80c105da0dcc5d489bf17860a8434b869d0f92090c88a8787060e150471e840f024e024c48042a1973a0db471e8bb703fe453c8af846d22c104f60e38bca80ff0bb403f400b8dae1d6424682a101a23f4c955800b027a5452095c12b03d108ae1749279072228fa0f4c0c10681068637882f525ca08ac14b88aa81770dd405d40f78a2a281205dc021034207a40318845019a219c1e281ad250a044c09581c7017603dc66583f7062103de0108063108a03344338275250a0f140d6812b0176044c1a784f90042030401980e901ee195c16382c30d8212dc9be434f8bbe252c61f8cbd130a158c277922f197e32c4946834f198902ee0108c6d18ea31bc27c85df0d82030401980e901ee195c16382c3017624aa188c36d1779095e2ca8125011507a60e38311173a0f6412b85df034253bc5e484f903d20ecc360937d130a26344c788bb109223f426d8bc5069e0b0c4958bc315da31fc0a88bb705ea16c226dc6f7078f21ec1ec82f50e26231414682990e910c4626d81e9838e0684a778bc9078e2f2c2ef8311178a07a447c8b9c83d3008416f80eb0ef60f744ea82c312562f0c64194e903d10f1e0e381a129de2f242ef8311178a0f1c5d4431197960c445ce864d132e261c1b9937d0d7d0c4627c85b900420b7c07583730d7e275430085730ef62efa132c03911aa261c4e641e981d6008416f89690dce07a415f421d85ea3fba0d0c02110ee0c440e38bc904ca008443b81a11786177c2778bbf043a0d3c5e244ef89f626fa10ec02110ee06845e18a791316243c4c2887b0f06177c2dd80d10a1615b410e85271a46104427d8bbf013e195c273848884cb008443b8257838e132a10ec5f12756248406d8713176d068606885d116c6112494780e504ae) (ReplayFast.packedGroup 6 0x763d585ef033a1f542868fdf0ac2127424f8087003a027434394f515ad05c60018055032a05643d585ef00060154005830d02e21754067819d04e2042c9478ad724c253d20b8c159000601542ea87d5064d05660018055019e056c0ac41378b76000c3008933130e071409b415b8be202ec0ca825482b3000c02a800b00321d4c08981c5022f000c08b856316b1042e947810b0a6104ae0e28a52803352340e2939310420062010c00302b1006600180210cba0f8c3ea85f117a64c4498486e70e1e1e44095819d077e00641d1877315ae0152095c0030042197452981c1025500661df8fa1049254ec00c81ac82b349ac02a412b95e62be457a80e194c61a6201bd343226606ba001c0e102560564001926b054d000e01b80e106ea000a0acc0e1006e0dd4001926b025617fc1b8825f03d612340e5801105e607941214133875e079418e4037806e04ac0708375038a140a095c0e1145600dc0958133038a20545c041339d4e0382095c37501c3038401b813308a604ac40d81708267206409980e1101217cc2b480370dbe129c1c286cf044104ce070830d0442038401b86df037217cc2b48809094e0e142608133094e0e443d589c5019a21142748438826729cc37082f1297a0562070c0e105ba00dc31d813301c20db45344133800603ac52040e3875e056a070c2dd040620641b6803708a60b745118a3d01c2097c4db8133006e114c12f82ed060a0db416e8423138a211411680e30b32165c2168425082615e4109860681c30b7401b845314da0bdc0eb85ff01c10bde16e813305ba26dc5368a23006e114c0eb830506da108c07183d9046a0b7440683af19320bd436482f6860b00dc31d82dd901249f416e42f98d9e254a16ec2dd006e114c3b6881918e10b7640c876d006e20249888c93080e0b7217bc8c5130a1ed216ecc431826099e1d982a08257206463a403784ce00dc095881506550a8616482a0854f070427e42a183ca08d41e982f516261f6c918426786ea099a143c29b0691099e01b812b0443071c0e08a44806f00dc1b882208487203458e41f781da07da110c037025607040f5420f859207fc86541f78eca1da437e8a7483d720242ff837503d607144068b0883d70bbc1b5837507c64f6c107863f070e0e941c483451cca07ac246890514061a743e792c7008907ae0e28aff15ee2be457985f715e9075e40c89b0826b1c3442880eb2a5100de01b812b0267070452c40e1891a3af201bc0e1025600da070c195101249f420381c7026604ac1b9836d0832070435f8b9d176e0bd41ec93e510fa1c4c06d80e08267101c40c812b0bfa106409986a3013e124435a81f6826704ac0e08bc30a1653bc2fe85bb0586104c0f583730d7d04ae0958135026649ac0dc4133825604d409981c5119504ce09a812b037204cc013880907c649e4a7582c7102a088418285d30766251c08981c516362cbc1b5823503ca075c5a742218b76009c40a8305044207145b942218766071458d8b2f16f608d436481e50f0602920dcc1c50a1d04ae09a812b06ea26b20adc7830d9200a2095c09706ea0dcc09a8a73026604ac94286e105e2100440c815982e2088436481e50fda43a41648c468257206409a815902b615b40dc80cd078a21140958656837329cc37082210d9217fc8fc4159903204d453985b9026620240b8815b0372142c6e385f104ce104c1218221019a0f1442281ad085a044c294890b11d2104c28585b90bb620540ac88f7188e2a8425781ff1f59099e40a8cb8848729cc0ad850b037216e420981ea846f018c06683c5108a03e4095c12b0359088640a8c16840707142d441358266080c0138135038a16a417782eb06d6048c11086a3046d088609a81c5040616a4177836b0a6605742a3817305d604cc0138123138215cc11042379c7a17fc5014221a12641ac10a8221210234c478c42039032025c09a813304060dcc351809f0922123c11b928503f617f40fb423786ea038c35a856d0915080e1b98375026a26dc21284f51362080c9428a6d08023af2101c20300c60bb492b420386ea04d44db842501c6104c28589b10ae616ec53681eb8f06217a09ac1950269074635180cf0eaa107c96d858500fa259ca0341bb8f523b1a09ac819026a1c040e28133004e20245918b351b8e101c8878b45162206863c8815d040504d640c87011012371c3848deb09320e140d8813510121e8488785ff034104d60d8809f088a1a8c2d3813520e21d820d0c547058610c4921844f002e03a4216888d0d3a068478b90ad08e242820d0c1b702ba26a47ff4133901249f40994171902a31d20adc815199504ce40489fd0a8e26b442880eb05ce1c345348207106e13b206ec1c500aa002c06e813324d60dc4529414181a20b7209cc02714a504ce02a800b0be60c3c0e38b3481bb0374415836b061a0154246825f24d6151c005812d02e6079483b81c10951037602a81cd0d9e0e243a98113061a151c0058563022e050409980dd091a002c02a8877016e1b3c1c480cf03ca03a403881d0822f071c5ab40dd819e50d404e40b7838e2c4202ac00b0006071408b842701ba2e0436080b700aa0f8c283837110422cf4a7581230dc22e4c58b411780aa02dc08b861901ba045c00581c1038a2bfc19586c1016e0b8c02a882125761b84493812c822f))))) (q (q (q (ReplayFast.packedGroup 6 0xc27f44b780062b9a258c00315bd12be0018582895b000c2c344ab80061412254c0030b0112860018588893f000c67d449d800630ea24cc0031775125e0018c688927000c650448b8006325223dc003195d11c60018cf088d7000c5bc445580063292229c0031991110e0018c5c887f000c6804431800630b2214c00317d1109e0018cce884b000c681441f80062d6a20ec003151d10660018cc0881f000c65b4409800633521f7c00318090f1e0018c7c8763000c59f43ab800632021d1c003190d0e860018c72873f000c644439b8006322a1ccc00316fd0e560018b4c871b000c5c3438380062e121b4c00316090d7e0018c0a869f000c612434b800630521a4c003185d0d060018c2a8657000c5ca432780062f1a191c00317e10c8600189f6863b000c5ee431380062ec2188c00317c90c2e0018c58860b000c5d242f78006318a179c00318c90b760018c44858b000c67b42c180062fba155c00319fd0a9e0018cac853b000c66b42878006341a136c00319f109960018c6684bb000c6184255800633b2124c003189d091e0018b471911090e0e18bc8845b08fc9eb925a84431edc7024217828e0e7c16040458fae1f64022421399322edc6478c970bca295a101c1ff02ba41e20f6c1ff2289072e1c288848177000c0b28c73178e31140e580bb182a0db452a8c948177000c6228ccf002a31cc2038cd506da325417a81ed1012080c66080bb252e3322101c003076218dc3608985131a21ec424871304da0f1a0f6c00318e6333c00a840703da330405d80d11992165408088d1023e32dc0cc856f208d07b6001836d080e335436080030f42333c64a815d0be2311400a8c7311a223a40ff9079015645140bc819701b650443bd8db3122107ae068810083bf13dc91a41cb800605945e38c73199e311466b83b106da325417a943103fe08741f781a18532231a013c5c9004d05a63218047184222f41434165800607140b2800303d607140e581a1002a077c1f481bf00060f3c40b8be917760bd40b4892f047e0374469803881bb057406e416982ba0bd440b82d90d8605a423e823311a6037643d88bb01b9077e00181c5079e072c0ef81a083d7000c0e281650006072c0d081c519ba0f3c0efc1df037e2e941698003102e0eb41f886cb11aa2f944c380bb139a2f720efc003079e205c38f81df174a2e5414e86c3046a11f41a5895e83bf0f3c317892e8397000c0e28165038a068438f856906da06fc0e541d78006302c3cc8c2c8397000c5f48bf114ba2eea0d0c003038a27cc00181c502ca000c0e581c5037e2fa4001881d080e4c4493e910f172a2eec0d08ba483a30b2c59b41cd8f9243ba0e5c1bf000607145f8880f17d22ec452e836d1775071694d81c4838f1a4c3ef412b8b92047c285812a838b06fc0e281ed038e4c945ed41c797da179499e8beb10264b7c2da86c1141a20d4a328ba2838b4c942f183cf267a07140e58bdf17c2204c16d86cb038d072e99e81cb102e203c5f941cb879e099499e8bf314ba0c420e3d0ff17b107165da8bb3175a203c1d68a0d0b8a1b045cd94651069009e08f850b14f226144c788f71096009c2e141c1837e2f9a0dcc003180a29e4615417f800644320b8c003180a1b2c6154159842e10740ac8a8908d647320acc4772a1905060018c1503ca31ca09cc0030a4212c467840c5878a2254062827e826f326463b83f7199904b60018c73192a0ecc17a802882571e0c1b44117929629e49be8cca82171e9c56740dd8e2602de976833e80ab311c02a94e9187d015661b88e71891011e1d982f507061c4a007c003001d009e2e08783095a12bc1b487b4804317043c1890d130e2aac29684ab0f69006636186b0801f0794605400b8556000e0e381c10016003c0108027003204ac00180550282197200cc1c5004e00642af832a8033006458483b30006015401385bb008e141c05b8af30d86238c41a40b7808e141c186802705c6000c02a83e101a20ef411f92bb06d60e2c50a404780322c241b581b8804f07140138af50272000c02a8493008e0cac177825f15e620ac24689a6808f000c02a8019161217741ed85bb183a1bc41f98997106a04b435c80d105d20ef4142836b0466347c57c402182b2003e01081c5000601543678389070a003c2ac80030016015443b80b702fa2cd43a981130d9e0e341c483a5070a175406781cb001e16ec5ae86c3106a1b9c075817f09364a3c07c82c5022e4b6c2148872801f008400580270216000c005805510ee04dc06e875302261754067819d001e17ec0b881c5008d05c6001805503be091a007c00b000601543a9811310ee033c2ef819d001e04dc0e681d703a20b0c0b8857f008d05c600180550d9e0e942dd860102e224ca0ebc1c516ad0736005800300aa1b3c1c687530bbe17cc28d8d2302fe111a09bc00b039616ec0e28b2316220fcc5ae400f8016072c00180550bbe03742b181cd001e0b0c2b98136839b304466584091881072e00c81c516bd002e001800a8373000c0e2825c833f0344333404796b2011c5ab4171930e503c138409d808e067c1d080e50735006604e8019000617cc005830f00a902760e380030016027400c810b838a2cd206bc5d51a1a067406887d50be2126c08592db01ad027604e801902b3000c0e6409d838e000c02a815902e2) (q (ReplayFast.packedGroup 6 0x409f932510ee254a000c0e90c161f4407485e90dca01fc00093250d6e0262078c02705d2254a074c2e9004e254c06680f10182000412980e901f103c600083c127ea2b6c00080f100fe0434a66826f16c504361e080270f1a0cd417f928902e62af491b40f1800201fc01382e901e21adc992895281e301fc01382e90586254c88081588003009c1748015284617a496f860b0dca167c0a48adb06ee0d341a98357000203c203fc02705be01fc00a94230bd24c9430586e5027e05243e88491091e49bca6180f18fa22d2c494407f86ce009c03f9325027e4b7c2cf929b0c16030416f82e91c7a03c407c80e907d604340f88000821b1f444949387030a063c0948f111e36086478740f180fe4b7c2cf859d25360f0406082df05d2032413180f112821114180407f8782030401382e911b603e4074853512a5016e0b98ed70a2a191a013c37300c601fc295805506da009a02ad2df0b321c84305402780fe018c16f8e3d264a009c3058809284614cc29582ed05d20b1c0b2810d03361f443e381132536124409b805500b610cc37882132666045c3cc81ff22f50436174806300fe4b7ca1181650b3e16740609325004e182c40485330a560bb416f82c702a205e455e8033021a1f4494d849107d610449ba80f901b601541098117025607041c092e0822f334c63886f1022d0706114812a80ab310c02a8c32822f07fc08b82f518962612095cc77199a2f2c0958a78804f01fc03194230a6614ac17682e906e6091c3058809264a0acc3e89387038a33446658bc90bc6009a03fc07f05da0b7c295853300c64c9415982e90382332c65c841328462f24623836514220db464b81ff074e0fd61b98246874f047c1d3903b207e3bfc868847920810e9e41c91511e7211d48a7436580fe0bb416f853300c64c9415982e90382332c2df8cb90826508c5e48c4719a215bc2858373048e047c294890b11760f641b68c9703fe4f620e0c373058e0bb4299807f00c6508c28b83cf048e0e9c1f888d5130e070203fc0630a660b7c17482c728460b0c992860b25be20242da83f506ca2f0c5e0807f0f06132a1b2c809264a131c4c2922f06ca202461f928d103e3312263c3b9173e0dcc4a543f5a5be182ca1182df058e06fc1e785b510124c941fa8ba1098e4a3440f8be0898f0eb426343658d2613dc36083648a6f0f3c1ec82dc8a6714cc2e580628a674b7c03141c1848e29e40e0452b81e614ac03145318b364fba295c60b013e024c3e38197087225049b18994887310e496f4517a87a018a26fc1c3037a0dc45e48b4708110b160e1813e8567137c1f682c5168e0aca26fc2c52662330a26ecbab02fa04fa25fc247023a2f9a233c2db05ae0d2a169c46706960b4c2774467859a0b6416e432b8656119c40f8b990bca20a45cb882d171a0eb440492df264a16d45c886c1141a20d4a328b8a88cf182c195444b82260fda224c2470f620eaa207c3b5114e096a1fcc37100150e2e1b8801486cb48cca6843258c3e366a184c6c3172109fe5cb86c917bd06de7fd81b721310956410800a849312744ef8350845b01340259546845317841fc40e38b82038a072c44901ca349a0fcc1311b0107b616e81ed0915078e1f4823f10ee03341e2822d1ac907760b28376838f13e411441778cb2291a0b3c05b0865050e16e848b0832114c20781ff09ee104c8a7413d858206fc204407f89ee1b040e3406386ea01fc08882ed027a018c09cc373017504be16e81ff091501fe03f811180c614bc1b9837506da04f405d81652896122c21383a1053a15a452e410391fe273c3988743243103de17986c10615018e0318167032e058c045852f0201018e29780630286030408080ff019203340748033077603dc3df819b0a2a04bc2eb895a81ef018c07f810101920304074803301ee13340fc809982b20b0a031c5ed0182027c04984dd09e2040c28a941713ca54942b28015061216dc225824903f2018c962856506ea1eac46e85690b1d018e04f80c109ba040c04984f113ca026428a81110bda159400a9417070e0c24a92844b049207e40a188f30b6e0e3c031832505020a142a081e301de175c15d877109be05dc0ee83750f5623742b49189234e413c09c91b6849305342ba41f98f922fe20f5c467058507760318509001620240ee81eb05820aac040824683d714dc39e873108ce47620eec24905a209520bbc9d1139e0bca0a1c0c103d613740a1851701260c24035414386ca14bc068814312da37440bb414383d602641b283730a5e034404b861f03ba4a3c32893bb028612fc29541dd83d602641b9861f03f2024c1b2852f01a2025c24d80c10b320e2c298893703ba02ec1de827f072e01ae0cb806a8a63030424d81eb013216641c5859706e6025c9a080eb0a570dd405d438b889615ac3428e7083d714bc0f5417781a20e2c0bb896d01a214ac26b436586ca14be1b980148a5b0eb4a1f452b9dca0dfa293c327101e0c8a288c0d10dae135a1cfc93719e6530a123c247176606fc63a9331073d09661c892d70395000e00182588a1f000c9c0450980062342283c0030ca500560018014827f000c09f45058006210a034c00300d1140e001944e89ff000c6cf44fd8006365a27dc00327e513e60018d8889eb000c65344f380062c62277c00317f513a60018b2c89b7) (ReplayFast.packedGroup 6 0x49c43180bb1cc203fa093c71f04ea0ddc08880150dc205042008126870309d438f83c10ad10df638f82750ad20d2628482db05ae512c1a5431782e613f485e42f384ea205c36186c10696106406881ca85c309d440b848a858305cc27e9094857f05cc27e9096857b018c4a942ab8e3e202413a93110ad10a9e0de832a850f1c7c280800a84eb1c7c40483f882ef05dc21942518da603b4022941e849b183c1268f9b049e3f02126c24d04a24422137c51301d9023e04782c28257123c09582c284af104c161423d9332266c45f88af045108ee361802e8267262c08e88b5026508ae47490808443065409f41f78eda00a20f3c9ef229507462cc9480823f07441b483b1023e11aa0e8c50f04de0c4a0bac1bd178902161ab8085272e05d4347868d0d124eba0bac55b1bfe074424781750585078e0428fe106c24b045b041d186ae065c0b941759bfe0d5c2288175025507060e1836d09d106de2e483050b8217142218863061506c616892e6834350540e5416784ae1392052c1e70efe1b1c0524157903a00a209ec5050831049e87487db21d9048624c81ff060903861d683b70695003e0078496815735fc0fb404782ae49b470e40298156011c186800b008e04841a483af02ce0a9c055802907060bd4186880913be0aac0de82c124d60efc2e992290566044ca3c898b116a0382090c029070604840de82c08243048440483db008d04860558047061a002a070c503062d02ae20480290381011e1238381005303840238809074a1d140558373008e2024014800b017502ae0708373002a011c1d28809005202ac5dc83e905c20af41c49304808f059c1538373048e0bd400a80e10156048415f812701b60fa41ea82bd0466011ca59842482430bcc0d08167054e0f4c1b9824705ea4f9446a946b06ea1022014c3f501c202ac0b382a7061a0bd41d9801500520aac4ab8ecb0362218c65a840906920e141c484f9015e0f2c15e81d105e500a60908029045620241ed412182420bcc088840902ce0a9c1d98349046a0b2ca3f41218f0609d40148167054e0384186801507aa09d41d982f50a0604f491888090ad208cc1f487171ac900a63c185c10766059c15382f5061a49ac28184f9005103860708167054e0dd41b98409048e00541e583ad036e15a41f583e9084a077413a83490a060b54090878303c60aaa090c2f52462048411980dd1161078e00a8863080213e411d41b782ce0a9c1b9824705ea038438d8126827b0dcc12383750812059c153827506920b541d3924906f9049e0b382a7050e04f4212840325c103860558167054e0bcc0708373002a0e941ba88310a1234e2070c1270f220bcc3738167054e0dcc12380e10341049e3f48167054e0bcc1e986e7015612c40db880906ea0dcc3e887cd0812091c00a8509075a0bd40ff8127228e45248a0914311a61df43c0936d0cda22ec11e833f0a9a1ee20dbc5f105e6059c153880307c610241d68373048e14249b68235034304441a440ab83c602ac508842481570dd420483ad03c614240b3942b26ca536417981fd054e0dcc123801505ea02ac0d081b683c70f5c0b381e30bde08843d589d283c7059c15383d503fa109420181e306ea0dcc12382e105ea09d419f8349117a261c1d341e39012109420183d702ce0dd41b987170812005417081e320560d245fb850305aa418a1ebc1fd02ce0a9c14383d7084a100c1d284ba8807059c0ae82a687af284409ec375050e15a420483ad02ce0a9c1eb813d080609d41238349074e0b964c888d905c90fae40484c087b7059c15380cd1d960f140d6844b05550f063c3897e874f51e453c82b310c60aaa1d2c3750ad10e0626f838285c310241608165037a0e0a0b3c16706d6070c20441c183860e0a0b3c36d070504de170928080df20b4037406b812601aa095c12b02ce04dc0e08f6685c71cbc85f406f87c20b8c1ff838906d60f8417180eb1cc201ba1bdd06721cd05861f79479078d032e0b080ca844f0da4279838d09b249420d3d1a90e4646aa08cc1a30232069a015c227225a00960158e85042a009208cc11906c907ce0f99343009e04021b2c1bd06250d3600082f08673091c08c84be866b427c8d38181209d0c7e1d0845313be122a180c30105ba0f6c14e430187a20f3413242ff8d2e1a7402242ed93be1262174c4e90492110a16fc6d3132603b2137c11b0755098e538826084a71b0c40583390fc900ae015914a845308a413b424382fe0d2a114c7eb0835084e54689a083e31b0c0e48305062600be1e68235005e51aa0f4c5e529d907060b3845d1eed066e0088c9b28ae3cea0b3c12b026e11cc22d8f68826f11dc23a855c82630dec206412b8dda419423c846323c5045e2a4854b2185043635a83350cbe059a07cc953004f3a041e080cd035a04c40f4802681d303cc9de85eb20d1026616184f700ff06f4121406183860432013c07f01f1000604c92df05d203a40139325027e00040798995128214c4305942300c204360de8bc080c3009c17494230b3e167409f80f301ea0bb416f81bd10122f245ce8061130a48bc946881f179501865e4868700fa20245cf937d074a2ea440f806117aa4ccc18f8a2501e30d9c1f540e981324c9401382c48133000407a80f3002a03c403fc3c1018227140d6825300fa4ef2000c02705d2))) (q (ReplayFast.packedGroup 6 0x35e00e864901ae07742cb9366840343946f98c55002218940f881eb21ce438415a90de811b024c04f8197033205ec1b98d31011a3fa400a8343079e0434101800f093a125c872902520c6432c08282010676151c00e815f08f621bc40789190d9612ba19dd0e509ea152c9f4924321c1080e08683ad04060fbc27781ff20f2450481c90cb062a451c3e687c3229645240bf854d003a10c2101c3cf067a07941a881ff046a41e4101839b101e0fc472a88d30f8e0cea101c01d04060e8a19ed0e520c6432c19e90ef0f8e1f2487890e7101e08c428390e1003a1ea4227434389160d2c16e8141041d0cb62288694863f114426d431b88a212b2179c45109550bc6228841685c7114425442e188a2128216fc45108790b3e2288436858711bc16142b78d260b0a155c46d05850a8623a82c284eb15dc161425588c60b0a118c461058507de22f82c283e3116c16141df88b20b0a0e0c4570585057623c82c281af207406b4117822e05720ddd12906f506de7538254835717b416f417188d22d92098c7f1026105961f6816482af1d347ee414f80020dfa0a1c81d037504b600083ba824f0c3411840d787d20d1200ed29b0039034e0df8312810f0e84245845310ca0c9a01fc0e100520f3c2fa8126803b52cc00e8063007d016e2e085c9062100fe01f801d00b628ac16280d712a500fe00e805b002a17bc51587ab07421db4014821900c6107c01f89fb010e114c3c18a791316263448788fb037a0c9c06b84190d820c6c16180d326a5021e9b5850d010e05ac2b0808b09ce03f201fca2b083e016c3d5831f0c2a254a00eca2b003a14dc01f810d075a04b40db84ef028650fc36181f6825b04b40a1c76d043104b602d803f075a0434515801d06da14dc33480150bde1eac3ea83f111aa261c0968143092e05840ff814f22962074224412d82e2108c0964143847607da01fca2b003a0db429b866900b6005424582dd06960e8409780e105920bd4150914b0362055a00ec05b1456050c4fd8e0f0dce00a410c850901c206ac16e834b074205041ec803f0d8608d46a783272052106400e8a7908a506ae70782190052016c0e081ab076208ec27941ab84320f3c51580e107e223544c3802900b606ac1f78161089200740f841ab945603841f888d5130e273402d823b039205c4195801d069d050e02d8a2b06ed016e3b6805a821b0b5416784ee80b70dcc94d8a2b00b604341e182f90589049e01489cd043213e43fc8470821b28ac94d80e680b74a6c1b98a2b12a61f540d58a2b25361064093929b145600a420c86c11dce0f0c10c836706e60e3c1f4834d0a1204bc716914b228a1f343fd810d00b6050a093d29b14560f0c0ce802906ce0dcc2f787ab0faa129c40381270dce077c18c93ad138a06cca598fa083bf0f0c10c8029035a321406685990b3603840ef86790585016e3d58de300b61c1a0b1c57d0585053e286808726d6058c0a74219822200a20f6c821050d069e196854b0a92427208bc11721661544908418da11e0cb42a6919082bb42a48f3854d23d9040e261813e8047040c4e781a7139e1ca439a91b08037006c01180a082b326f40ac8181031a3c5a0acd053203e061c781414b82b21244161412d87da24ba093c71f069220c2088c71f101209d42b4812d02961c7c4048275102e04b41a586c301c215a408892b505c20f54093815d07d21c5c1b98d650742050411982d71001057638f880904ea04442b4812725821f2495a874502e613f40ae41278e3e202413a856902224ad43a281ed085605cc27e812702b907b6096827505a6202438f856902221d141b980bb1b820e14a5e86cf09f21b848748817028104b6096871f1012000413a856902224ad41f487170b1904b638f8809000209d42b481110e8a04b421583730176271451f859707222012096c71f1012000413a856902224ad43a2817b02e613f4096815d82ba1d04171415da1321c9c84a412d8e3e202413a856902221f2469d41278e3e202413a856902224ad43a2817b09fa05cc284921b20f2205c09741118e3e202413a8569024e1f3c3e4867d0222130415b84a7141e14241c78777025a000440b812f228e1f6c8a2896d1fb904b638f880904ea15a408884c105e2049ca5d8509141e129c15b881705e607b2088c71f101209d42b49311102e04b40ae871f04ea049c1d08111297644b42d5834a822304441bb412d82ba09d438f856906ce0dcc09484fd102e04b4a2585092856078e0979078825b09d41b9881706ce057409394bb06961b0c16b82be824f049c38f827506fa0aac1b9842b102e04b409482e102a60574160873f2121057613a871f101215a4000814a825b09d438f88090ad21304507812f069a04b2093c2ab06fa09d438f88090ad200541bb8127102e109c2608a11025e04b68a1873f227d049e155837d024e205c2a3827506ee0b8438f83a108a605742e0878303c61064360812d022205020f1c2750b820e843c181e305c20bd400a82190d721ccc3619095069605e442e837e84330e843c185c10f6a04b44c58141116a21dc603832683c71c7c404827506ee00542b4873b235a426c0968219032e078c1128f36824f151c155827506ee1c7c404801505c20df42b483810fa61e443fe881707420f540ae83b305ea0d0c45e88c3107a2204119871301b6) (q (ReplayFast.packedGroup 6 0x7442f383471a7d01362ab80fa8087151c2a695231e2500f601e8f4b04aa462a01ec1f105423d2200fcf5905424672002c01f009a010c8708203003e3c84872804d21ce057402190e1007a418c0c393e906362464491886f10ae007c79090e521ce0574032818701222444002808927aa151419b93e902bd0136872801f1e4201c402190e1003e3c8401e906321ca061c23f90df03421342021c01f1e4200f4831806521ca061c12a854b00d20c6c877891925e20b7c33781c4807b439400f8f21031e007c080804d21be010c8738053003e3c8401e90e5058602440338dff2195014e872801f1e42013486f82c310aa4a4c1708521204a014c07f404d803e3c84872804d00e30a84008404d8086439c23f90e1039a007c79090e5031e01a2021c01f1e424394348891106c2010c877855b00d24382021c11d003f43941008205003e121424090e721c219bc026833700e2010c831808506b6432c877807505be23bc949892d05c610ec28d876b13b643b2021c0710086080400f848121c21214873866f040a00448728b77030223bc47890252526254429c82e321da146c3208a0b065a197c39a90e880e312940388201003e1204870848521ce19bc1028011010a432c03a818305bd013602190e5009a08e2038c04304564392026c04321ca08ac021817b00f24a1a021c201003e1204870848521ce19bc10290e50636064c48c401f8402439462a8df3003e3e5c04a809f01de01c402181850316418c8128107016a0ac4054813d250d010e556813e803f439410090df00860044259823d204a02bc10280fd02e243842438145003e418c5bb81850365007e1008145013e013400884b300860814083801f14be028c74a90cb00ea0b7c475927310b60bc405c851b03463b7a0b8c0af01fa080486f80110906439c0b894ad03750816008820121ca151c038809f01de3e5c11490df008612cc11e90252a7a418c2a590e109061acc27390e7219606ec3388204847b14840c582e124ca0bc2114c54700e203bc7cb8201013e4394242848121ce43842a4854b21de418ca9e8361204a432c0c581a5027e1d4c11483688473062c812422b830a418a114c6911f2e151c038801121ca19c430587c721de1524870848109ce437c0dd82048407227448841c58f92439a0d9d3fd063506a63e2812a8343147c50d926505c1064e97882ce83074c1c18f41458cea19ec87582b9219504f61a993ac823b3c8407f81010312060c812805320c5045e9988014818b07fc0478f10817f0edc0f2811d0f06213423240b1816202fc14a8291210d02fe7eb82931fb502c683c909905363f62052c04d020e01e40c980c50289011e746909e807f421484687db2111005600a8367027a00fc11a828b071602fc023801500020b1c1db80a50832122c3649479130a263445488a504c209dc08b825b01b61b9c1e180af20d206ca01fc13d071602fc0588047058e00fc17382dd079e0c2c2e09462807f011c058838b000202fc27c86e1007e170409e83b70fca26344248985122648bc2458419069a00a428d82c70a5e04fc0a981a1056e06a400e8a33053906a622381732169068628d874b0e8e282437380eb13f213b42138447086a142c2f18552807f0e2c00080bf0162011c28d803e827b00041c580bf002a0d2c052c373058901061db823507b216fc0ca83f328f2353c49c84b708f602944c29029008222a424a88c50dde04f20cac8a5131a51e209ec26105f60bf4135411b8d8601b205fc38b017e05f400a411785ba04f4a5440b387720edc19540b1802a0dcc1c580b3016103a61a0843f076e272c1f9847124d6016a05fc0e70029011e00a8373008e02fa06fc1c309e502fe10c82ef017e02c6058846a817f086417780b3802a25844a940b18386114a023c21905de0b9c07480470a36007410c8809032a17c427e8173027e070c24582dd088e07fc1154047808e203c2978116808f00541b9801504320bbc187821905ce0bbc16e800101d204bc05f8301002a0b1c297834b08321b242e080e1046a0294245841d053a107c023842702360f0c0a988c7047a0bf417d8199113e096c05780b3016206cc0d680df0f220c6206fc1530bca098c3fb80df0c39046e1a58527027a046c20740bf84320bbc00a80bf08a625841b981a9083d066645488bb045102fe10c82ef002a203c21f896106e602fc2934197901e045e0e1838c81d30d9c00a40bf83920e32049c37500d7023499e836d040601ac1b981a1038a024c04f80bf032e066430593ed10121f1c3e887cd047214fc29282b7056a0abc08b9363089e4b7c07489d700450abe63882f5055d0ad64d48a8719250abe5e29297198d08e666c8cd1048e297464b4203a53602320d0c08d032e182c3e3843882ff0abc11c81f1049902fe992808c80d702340cc85cf24520e1c92980bf27da01aa0b0c391070a0682046c36d06ea02320a0c4f508620e8c52a82f681af1504286893d1289034e3108a030c4a07ac8a99185042a43e2046c063013e02341b98fe9002a034c1a5814104020b5c534802881a70dcc046809f03320f3c1d680d702fe0fbc16a83f111aa261c0b0875301a505fe0cc809f011a0dcc06b83cf002a3fa41018a69005200e40df88d50656261c3a989cd069d035e00a8fe90432203c06b839b02fe080e0f282d50401) (ReplayFast.packedGroup 6 0x4c9400a40bf81f6000408b80550212070c086832b175202fc5e1410d837a0152084c10d0029015600a9325027e0db400a8b47027e042408780550029043e0848015027e440400a8117267a0d3403593510296339c61e4109827e043c00a860b012604243e8814b21fe10b2086c5cb0219043e00a813f013e182c083810f013e000443886590cbe04ac9ea8117002a4cf41b981dd01860e4a087c015013e182c0848bd1020d043696f8014821305e44bc81078fa2052a081c0010195015604f805481f72d1c00a40cb818606fc06540b38002045c059801525362f2c29185c681cb070c06140cb84fe0cac36283088187045c00080198032305c36186c9056502f60de81c3178502e66738525020102de0a5921701a502ae84a90910c4a424a026c04d230646544aa8f4c80e3086403880288147043416e82c906950216138813103561f5c06a407189f21b8416991b680d30db43f4802f00620724029c1bd083d00c6018832b00c6014a033c6e109f246da029c06712a500c6018849900a60d9c189405380a600a4018849900d20f9c974806900a600a4018849900e251b4182407180d2014c0148067064e0f34165894d0d960c74072831080d30c340348085060901a60338527064e0c8c1e883a905ca019c4a98527002a00c424c8a7928f20c44065831c80a7019c19382d902221c7c00a86c300a60074418812680a70c34033832702ca014a018c067064e070c1b4837300ce0c9c038801d0a4e00c401483cb06260bd4034831119e602f4182406980ce0c9c038801d0a4e0f2c36d405383860da2018c6c300ce0c9c16c811107960ea4190847d0a5a234c46a858b073a016c2e088a91142261c3f0803100a60c1411d823517fa2314251864f05fa1bac377878480a704440338327079611f4469922f00d2019c19382d90752014c6bd807180ce0c9c0e1836900ce0c9c1b9816480a704440338327064604540294069822201a2018c067064e04440ff83050d860f2c23e88d3245e0b64296858b006201a637387f50e360c8a018c1ff060a07f400a803080cf045c0348ea700d200a403388110655019e1b8831306d6126417a8067060a0f4c0d8406986d6126403882f500d101c61ba837106260c8c2f2836b0932019c18283d306d201c41d980a3065602aca768029105604844dc88bd118620f44408c6101b60a64146821d1c7a03fc07e842920f2012c4e1936081570f4c4cb8999133a20f445f8881067e0a5c63040a386d612640338a550609019e1b5849907c20e2c0518067130a264443d88bb06e20c4c17a83d5119e08cc055832306ea0da403880b718c102ae051836b09320dc418982f500ce26441ea88cf046626141c583e1003a037421440a3876601a61b8831280cf0dac24c80690656018c95d836910120dc44158821062600e4014832326fa019c18e40698abe00a410c86c3173e1f9418e805b06e20dac24c831306ea01a41b440958f921f3c34e8777028d02460d58166810b0c4c00a824b00f307cc01e4075859a094a038c153093101a60148953002a06f403381ed0645019e10c935d00a702742144039843200e41b28053037a0c42029c219037a0bb201cc11f072a11ac1fb83b0800f18c40848dcc800704fc08183990006001c40482190dae3a9c17792a10eca0e3427486e706d60dc41ca821d0761001e0018103073204fc01c836b072a239c4ce88810e26036c08b800680070dac029810300721fa409f926b022e13cc27e81730006089c014855f105613a4164909e80a7040c029806586e20ec2029c10309e608642af84e9046a00e41ee87e9073204fc9358369076a0dac1ca84fd00060bd40b44037847e0f9488b879c805f00bc01b8039805e00e42798053002a019441083e3082a06da032c4e9083e0b2c03283b1044200a410c823a80cb04fc0df817d06d1014e09f8053083e06fc1b4817d09e604fc061802905b20f3c10c80150762010c91186cb08d5014e09f80c3005200540f64039805e04fc01c838507c60be201cc13f0072208420f81bf06d20f1417c4039827e005401c802901a20a1c20f81bf06d217540e740398a221d6440e8143015649ba01bc13f0b9a5182017c05316be0e340178b1d28461472017c13f071a20cc01b8b31007200bc584403980a606fc5af402f80a62d7c16a838d027e033c26e8b43005e1ae4558403780a62d7c1e7851d00a62d7c16a824b027e0e342e680cf09ba4fec01b8b430226079400282e717121b0c40b803911aa2284459879e807b0b2401e405382060e32021c2d7007b0794002401f821e39e200bc043007a013432c828f003e0a8468e80170fa2014c0334017803e0a8468e804d0cb2010c00b803c803f013432c8043007a392403280179286005c9dd842f00d21f4400f82190eca138c14f40698fa22b12032c043007a01943e88067809a007c03392770bce44c48684067843203ec273876480cb39240268659051e014e02b86772775013602682a103d63d1a026cf4b05864602021c005007a1a043e487d10f9e007c0328f4b1eae3d540f58f47008613343b5864f0caa0a3c35c800d0d020134029821901f61d342708f530bda19cc3f5826f0df61e6c8688f0112ea146c18a896a80cb007c32a828f0d72003434082a105864604266804d00a608642f6826f21a20e7c4804053a4ee)))) (q (q (ReplayFast.packedGroup 6 0x5cc90d80b101b6318443f88751e32064407781bd0226551c018408d810a00ac1b5849c810b20ac000803f005a0dd4001806704ea1d9c015833709fe05cc04282650f321f2485c40859056000401f876700560cdc90d837502e613fc016800300ce09d40ff908080cf0dd4001882b00021d9c016802b05ee0dac27e8173243613d406280b103fe25ec03b907f20fa13c490b83710f9e07c42d683a2807f0dd40428003007e011e175805a807f1b9c042836b06e2019c015942b06ea05cc27e882b000200fc3b48afd13e23834a068141001e03cc3328799115642740908291211500fe1b5837100ce00aca158375010a05cc27e882b00021d3489687cf007e011c048808d042a41ba048c82b0dce0dac1b88375010a000c02d85d9079200ac0b987cf09fa50ac3a6803f0a0e13bc1af81d707de102c42c408d80560004364824f0926083c185408586d602141b88066810b0dc4042874d0d5a00aca158001011a2bf4371865f01210256000844d09ce03fc11680a0812331e4069408d810a07843a6882b0fa60bac01883b9073a02140f083bd0daa0dd409f80010d7200343a6882b0ef21f9c4c7884b023202bc046832f02560964aa1408d8f0e168c2f685d723b502161ba8085027e016c41580010ed21a742ec838f0aea1f3c3bb89e2810b20ac00081d900cf49ac1ba802b0002123412f805b09d20ec401e84f280b706f4018404d805613a41ca83b104ce13ca015c05b000200ac31e80670026021434e870d01d62624026810b03b50216000802b0415019e02d802b000220ac3b48765260a0e1c04a405b805600041518134809b00043b287cb019500ae534885106d651b41b6835906ce0d5c01586a3009a031c08e86b900022bf4121811f03ca02441cf93c30652109a026c02b0e9a1f3c3e886a30d2221441ab836706da08240fe836b0d72013402d827300ce0e7c0768541027e25140ac89dd054207c47b5405b81c202441e780b711aa235c4c3889b284a06e42e0846b011e0b54117404d86d6031a015c36706da0dac35c802b10120134042814b011a03bc02d80c79076254a02dc0e101220f3c05b88d5114222cc4c39425037216d42e0805b035e2a2c1d540b787e20b5406f4091883e0d2c1d084530f6a1e0c099408d805602140a5804d0e9e2024428835706da081c04680b700020f943ff8137012203f406385bd014102de1b6813f06ce0dac055c1c3004d024600080d8811b00ac3a787cd10a2082407689890215021602680011a2a184a026c02b01d60132033c36b1122254a026c851041209cc076814d00020f943a787ff0f9a085c32f854111220362015c001266d009e20f8111084d007e0008612802700ac4a98067004e023438f802b012202ac009801f0882286200fc02b00ce1c7c013808d012202ac404801307f629a471e800106ee1f4450c8085089a013429280b680271c7c04680ab101229a471e800126b6004c9b0804d013a1032009c0010d46004c220836f270e121c00f813b158102ae00084fd02e642443e887cd0f8e0b04055909b213a190433682f3120e0cb2048c06714d238f4013808d0056000406a809109fa05cc0cb81e281230674033800101ca09c42ea80910c56059a072c5ed01aa019c5348e3d004e0234015800101ca0dbc2e9850d009a27ac4f440e5805604fc013824301ca019c5348e3d011a038400081c3053a04bc16e841902a641e489f81990d924d6c44f94a9096605dc89e40d580ce29a471e8027011a00ac000815f22960ddc09780850589019e013802b0002086441880670186399c0af895301aa04c41bb40278056254c015802706ed059e24d85ed04a1057e00084fd098905760008212811b29a4051402b811a057441882190052018c000802b00ce030c9ea80971eb246748c98e3d125e07dca5f86c30912133c8db402b82ba20c410c806300020dcc015415d811a018c0008a69014638f40af890112221a8c0ae801682bf018c000837303e5013602680ad002e24040aec2a11549015ea3e916280a300040288056828f530c74a84ec828b537c0024143a8224afc3b4413daa8e54ec996413b8cbe282a094d1a723120b0c7ac4067843220c40618066824f0a840f881eb1eb5015e02b81008243127417a8350823f090c16a800503ca04761cd880f0741045e18582570885045608a81eb0556465a08ad1810c4a4612088c4530ede0e82087c81d221e1f240008e44821b208440f8508821304ec1b141038762079427940179222005c7a640fb834e063207ac401008503ce12e81e507350396245880f08f5032e3b180230051030e2338028817f477c8fa81df1f1102ce05991c51eba09548df40b381660b0c0ef91e081673d9469a8f6c80ab0edc4e54001800202cc02a811701f600560e181748003005499e801525be000407286e1002a2d1c06580bf00aa045c2cc85cb01ea03cc0618a0900c1030e02a8117018647e2079c0150e3a4d4c22080f3035103d60728015168e040a072cbe30029032e30580148187058c05e40bf802a2d1c02a811700fd02ce00a933d021202fc0008015018603d494f80cb0186005405f80f5253e03cc0848055022e070c0de80610b8a02ca061c001017e0424370805502aa151c07281c3031e030c0948f1c81cb02fc084805502aa151c00086e100aa04a407290b48213) (q (ReplayFast.packedGroup 6 0x24e2017c00302f613bc0368003005a0d2c1b5835f02a649ac1a78017005200bc12e803b939607a41bc8999117e268a017c371036d00164a9800500e100b60e18002800b033c2ea8001001e005c10c91af005209c4947919d24c21ca48dc4003801e005c10c8029000200b4002841f0076000c27982d9005e1fa441891b9235e1ca48ce4003800a04fc43b80028077001409f800310ee1b9c002802d083e0eb4001813f019e005c10c802909e61b0c01788350b82083423540058006025c031802d001e005c014800109f21b8406191a9056e027c1b98f51044a087c002914506da2fda016c00324d60dd409f400380060db4001836b12a50096395883480070094016802f00061fa4009402d805a00c400b8219005200041ba8373002605941f483a10916109c04382f5007603d4497403b87aa005c10c8029000208fc06e89850c6e53447ce84190d721de4068814f00ba222a016c3750271009600e801306ea005c00e801300620864000813f005e0e541dc85c909f600b427983bd01a2009401d883524721ae44cb828504662a0c032403b802e00a437386f10c3613a2016c5c9077204fc00b821900521b0c03a883511c613a2012c5c9077200bc00b801d0026086401480250d7220d437386f1276213a2012c13f01a2007400983bd0002067c0e5821107fe536450c400f801e0dac012402b86ce512c009400f805a003c341801704321f44815802b00760d9c3e493d50026159ca2580c302bd00ee0159121001d00ae007868320561f440168017043200041bb8359005600eca8e94c30a1226947ac80fb213e469c0c38398805700b4007837706b21a0c81587d1002e086400080c3225a001484f91a7048a040c0c3802b066a3d6426493c2807700ec016800f002e3f941fe8952807700b41bb800f040e04b411f86830d42011403382ac805b0db4012c00f00e6355401f400f801e009401683710549003e0078025005a0a9407c8063001d00b600b802d00761f44005403b86e200b600782bd002e00041e280cd10ee247a015c0170052000421880430745003e3e880251f0a000401d8005002e08643e4802b005a0dd43e7836b06e2057c01c800f01ae26d40f3403b805a0dd4015801700520b5c036402b802e00b493586e109f200947c2821900561f448bc8215226900ae00b8219000200aa016c025005a01ac4a9402d804a00b413885d5019e005c32a83250dba1a94357848509a900b600080170186086427c86e100571f448db40258056009400b821900021f443e790fd0bf2014c01e93c50dc200ec0168279035a01340188f0d034a3bd2029c8710d6a49bc51b804786e2039a01ec0470002005c10c87d10f9e17e401290fd005600a42a0802d05b60b440268f871ef63d8c27c803d0a3e4aec229404d843645bc8aa818f034100b600b821900023d648d39189005a0682023c7d10056009432d8017043200a400080ad0d4a04a433e8681008e1c9405f402b8056009600b821900021f440124047802e08643e886a922f100f600b80f6805b063c0c490fd208d00ae000810101a2356200bc001002e00b4015803d11b6040201fc00101fd00f6031802c805700b4023815d007a00fc0268031037e00ac00b8052809b00f401f802b005a005c404804d1d96009a026c02d007a097c01f82c5005700b400b802b00ed00fe01f802b06da1ecc026874f223201e4042816d127d021601f87b3005a00040428397072209041b1816b12e2022c8794085807e1ecc1b68001005a0a1414080ef1462485a03cc02d002e019e1e28952809b00b400080470fa2032c3d7814c808f00fc18387a7008e01343bb87cd0f4e0c1c3bb80010f9e1d9a026c067009901de11b80ba80cf005c01f8273005a00f412f880906da013e055813e808f005c01f802d008e1f340858599138a0af2023c02d000200fc139802b00c6188c01e825f141618aca8e8047009a270c05080c9009e0a0c3a680d2809b00b4031802b0c56547401f87a7060e18c4311803d00020134064860905520964084404d805a00ac315951d007e0c1c3188623007a00040a1804d019a058408480a510a5013601680170579011e0168063002e00fc139803d00ee01f438193bd036a0af201fc02d002e101c009403d802e00f2016c017005a00f60878367002500b6087801700260db400b802b0146000401e802d000a070c081403d802e00ac00082dd069601e41d0402d83f63fa4896814a802f3a9c1b8882b000200fc1ba87650ece019c042804706ea20ac000803f0eca1d9c03380850d3a0bfc015801709de0d440f281bd0062176493583df0dc60c2c09086af01c60cc422140179056000401f87670d3a07d41ba876500ce0214016808f00560134164803d028e25dc00b80a1045a0d92026c82b000200fc3b383d906ea1d940338085005a023c026869104ba0fbc1d982a70bb20f7c1af81ff05ea26e445e88c1118620f444d8881045e0a34630408580560004274813f0dae12f427983030592040c0a2404d80ce20ac000803f0ece1d941ba802b02a20dac90d808509d204fc1ca86d703de12f42798303059201340f3408582a60dc4015800106d6127424b81bd00620bac091803d06bd019e01f806706ea000c0aa8085011a0dac23d408d9056000401f802d06ea000c047808d00ce09d43b3802b06d6) (ReplayFast.packedGroup 6 0xb4264903c805b062c006401d803a453c1618f3a803b07ac1508f388023004401f401ba0a20aac82a401181260004a7988728013036c00080390012457c07f893700a6024c66d80110002465411191f6801300e406d80470a8600fc049801b22d6336c88e804919b644740e9868f00fa07542ad905701425474859804b051604140048fc88037002c06d8039007e024c006807d12f600b401e84c90f921f44029801b207e00bc027816f06ce0072023c03901b600048a8804701fd014e6ff87c90fa2013a023c0890002460c0498047239a336c30840478126000443992af0096184a01cc00b0002009c03680570126014c8a88fe50d0601ec95788730d4a36cc023804b13fe135c25c817f0071014e029806d0126000402b8027001632748ac8fe50d0601ec95788730d4a36cc023804b13fe135c25c824d0071014e03680930002015c013800b238a457c7f2868300f64abc43980530d4a36cc023804b09a627fc26b84b9007319146074031800201642a19182805b00c401c4019803200b403086c100fd005601e8014803f461439891d2803b0ce45048a488027007c370802d003a017c012800700260094038806f00c6024c02a406f80821f142b2806e802700744eb805f004a001c03886e1005a548c0098055827e018405e80550132018202fc07100be009a038c05125a1017e0ab800280ab095c0b191c4804f009c02a405780be015a036c0b3024e02cc0368f5f193a3d9a037c00112f6155c07f40218042001200cc1c3003101b605981f712aa4702018c7cb0061019e3a1873d2419009e0338625004d019e03381f103d6470a033c067238d01ae0f5862523a212d47de40679a6a478a013c05504620aac8df401381260014009802700ce34fc9c380698fa2005a033c107002d01962ca80a701fd018e00080b90295017e02f81f103d645fa02fd18b1a6a460202ec24717920204665405b8002034a02cc115233d015e8c69195193a460a02ac055238a470414491cc80ab01548f081c123ed015664e854323cd014e0088c9d2209000e9918002809f180c001404da536000a023c06f00050116302800280874a440014041a7da000a01ecb47000500eea268002807349dc0014037a662000a018cc6b000500be5628002805b508c001402b932a000a014c9410005009e9a88002804b17a400140218b96000a00fc829000500764168002802f182c00140138b9a000a007d325000500360019325027d002e99e8002800f1b940014005a5be000e00b80050016004c1de800d07c20dac001819d019a49ac00395468007016c001400d8016004c0068005000605ec00b8219037a0dac0188ecb05d10036009800b000605ec00b800f24d6003400f801704320272007c013003a00140018017043200a4007803106d63b2c01083b3004a272c23d89df087d009600180170432124c4ef84708043004c00e801706d6000c0058029092e0f1c1cd81530075004e002800302f6254c43b82c500260014001817b002e00a44a98877003a002c14e83a10832017c16e4013800a000c0bd8953078a03340d689c50b3a0674765801d00260ff402c8036803f000c0e1800b000a000c0bd8017043206f4018819d078a033476586cf035a009c089836b004a007c010824907c2001e0038774804b002c001801704320e8c27a89df093d008600e840b0016000c00b82190052007c2858025251a3e044cb84970042124a012c01d0016000c00b82190ede0e6a00fc01d0016000c00b8219087e0eac9ae8454803b002c002800302f6005c10c801f06d601a400e83c505f23b2c027401f800a0004408800302f60ddc005c02506ce0dc400b800b0a12007c0094025800a011c51b83710016000c0bd8017000220c400e810d06ce13f40b990930386111a00fc01d000605ec00b82192622057a007c1bd0005002e1b8802b000b000c0bd80170052001435c84f904e2046a002c00300160014067805a800b007c002400d86d600e2005c00d004a0dc4002800f002e00a400086e100461c64006802507c2002c1b580eb000605ec3e386e901fe03f47308e5d01520364017802d062e17b451885a3012a13aa017c01700021b8402b81c6805b000c0bd8017005200043a182bf234228c4312400b802e000420a800a804b005c370802d001e08640148001083220c414e80e10b8a46dc012921c801b0014007801700021c6c21086e101950016017802d000605ec00b8029007a0b4c16e86c3001a0014021804112a5010e01680170052000c00e85f107b21b0c070817b043200043708419057e2e7c49086e7205101062f8802d003a109c3ea8003002e08642ea80cf04e2126c0ad85b310d204440fc8518800b005c01482d3000605ec0008831000900f6001805b005e005c000926b09f21b841b5803d008218e41324041802e08641859479130a48bc43d8003093a054c2e283b702f6003c0148001106a101463088ed0dce0bdc06d87911bc6185408b82e91302461c39591d0807b00041b5801724d61b8427c802f043200a416691b7104200f424986bb04d900f6000801724d613e410c86e1005200bc16691b710420dac01e805508f500f6000801724d613e410c86e1005200bc16691b710420dac001817b032a054c84b935b007a258402080e8807b005c01482cd046a000c0bd813d015e))) (q (ReplayFast.packedGroup 4 0x36007800300d2275c370827b001231e4002859f0b3a00040928fd50025000e0048003004a011401b800f000e01a463c8011027e01fc00a8019017a15c40064013804a011401b8011001e04fc003800100261882001c04d001e0024012800700a210cc00b84810052000c0759332802f01440078009004a001c2198659000203fc4b984e700460044007813f004a011401b807e802700542b880bc80230dd400080930012165407f801700ca01a40958333010600cc01e837306da1f1c0088bf903b90046049806902960dcc9378009000203fc095808306da183400b8595004200f468a880906ea002c0cd89110726238439e805c80130094004400d8002468403391f8801300240008007007602e2004c0690012002c000814b004e004400681eb0c4a400c07784e7002e010c00f801300d60aca006c0110296024c006802700fa062c278801a8023009c0a58009001600040089195201647dc07784e7002e010c8fd80130e560072008c14b0012002c018801101de005c021802c8023404c2a1900080130044004402d8026019c00e4011802201a4013807d0126485a004c00903fa01a402d401d89720aca008c0db007d002606d800900220074049800d005a07ac31281f122a64534264818b207500b600e8093229e0aac69a916122ae) (q (ReplayFast.packedGroup 2 0x3c401a4013801201a40008c79090e003407e86b300250046004806918f2121c0a58001001a03f43598003258a004a006c00f004a000c37080c1001201a40a580b5013631e44eb80050b3e16740228041009a001c0008125002203bc13e826900560d540068149002a0aec75a835d129d00561c783e529f1) (ReplayFast.packedGroup 1 0x2c0128007000a000c000805121c50006034800f00061b840608009000a167c0268037000204940a5809b001a184c0088a170026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40938 : (runProg 6 (evenMask 217) (s40938,get4 s40938 0) p40938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h62 h72 h79 h80 h84 h92 h103 h104 h108 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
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
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s40938 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3259,(R Z7130 u108 108),(R u1 Z3 1)⟩,⟨(R u20 Z942 20),Z4175,(R Z7806 u104 104),(R u20 Z942 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5434,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2456,(R Z6374 u108 108),Z2456,Z2456⟩⟩,⟨⟨(R u65 Z126 65),Z3465,(R Z7325 u108 108),(R u65 Z126 65)⟩,⟨Z1143,Z4517,Z1143,Z1143⟩,⟨Z1848,Z5633,Z1848,Z1848⟩,⟨(R u113 Z2604 113),Z6558,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),Z3690,Z7529,(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨(R u93 Z1286 93),Z4914,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5846,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2817,Z6752,Z2817,Z2817⟩⟩,⟨⟨Z569,Z3866,(R Z7644 u104 104),Z569⟩,⟨(R u29 Z1477 29),Z5043,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2263 u60 60),Z6116,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u62 Z2964 62),Z6873,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u124 Z3297 124),(R Z7181 u108 108),(R u65 Z24 65)⟩,⟨(R u20 Z1001 20),Z4350,Z7844,(R u20 Z1001 20)⟩,⟨Z1750,Z5469,Z1750,Z1750⟩,⟨(R u113 Z2507 113),(R Z6418 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3528,(R Z7354 u104 104),(R Z191 u84 84)⟩,⟨Z1171,Z4556,Z1171,Z1171⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5675,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2668 124),(R (R Z6604 u104 104) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z479,Z3730,(R Z7548 u108 108),Z479⟩,⟨(R u92 Z1336 92),Z4967,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2151,Z5990,Z2151,Z2151⟩,⟨Z2841,Z6794,Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4050,(R Z7668 u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),Z5106,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2318 109),Z6160,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3025,Z6953,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3325,Z7221,(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),Z4422,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1796 103),Z5535,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2524 49),Z6454,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3577,Z7385,(R u72 Z276 72)⟩,⟨Z1198,Z4608,Z1198,Z1198⟩,⟨Z1948,Z5720,Z1948,Z1948⟩,⟨(R u62 Z2748 62),(R Z6642 u108 108),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z503,Z3771,(R Z7571 u108 108),Z503⟩,⟨(R Z1382 u28 28),Z4987,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2186 u108 108),Z6024,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2858,Z6813,Z2858,Z2858⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4094,(R Z7734 u108 108),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u93 Z1531 93),Z5139,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6214,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u124 Z3080 124),Z7004,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨Z88,Z3382,Z7307,Z88⟩,⟨Z1122,Z4470,Z1122,Z1122⟩,⟨Z1826,Z5571,Z1826,Z1826⟩,⟨(R u113 Z2555 113),Z6486,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3635,Z7503,(R (R Z323 u8 8) u39 39)⟩,⟨Z1231,Z4694,Z1231,Z1231⟩,⟨(R u103 Z2016 103),Z5760,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2784 u126 126),Z6680,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z541,Z3823,(R Z7606 u104 104),Z541⟩,⟨Z1406,Z5012,Z1406,Z1406⟩,⟨(R Z2236 u108 108),(R Z6070 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z2887 u104 104),Z6842,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4146,(R (R Z7769 u104 104) u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),Z5164,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2394 45),Z6276,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u62 (R Z3180 u61 61) 62),Z7085,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3264,Z7139,(R u1 Z7 1)⟩,⟨Z980,Z4318,(R Z7810 u104 104),Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5443,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6382,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R u65 Z130 65),Z3475,Z7329,(R u65 Z130 65)⟩,⟨Z1147,Z4527,Z1147,Z1147⟩,⟨(R (R Z1866 u104 104) u108 108),Z5643,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2614 113),Z6568,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3696,Z7534,(R u65 Z440 65)⟩,⟨(R u93 Z1299 93),Z4920,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2083,Z5954,Z2083,Z2083⟩,⟨(R u103 Z2821 103),Z6759,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 Z576 16),Z3875,Z7651,(R u16 Z576 16)⟩,⟨(R u93 Z1486 93),Z5053,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2268 u60 60),Z6130,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z2976 124),Z6880,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z3307 124),Z7206,(R u65 Z28 65)⟩,⟨(R (R u20 Z1010 20) u28 28),Z4356,(R (R u20 Z1010 20) u28 28),(R (R u20 Z1010 20) u28 28)⟩,⟨Z1756,Z5488,Z1756,Z1756⟩,⟨(R u113 Z2511 113),Z6426,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3536,Z7364,(R u65 Z226 65)⟩,⟨Z1177,Z4571,Z1177,Z1177⟩,⟨Z1928,Z5694,Z1928,Z1928⟩,⟨(R u49 Z2682 49),(R Z6612 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z485,Z3737,Z7553,Z485⟩,⟨(R u92 Z1345 92),Z4972,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2158,(R Z5998 u104 104),Z2158,Z2158⟩,⟨Z2846,(R Z6799 u108 108),Z2846,Z2846⟩⟩,⟨⟨Z714,Z4063,Z7673,Z714⟩,⟨(R u29 Z1502 29),Z5116,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),Z6184,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3030 124),Z6958,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3335,Z7232,(R u1 Z45 1)⟩,⟨Z1091,Z4434,Z1091,Z1091⟩,⟨Z1800,Z5541,Z1800,Z1800⟩,⟨(R u49 Z2528 49),(R Z6462 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3593,Z7391,(R u72 Z285 72)⟩,⟨(R u20 Z1202 20),Z4652,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1957,Z5733,Z1957,Z1957⟩,⟨(R u62 Z2754 62),Z6656,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z508,Z3793,Z7576,Z508⟩,⟨Z1386,Z4993,Z1386,Z1386⟩,⟨Z2197,Z6034,Z2197,Z2197⟩,⟨Z2864,Z6820,Z2864,Z2864⟩⟩,⟨⟨(R u16 Z789 16),Z4101,(R Z7743 u104 104),(R u16 Z789 16)⟩,⟨Z1553,Z5144,Z1553,Z1553⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6232,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R Z7016 u108 108),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3413,(R Z7312 u104 104),(R u1 Z92 1)⟩,⟨Z1131,Z4487,Z1131,Z1131⟩,⟨Z1830,Z5593,Z1830,Z1830⟩,⟨Z2575,Z6534,Z2575,Z2575⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3642,Z7507,(R u103 (R u72 Z333 72) 103)⟩,⟨(R u72 Z1241 72),Z4706,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5773,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2789,Z6688,Z2789,Z2789⟩⟩,⟨⟨Z548,Z3830,(R Z7611 u104 104),Z548⟩,⟨(R u92 Z1445 92),Z5017,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R Z2240 u108 108),Z6078,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z2892 u104 104),Z6850,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u20 Z897 20),Z4154,(R Z7777 u108 108),(R u20 Z897 20)⟩,⟨(R u93 Z1594 93),Z5178,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6286,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3211,Z7089,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3272,(R Z7151 u104 104),(R u1 Z15 1)⟩,⟨(R Z986 u84 84),Z4327,(R Z7821 u108 108),(R Z986 u84 84)⟩,⟨Z1712,Z5457,Z1712,Z1712⟩,⟨(R u49 Z2491 49),Z6398,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z163 u8 8),Z3503,(R Z7335 u104 104),(R Z163 u8 8)⟩,⟨Z1154,Z4534,Z1154,Z1154⟩,⟨(R (R Z1870 u104 104) u108 108),Z5656,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2628,Z6578,Z2628,Z2628⟩⟩,⟨⟨Z455,Z3715,(R Z7540 u104 104),Z455⟩,⟨Z1316,Z4955,Z1316,Z1316⟩,⟨(R u109 Z2116 109),Z5962,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2828,Z6766,Z2828,Z2828⟩⟩,⟨⟨(R Z589 u28 28),Z3879,Z7658,(R Z589 u28 28)⟩,⟨(R u93 Z1490 93),Z5093,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),(R Z6140 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2999,Z6903,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3314 u126 126),Z7210,(R u65 Z32 65)⟩,⟨(R (R u20 Z1015 20) u28 28),Z4374,(R (R u20 Z1015 20) u28 28),(R (R u20 Z1015 20) u28 28)⟩,⟨Z1762,Z5502,Z1762,Z1762⟩,⟨(R u113 Z2515 113),Z6434,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z257,Z3563,(R Z7376 u104 104),Z257⟩,⟨Z1183,Z4593,Z1183,Z1183⟩,⟨Z1936,Z5708,Z1936,Z1936⟩,⟨(R u113 Z2714 113),(R Z6624 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z491,Z3758,Z7558,Z491⟩,⟨Z1350,Z4978,Z1350,Z1350⟩,⟨Z2170,Z6006,Z2170,Z2170⟩,⟨Z2850,Z6803,Z2850,Z2850⟩⟩,⟨⟨(R Z720 u80 80),Z4075,Z7678,(R Z720 u80 80)⟩,⟨(R u29 Z1506 29),Z5122,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z6196,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3034 124),Z6966,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3352,(R Z7249 u104 104),(R u65 Z65 65)⟩,⟨Z1111,Z4447,Z1111,Z1111⟩,⟨Z1818,Z5547,Z1818,Z1818⟩,⟨(R u49 Z2532 49),Z6470,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3613,(R Z7493 u104 104),(R u72 Z289 72)⟩,⟨(R u20 Z1208 20),Z4658,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1970,Z5739,Z1970,Z1970⟩,⟨Z2770,Z6664,Z2770,Z2770⟩⟩,⟨⟨Z512,Z3799,(R Z7590 u108 108),Z512⟩,⟨(R u92 Z1391 92),Z5001,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2209,Z6050,Z2209,Z2209⟩,⟨Z2870,Z6824,Z2870,Z2870⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4106,Z7754,(R u16 (R Z803 u8 8) 16)⟩,⟨(R u29 Z1557 29),Z5151,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2360 109),Z6254,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7030,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3427,Z7316,(R u1 Z102 1)⟩,⟨Z1135,Z4495,Z1135,Z1135⟩,⟨Z1834,Z5602,Z1834,Z1834⟩,⟨(R u49 Z2579 49),(R Z6542 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z382 72),Z3649,Z7511,(R u72 Z382 72)⟩,⟨(R Z1249 u84 84),Z4719,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5797,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2796,Z6708,Z2796,Z2796⟩⟩,⟨⟨(R Z560 u79 79),Z3849,Z7618,(R Z560 u79 79)⟩,⟨(R u124 (R u92 Z1452 92) 124),Z5024,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨Z2246,Z6086,Z2246,Z2246⟩,⟨(R u113 Z2933 113),(R Z6859 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z926,Z4164,Z7789,Z926⟩,⟨(R Z1628 u28 28),Z5186,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6352,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3233 u61 61),Z7094,(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u62 Z3280 62),Z7166,(R u65 Z20 65)⟩,⟨(R u20 Z993 20),Z4343,Z7833,(R u20 Z993 20)⟩,⟨Z1735,Z5463,Z1735,Z1735⟩,⟨(R u49 Z2497 49),Z6410,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3509,Z7339,(R u72 Z178 72)⟩,⟨Z1164,Z4539,Z1164,Z1164⟩,⟨(R Z1894 u39 39),Z5662,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2660,Z6588,Z2660,Z2660⟩⟩,⟨⟨Z471,Z3725,(R Z7544 u104 104),Z471⟩,⟨(R Z1329 u28 28),Z4961,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2133,Z5978,Z2133,Z2133⟩,⟨(R u103 Z2832 103),(R Z6772 u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u92 Z605 92),Z3883,(R Z7662 u104 104),(R u92 Z605 92)⟩,⟨(R u93 Z1494 93),Z5101,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),Z6148,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3018,Z6949,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,Z7215,(R u1 Z37 1)⟩,⟨(R u29 Z1051 29),Z4403,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1787 u39 39),Z5526,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2519 113),Z6442,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3570,(R Z7381 u108 108),(R Z269 u8 8)⟩,⟨Z1193,Z4602,Z1193,Z1193⟩,⟨Z1943,Z5713,Z1943,Z1943⟩,⟨Z2734,(R Z6634 u108 108),Z2734,Z2734⟩⟩,⟨⟨Z498,Z3763,Z7565,Z498⟩,⟨Z1375,Z4982,Z1375,Z1375⟩,⟨Z2182,Z6014,Z2182,Z2182⟩,⟨Z2854,Z6808,Z2854,Z2854⟩⟩,⟨⟨(R u15 Z741 15),Z4080,Z7684,(R u15 Z741 15)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5128,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2331 45),(R Z6206 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3043,(R Z6975 u108 108),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3372,(R Z7277 u108 108),(R u65 Z69 65)⟩,⟨Z1118,Z4454,Z1118,Z1118⟩,⟨Z1822,Z5554,Z1822,Z1822⟩,⟨(R u113 Z2551 113),Z6478,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z298,Z3619,Z7498,Z298⟩,⟨Z1216,Z4675,Z1216,Z1216⟩,⟨(R Z1974 u104 104),Z5749,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2779,Z6672,Z2779,Z2779⟩⟩,⟨⟨(R u15 Z524 15),Z3816,(R Z7598 u108 108),(R u15 Z524 15)⟩,⟨(R u92 Z1395 92),Z5006,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2230,Z6062,Z2230,Z2230⟩,⟨Z2877,Z6828,Z2877,Z2877⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4130,Z7759,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5158,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2382,(R Z6264 u104 104),Z2382,Z2382⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7056,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3458,Z7320,(R u65 Z116 65)⟩,⟨Z1139,Z4513,Z1139,Z1139⟩,⟨Z1838,Z5612,Z1838,Z1838⟩,⟨(R u49 Z2590 49),Z6550,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3671,Z7525,(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R u29 Z1261 29),Z4909,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2044,Z5810,Z2044,Z2044⟩,⟨(R Z2810 u39 39),Z6747,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z564 u79 79),Z3855,Z7626,(R Z564 u79 79)⟩,⟨(R u29 Z1469 29),Z5037,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2253,Z6094,Z2253,Z2253⟩,⟨Z2946,(R Z6864 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R Z933 u84 84),Z4170,(R (R Z7798 u104 104) u108 108),(R Z933 u84 84)⟩,⟨(R u92 Z1643 92),Z5422,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2452,Z6364,Z2452,Z2452⟩,⟨Z3242,(R Z7110 u104 104),Z3242,Z3242⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3260,Z7131,(R u1 Z4 1)⟩,⟨(R u20 Z943 20),Z4186,(R Z7807 u104 104),(R u20 Z943 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5437,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6376 u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z127 65),Z3470,Z7326,(R u65 Z127 65)⟩,⟨Z1144,Z4518,Z1144,Z1144⟩,⟨Z1854,Z5634,Z1854,Z1854⟩,⟨(R u113 Z2605 113),Z6560,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z406,Z3691,(R Z7531 u104 104),Z406⟩,⟨(R u93 Z1287 93),Z4915,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5853,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2818,(R Z6756 u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u16 Z570 16),Z3868,(R Z7645 u108 108),(R u16 Z570 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5046,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R Z2265 u60 60),Z6120,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u62 Z2965 62),Z6875,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3298,Z7202,(R u65 Z25 65)⟩,⟨(R u20 Z1002 20),Z4351,Z7846,(R u20 Z1002 20)⟩,⟨Z1751,Z5474,Z1751,Z1751⟩,⟨(R u113 Z2508 113),(R Z6420 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3530,Z7356,Z194⟩,⟨Z1172,Z4566,Z1172,Z1172⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5679,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z2671 124),(R Z6606 u104 104),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z480,Z3732,(R Z7550 u108 108),Z480⟩,⟨Z1341,Z4968,Z1341,Z1341⟩,⟨Z2152,Z5992,Z2152,Z2152⟩,⟨Z2843,Z6796,Z2843,Z2843⟩⟩,⟨⟨Z671,Z4051,(R Z7669 u108 108),Z671⟩,⟨(R u93 Z1499 93),Z5109,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),Z6170,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3026 124),Z6954,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3326,Z7222,(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),Z4423,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1797 103),Z5536,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2525 49),Z6456,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3578,Z7386,(R u72 Z277 72)⟩,⟨Z1199,Z4619,Z1199,Z1199⟩,⟨Z1949,Z5721,Z1949,Z1949⟩,⟨(R u62 Z2749 62),(R Z6644 u108 108),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z504,Z3773,Z7572,Z504⟩,⟨(R Z1383 u28 28),Z4990,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2187,Z6026,Z2187,Z2187⟩,⟨Z2859,Z6815,Z2859,Z2859⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4095,Z7735,(R u16 (R u15 Z783 15) 16)⟩,⟨(R u93 Z1532 93),Z5141,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),Z6218,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 (R u92 Z3082 92) 124),(R (R Z7009 u104 104) u108 108),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3384,Z7308,(R u1 Z89 1)⟩,⟨Z1124,Z4471,Z1124,Z1124⟩,⟨Z1827,Z5572,Z1827,Z1827⟩,⟨(R u113 Z2556 113),Z6488,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3637,(R Z7504 u104 104),(R u72 Z329 72)⟩,⟨(R u72 Z1235 72),Z4695,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u103 Z2020 103),Z5768,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2785 u126 126),Z6682,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z542,Z3826,(R Z7607 u104 104),Z542⟩,⟨Z1412,Z5014,Z1412,Z1412⟩,⟨(R Z2237 u108 108),(R Z6072 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z2889 u104 104),Z6847,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z883,Z4147,(R Z7770 u104 104),Z883⟩,⟨(R u93 Z1583 93),Z5172,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6278,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z7086,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u62 Z3266 62),(R (R Z7145 u104 104) u108 108),(R u1 Z10 1)⟩,⟨(R Z983 u84 84),Z4319,(R Z7811 u104 104),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5449,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z6384,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩⟩,⟨⟨Z139,Z3495,Z7330,Z139⟩,⟨Z1148,Z4530,Z1148,Z1148⟩,⟨(R Z1867 u104 104),Z5646,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2615 113),(R Z6572 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3707,Z7535,(R u65 Z441 65)⟩,⟨Z1304,Z4952,Z1304,Z1304⟩,⟨(R u45 Z2084 45),Z5956,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2822,Z6761,Z2822,Z2822⟩⟩,⟨⟨(R u16 Z578 16),Z3876,(R Z7652 u104 104),(R u16 Z578 16)⟩,⟨(R u93 Z1487 93),Z5088,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2297 45),Z6132,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z2986 124),Z6882,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3308 124),(R Z7207 u104 104),(R u65 Z29 65)⟩,⟨(R (R u20 Z1011 20) u28 28),Z4366,(R (R u20 Z1011 20) u28 28),(R (R u20 Z1011 20) u28 28)⟩,⟨Z1759,Z5489,Z1759,Z1759⟩,⟨(R u113 Z2512 113),Z6428,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3538,(R (R Z7370 u104 104) u108 108),(R u65 Z232 65)⟩,⟨Z1179,Z4572,Z1179,Z1179⟩,⟨Z1930,Z5697,Z1930,Z1930⟩,⟨(R Z2705 u61 61),(R Z6616 u104 104),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z486,Z3738,Z7554,Z486⟩,⟨(R u92 Z1347 92),Z4973,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2159,(R Z6000 u104 104),Z2159,Z2159⟩,⟨Z2847,Z6800,Z2847,Z2847⟩⟩,⟨⟨Z715,Z4066,Z7674,Z715⟩,⟨(R u29 Z1503 29),Z5117,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2323 109),Z6186,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3031 124),Z6959,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3337,Z7235,(R u65 Z62 65)⟩,⟨Z1095,Z4435,Z1095,Z1095⟩,⟨(R u103 Z1808 103),Z5542,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2529 49),(R Z6464 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3594,Z7489,(R u72 Z286 72)⟩,⟨Z1203,Z4654,Z1203,Z1203⟩,⟨Z1967,Z5734,Z1967,Z1967⟩,⟨Z2757,Z6658,Z2757,Z2757⟩⟩,⟨⟨Z509,Z3794,Z7577,Z509⟩,⟨(R u92 Z1388 92),Z4996,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2198,Z6038,Z2198,Z2198⟩,⟨Z2866,(R Z6821 u104 104),Z2866,Z2866⟩⟩,⟨⟨(R u16 Z790 16),Z4102,(R Z7747 u104 104),(R u16 Z790 16)⟩,⟨(R u29 Z1554 29),Z5147,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),Z6238,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3089 124),(R Z7017 u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3417,(R Z7313 u108 108),(R u1 Z99 1)⟩,⟨Z1132,Z4490,Z1132,Z1132⟩,⟨Z1831,Z5598,Z1831,Z1831⟩,⟨(R u49 Z2576 49),Z6536,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3644,Z7508,(R u103 (R u72 Z336 72) 103)⟩,⟨Z1242,Z4707,Z1242,Z1242⟩,⟨(R (R u103 Z2025 103) u104 104),Z5774,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2791,Z6690,Z2791,Z2791⟩⟩,⟨⟨Z554,Z3843,(R Z7612 u108 108),Z554⟩,⟨(R u124 (R u92 Z1446 92) 124),Z5020,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨Z2241,Z6080,Z2241,Z2241⟩,⟨(R u49 Z2895 49),Z6855,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z900,Z4155,(R Z7781 u108 108),Z900⟩,⟨(R Z1604 u79 79),Z5179,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 Z2411 109),Z6290,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3216,Z7090,Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3273,(R Z7152 u108 108),(R u1 Z16 1)⟩,⟨Z988,Z4331,(R Z7822 u108 108),Z988⟩,⟨Z1723,Z5458,Z1723,Z1723⟩,⟨(R u49 Z2492 49),Z6400,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u72 Z172 72),Z3505,(R Z7336 u108 108),(R u72 Z172 72)⟩,⟨Z1155,Z4535,Z1155,Z1155⟩,⟨Z1871,Z5657,Z1871,Z1871⟩,⟨(R u20 Z2647 20),Z6580,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z459,Z3716,(R Z7541 u104 104),Z459⟩,⟨Z1317,Z4956,Z1317,Z1317⟩,⟨(R u109 Z2121 109),Z5966,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2829 103),Z6767,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z593,Z3880,Z7659,Z593⟩,⟨(R u93 Z1491 93),Z5096,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2306 45),(R Z6142 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3011,Z6918,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,Z7212,(R u65 Z34 65)⟩,⟨Z1042,Z4378,Z1042,Z1042⟩,⟨Z1763,Z5510,Z1763,Z1763⟩,⟨(R u113 Z2516 113),Z6436,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z266,Z3564,(R Z7377 u108 108),Z266⟩,⟨Z1184,Z4594,Z1184,Z1184⟩,⟨Z1937,Z5710,Z1937,Z1937⟩,⟨(R u113 Z2719 113),(R Z6628 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z492,Z3759,Z7559,Z492⟩,⟨Z1353,Z4979,Z1353,Z1353⟩,⟨Z2171,Z6008,Z2171,Z2171⟩,⟨Z2851,Z6804,Z2851,Z2851⟩⟩,⟨⟨(R Z721 u80 80),Z4077,Z7679,(R Z721 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5123,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2328 109),Z6198,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3035 124),Z6970,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3353,(R (R Z7265 u104 104) u108 108),(R u65 Z66 65)⟩,⟨Z1114,Z4450,Z1114,Z1114⟩,⟨Z1819,Z5550,Z1819,Z1819⟩,⟨Z2548,Z6472,Z2548,Z2548⟩⟩,⟨⟨Z290,Z3614,(R Z7494 u108 108),Z290⟩,⟨Z1210,Z4659,Z1210,Z1210⟩,⟨(R Z1971 u104 104),Z5742,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2772,Z6666,Z2772,Z2772⟩⟩,⟨⟨(R u15 Z518 15),Z3801,Z7591,(R u15 Z518 15)⟩,⟨(R u92 Z1392 92),Z5002,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2211,Z6052,Z2211,Z2211⟩,⟨Z2871,Z6825,Z2871,Z2871⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4107,Z7755,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),Z5152,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2362 109),Z6256,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7039,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3430,Z7317,(R u1 Z103 1)⟩,⟨Z1136,Z4496,Z1136,Z1136⟩,⟨Z1835,Z5603,Z1835,Z1835⟩,⟨(R u49 Z2586 49),(R Z6544 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z385 72),Z3651,Z7522,(R u72 Z385 72)⟩,⟨Z1254,Z4906,Z1254,Z1254⟩,⟨(R u103 Z2029 103),Z5798,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2802,Z6712,Z2802,Z2802⟩⟩,⟨⟨(R Z561 u79 79),Z3850,Z7620,(R Z561 u79 79)⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5025,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨Z2247,Z6088,Z2247,Z2247⟩,⟨(R u113 Z2934 113),(R Z6861 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z930 u84 84),Z4165,Z7790,(R Z930 u84 84)⟩,⟨(R u92 Z1637 92),Z5189,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2435,Z6354,Z2435,Z2435⟩,⟨(R Z3234 u61 61),Z7095,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3284,Z7174,(R u65 Z21 65)⟩,⟨(R u20 Z995 20),Z4345,Z7835,(R u20 Z995 20)⟩,⟨Z1736,Z5464,Z1736,Z1736⟩,⟨(R u49 Z2498 49),Z6412,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3512,Z7340,(R u72 Z180 72)⟩,⟨Z1167,Z4550,Z1167,Z1167⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5666,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u124 Z2662 124),Z6592,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z472,Z3726,(R Z7545 u104 104),Z472⟩,⟨(R Z1330 u28 28),Z4962,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2136,Z5980,Z2136,Z2136⟩,⟨(R u103 Z2833 103),Z6773,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3884,(R Z7663 u104 104),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1495 93),Z5102,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),Z6150,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3020 u60 60),Z6950,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3321,Z7217,(R u1 Z38 1)⟩,⟨(R u29 Z1056 29),Z4404,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1788 u39 39),Z5527,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2521 113),Z6444,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3572,(R Z7382 u108 108),(R Z270 u8 8)⟩,⟨Z1195,Z4603,Z1195,Z1195⟩,⟨Z1945,Z5716,Z1945,Z1945⟩,⟨Z2737,(R Z6636 u108 108),Z2737,Z2737⟩⟩,⟨⟨Z500,Z3765,Z7566,Z500⟩,⟨Z1376,Z4984,Z1376,Z1376⟩,⟨(R Z2183 u108 108),Z6018,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2855,(R Z6810 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4083,Z7686,(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1527 93),Z5133,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6208 u108 108),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3044,(R Z6994 u108 108),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3373,Z7284,(R u65 Z70 65)⟩,⟨Z1119,Z4455,Z1119,Z1119⟩,⟨Z1823,Z5555,Z1823,Z1823⟩,⟨(R u113 Z2552 113),Z6480,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z3620,Z7499,Z300⟩,⟨(R u20 Z1219 20),Z4676,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1975,Z5754,Z1975,Z1975⟩,⟨(R Z2781 u126 126),Z6674,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u15 Z530 15),Z3817,Z7600,(R u15 Z530 15)⟩,⟨(R u92 Z1396 92),Z5007,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨Z2232,Z6064,Z2232,Z2232⟩,⟨Z2879,Z6839,Z2879,Z2879⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4134,Z7761,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),Z5159,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2383 45),(R Z6266 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u62 Z3169 62),Z7064,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3460,Z7322,(R u65 Z117 65)⟩,⟨Z1140,Z4514,Z1140,Z1140⟩,⟨Z1841,Z5618,Z1841,Z1841⟩,⟨(R u49 Z2591 49),Z6552,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3675,Z7526,(R (R u72 Z402 72) u104 104)⟩,⟨(R u29 Z1266 29),Z4910,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2047,Z5838,Z2047,Z2047⟩,⟨(R Z2813 u39 39),Z6748,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z565,Z3856,Z7628,Z565⟩,⟨(R u29 Z1470 29),Z5038,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2255,Z6102,Z2255,Z2255⟩,⟨(R u62 Z2952 62),(R Z6868 u108 108),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z934,Z4171,(R (R Z7799 u104 104) u108 108),Z934⟩,⟨(R u92 Z1645 92),Z5426,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u16 Z2453 16),Z6366,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3246,Z7114,Z3246,Z3246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3261,(R Z7137 u104 104),(R u1 Z5 1)⟩,⟨Z962,Z4187,(R Z7808 u104 104),Z962⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5438,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z6378,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z128 65),Z3471,Z7327,(R u65 Z128 65)⟩,⟨Z1145,Z4519,Z1145,Z1145⟩,⟨Z1860,Z5637,Z1860,Z1860⟩,⟨(R u113 Z2612 113),Z6562,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3692,(R Z7532 u108 108),(R u1 Z408 1)⟩,⟨(R u93 Z1292 93),Z4916,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5856,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u103 Z2819 103),(R Z6757 u108 108),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u16 Z572 16),Z3873,Z7646,(R u16 Z572 16)⟩,⟨(R u93 Z1484 93),Z5047,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2266 u60 60),Z6122,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z2970 u60 60),Z6876,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3299,Z7203,(R u65 Z26 65)⟩,⟨(R u20 Z1005 20),Z4352,Z7848,(R u20 Z1005 20)⟩,⟨Z1752,Z5476,Z1752,Z1752⟩,⟨(R u113 Z2509 113),(R Z6422 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3531,(R Z7362 u104 104),(R u1 Z195 1)⟩,⟨Z1173,Z4568,Z1173,Z1173⟩,⟨Z1924,Z5688,Z1924,Z1924⟩,⟨(R Z2677 u84 84),(R Z6608 u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z481,Z3733,(R Z7551 u108 108),Z481⟩,⟨Z1342,Z4969,Z1342,Z1342⟩,⟨Z2156,Z5994,Z2156,Z2156⟩,⟨Z2844,Z6797,Z2844,Z2844⟩⟩,⟨⟨(R u16 Z682 16),Z4052,(R Z7671 u108 108),(R u16 Z682 16)⟩,⟨Z1500,Z5110,Z1500,Z1500⟩,⟨(R u109 Z2320 109),Z6178,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3028 124),Z6955,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3327,Z7224,(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),Z4426,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1798 103),Z5537,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2526 49),Z6458,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z281,Z3589,Z7387,Z281⟩,⟨Z1200,Z4649,Z1200,Z1200⟩,⟨Z1950,Z5724,Z1950,Z1950⟩,⟨Z2750,(R Z6652 u108 108),Z2750,Z2750⟩⟩,⟨⟨Z506,Z3774,Z7573,Z506⟩,⟨(R Z1384 u28 28),Z4991,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2188 u108 108),Z6028,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2860,Z6817,Z2860,Z2860⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4096,(R (R Z7741 u104 104) u108 108),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u93 Z1534 93),Z5142,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6222,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u124 Z3083 124),(R Z7010 u104 104),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3385,Z7310,(R u1 Z90 1)⟩,⟨Z1125,Z4478,Z1125,Z1125⟩,⟨Z1828,Z5577,Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z6490,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3639,(R Z7505 u108 108),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1236,Z4696,Z1236,Z1236⟩,⟨(R u103 Z2021 103),Z5769,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2786 u126 126),Z6684,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z546,Z3827,(R Z7608 u104 104),Z546⟩,⟨(R u92 Z1442 92),Z5015,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R Z2238 u108 108),(R Z6074 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2890 u104 104),(R Z6848 u104 104),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u20 Z894 20),Z4150,(R Z7771 u104 104),(R u20 Z894 20)⟩,⟨(R u93 Z1590 93),Z5173,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6282,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R u62 (R Z3182 u61 61) 62),(R Z7087 u104 104),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u62 Z3267 62),(R Z7146 u104 104),(R u1 Z12 1)⟩,⟨(R Z984 u84 84),Z4322,(R Z7818 u108 108),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5454,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z6386,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩⟩,⟨⟨Z141,Z3496,Z7331,Z141⟩,⟨Z1151,Z4531,Z1151,Z1151⟩,⟨(R Z1868 u108 108),Z5653,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2616 113),(R Z6574 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3708,Z7537,(R u65 Z446 65)⟩,⟨Z1307,Z4953,Z1307,Z1307⟩,⟨(R u109 Z2110 109),Z5958,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2823 103),Z6763,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z580,Z3877,(R Z7653 u108 108),Z580⟩,⟨(R u93 Z1488 93),Z5091,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2299 45),Z6136,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2988 124),Z6887,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3309 124),(R Z7208 u108 108),(R u65 Z30 65)⟩,⟨(R (R u20 Z1013 20) u28 28),Z4367,(R (R u20 Z1013 20) u28 28),(R (R u20 Z1013 20) u28 28)⟩,⟨Z1760,Z5494,Z1760,Z1760⟩,⟨(R u113 Z2513 113),Z6430,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z244,Z3539,(R Z7371 u104 104),Z244⟩,⟨Z1180,Z4576,Z1180,Z1180⟩,⟨Z1931,Z5698,Z1931,Z1931⟩,⟨(R u113 Z2708 113),(R Z6618 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z488,Z3739,Z7555,Z488⟩,⟨(R u92 Z1348 92),Z4974,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2161,(R Z6002 u108 108),Z2161,Z2161⟩,⟨Z2848,Z6801,Z2848,Z2848⟩⟩,⟨⟨(R Z718 u80 80),Z4070,Z7675,(R Z718 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5118,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2324 109),Z6188,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3032 124),Z6961,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3339,Z7236,(R u65 Z63 65)⟩,⟨Z1107,Z4442,Z1107,Z1107⟩,⟨(R u103 Z1809 103),Z5544,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2530 49),(R Z6466 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3595,Z7491,(R u72 Z287 72)⟩,⟨Z1205,Z4655,Z1205,Z1205⟩,⟨Z1968,Z5737,Z1968,Z1968⟩,⟨Z2763,Z6660,Z2763,Z2763⟩⟩,⟨⟨Z510,Z3795,Z7588,Z510⟩,⟨(R u92 Z1389 92),Z4997,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2199,Z6046,Z2199,Z2199⟩,⟨Z2867,(R Z6822 u108 108),Z2867,Z2867⟩⟩,⟨⟨(R u16 Z793 16),Z4103,(R Z7748 u108 108),(R u16 Z793 16)⟩,⟨(R u29 Z1555 29),Z5148,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z6242,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7026,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3420,Z7314,(R u1 Z100 1)⟩,⟨Z1133,Z4492,Z1133,Z1133⟩,⟨Z1832,Z5599,Z1832,Z1832⟩,⟨(R u49 Z2577 49),(R Z6538 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3645,Z7509,(R u103 Z345 103)⟩,⟨(R u72 Z1243 72),Z4708,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5779,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2792,Z6692,Z2792,Z2792⟩⟩,⟨⟨Z558,Z3847,(R Z7613 u108 108),Z558⟩,⟨(R u124 (R u92 Z1449 92) 124),Z5022,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨Z2243,Z6082,Z2243,Z2243⟩,⟨(R u49 Z2908 49),(R (R Z6856 u104 104) u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z901,Z4156,Z7785,Z901⟩,⟨Z1606,Z5182,Z1606,Z1606⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6292,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3228,Z7091,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u62 Z3278 62),Z7160,(R u1 Z18 1)⟩,⟨(R u20 Z990 20),Z4334,(R Z7823 u108 108),(R u20 Z990 20)⟩,⟨Z1733,Z5459,Z1733,Z1733⟩,⟨(R u49 Z2495 49),Z6402,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3506,Z7337,(R u72 Z174 72)⟩,⟨Z1158,Z4536,Z1158,Z1158⟩,⟨(R u45 Z1879 45),Z5658,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2649 u60 60),Z6582,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z465,Z3718,(R Z7542 u104 104),Z465⟩,⟨Z1327,Z4957,Z1327,Z1327⟩,⟨(R u109 Z2122 109),Z5974,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2830 103),Z6770,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u92 Z594 92),Z3881,(R (R Z7660 u104 104) u108 108),(R u92 Z594 92)⟩,⟨(R u93 Z1492 93),Z5097,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6144 u108 108),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3012,Z6946,Z3012,Z3012⟩⟩⟩,⟨⟨⟨Z35,Z3318,Z7213,Z35⟩,⟨(R u29 Z1044 29),Z4396,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1765,Z5516,Z1765,Z1765⟩,⟨(R u113 Z2517 113),Z6438,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z267,Z3566,(R Z7378 u108 108),Z267⟩,⟨Z1187,Z4595,Z1187,Z1187⟩,⟨Z1940,Z5711,Z1940,Z1940⟩,⟨(R u113 Z2720 113),(R Z6630 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z496,Z3761,Z7560,Z496⟩,⟨Z1358,Z4980,Z1358,Z1358⟩,⟨Z2179,Z6010,Z2179,Z2179⟩,⟨Z2852,Z6805,Z2852,Z2852⟩⟩,⟨⟨Z722,Z4078,Z7680,Z722⟩,⟨(R u29 Z1508 29),Z5126,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,(R Z6202 u104 104),Z2329,Z2329⟩,⟨Z3038,Z6973,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3355,(R Z7266 u104 104),(R u65 Z67 65)⟩,⟨Z1116,Z4451,Z1116,Z1116⟩,⟨Z1820,Z5552,Z1820,Z1820⟩,⟨(R u113 Z2549 113),Z6474,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z291,Z3615,Z7495,Z291⟩,⟨(R u20 Z1212 20),Z4671,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z1972 u104 104),Z5743,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2773,Z6668,Z2773,Z2773⟩⟩,⟨⟨(R u15 Z519 15),Z3811,Z7596,(R u15 Z519 15)⟩,⟨(R u92 Z1393 92),Z5003,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2212,Z6054,Z2212,Z2212⟩,⟨Z2873,Z6826,Z2873,Z2873⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4118,Z7757,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5153,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2364 109),Z6258,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7054,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3434,Z7318,(R u1 Z104 1)⟩,⟨Z1137,Z4498,Z1137,Z1137⟩,⟨Z1836,Z5604,Z1836,Z1836⟩,⟨(R u49 Z2587 49),Z6546,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z391 72),Z3660,(R Z7523 u104 104),(R u72 Z391 72)⟩,⟨(R u29 Z1255 29),Z4907,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2041,Z5801,Z2041,Z2041⟩,⟨Z2805,Z6730,Z2805,Z2805⟩⟩,⟨⟨Z562,Z3852,Z7622,Z562⟩,⟨(R u124 (R u92 Z1458 92) 124),Z5028,(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨Z2249,Z6090,Z2249,Z2249⟩,⟨(R u113 Z2939 113),(R Z6862 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z931 u84 84),Z4168,Z7793,(R Z931 u84 84)⟩,⟨(R u92 Z1639 92),Z5420,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u16 Z2442 16),Z6356,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨(R Z3235 u61 61),(R Z7099 u104 104),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3295 124),Z7176,(R u65 Z22 65)⟩,⟨(R u20 Z996 20),Z4346,Z7836,(R u20 Z996 20)⟩,⟨Z1737,Z5467,Z1737,Z1737⟩,⟨(R u49 Z2505 49),Z6414,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z182,Z3515,Z7341,Z182⟩,⟨Z1169,Z4551,Z1169,Z1169⟩,⟨(R u109 Z1905 109),Z5667,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2665 124),Z6596,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z475,Z3727,(R Z7546 u108 108),Z475⟩,⟨(R Z1333 u28 28),Z4965,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2138,Z5982,Z2138,Z2138⟩,⟨Z2835,Z6774,Z2835,Z2835⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3885,(R Z7666 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),Z5104,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2316 109),Z6152,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3021 u60 60),(R Z6951 u104 104),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3323,(R Z7219 u104 104),(R u1 Z39 1)⟩,⟨(R u29 Z1057 29),Z4406,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1789,Z5532,Z1789,Z1789⟩,⟨Z2522,Z6446,Z2522,Z2522⟩⟩,⟨⟨(R Z273 u8 8),Z3574,Z7383,(R Z273 u8 8)⟩,⟨Z1196,Z4604,Z1196,Z1196⟩,⟨Z1946,Z5718,Z1946,Z1946⟩,⟨(R u62 Z2742 62),(R Z6638 u108 108),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z501,Z3767,Z7568,Z501⟩,⟨Z1380,Z4985,Z1380,Z1380⟩,⟨(R Z2184 u108 108),Z6020,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2856,(R Z6811 u108 108),Z2856,Z2856⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4087,Z7687,(R u16 (R u15 Z778 15) 16)⟩,⟨(R u93 Z1528 93),Z5134,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2333 45),Z6210,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3051,Z6995,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3375,Z7285,(R u65 Z71 65)⟩,⟨Z1120,Z4466,Z1120,Z1120⟩,⟨Z1824,Z5567,Z1824,Z1824⟩,⟨(R u113 Z2553 113),Z6482,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3632,Z7500,(R u15 Z314 15)⟩,⟨Z1229,Z4692,Z1229,Z1229⟩,⟨(R Z1976 u104 104),Z5756,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2782 u126 126),Z6676,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u15 Z531 15),Z3818,Z7604,(R u15 Z531 15)⟩,⟨Z1400,Z5008,Z1400,Z1400⟩,⟨Z2233,Z6066,Z2233,Z2233⟩,⟨Z2881,(R Z6840 u104 104),Z2881,Z2881⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4138,Z7762,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5160,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u45 Z2385 45),Z6270,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u62 Z3176 62),Z7082,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3462,Z7323,(R u65 Z118 65)⟩,⟨Z1141,Z4515,Z1141,Z1141⟩,⟨Z1843,Z5620,Z1843,Z1843⟩,⟨(R u113 Z2602 113),Z6554,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z3677,Z7527,(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u29 Z1267 29),Z4911,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2051 u39 39),Z5839,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2815,Z6750,Z2815,Z2815⟩⟩,⟨⟨(R u16 Z566 16),Z3857,Z7631,(R u16 Z566 16)⟩,⟨(R u29 Z1473 29),Z5041,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2257,Z6106,Z2257,Z2257⟩,⟨(R u62 Z2953 62),Z6869,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z936,Z4172,(R Z7803 u104 104),Z936⟩,⟨(R u92 Z1650 92),Z5427,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u16 Z2454 16),Z6368,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3255,Z7117,Z3255,Z3255⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3263,(R Z7138 u108 108),(R u1 Z6 1)⟩,⟨Z979,Z4314,(R Z7809 u104 104),Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5439,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6380,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z129 65),Z3473,Z7328,(R u65 Z129 65)⟩,⟨Z1146,Z4526,Z1146,Z1146⟩,⟨(R (R Z1865 u104 104) u108 108),Z5638,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2613 113),Z6564,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3694,Z7533,(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),Z4917,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2056 u8 8),Z5865,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2820,Z6758,Z2820,Z2820⟩⟩,⟨⟨Z574,Z3874,Z7647,Z574⟩,⟨(R u93 Z1485 93),Z5050,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2267 u60 60),Z6124,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z2975 124),Z6877,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3300,Z7205,(R u65 Z27 65)⟩,⟨(R u20 Z1008 20),Z4354,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1755,Z5477,Z1755,Z1755⟩,⟨(R u113 Z2510 113),(R Z6424 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3533,(R Z7363 u108 108),(R u65 Z221 65)⟩,⟨Z1175,Z4570,Z1175,Z1175⟩,⟨Z1925,Z5693,Z1925,Z1925⟩,⟨Z2681,(R Z6610 u104 104),Z2681,Z2681⟩⟩,⟨⟨Z483,Z3735,Z7552,Z483⟩,⟨(R u92 Z1344 92),Z4970,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2157,Z5996,Z2157,Z2157⟩,⟨Z2845,(R Z6798 u104 104),Z2845,Z2845⟩⟩,⟨⟨(R Z696 u13 13),Z4062,(R Z7672 u108 108),(R Z696 u13 13)⟩,⟨(R u29 Z1501 29),Z5111,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),Z6182,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3029 124),Z6956,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,(R Z7231 u108 108),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),Z4427,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1799,Z5538,Z1799,Z1799⟩,⟨(R u49 Z2527 49),Z6460,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3591,Z7390,(R u72 Z284 72)⟩,⟨Z1201,Z4651,Z1201,Z1201⟩,⟨Z1956,Z5732,Z1956,Z1956⟩,⟨(R u62 Z2752 62),Z6654,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z507,Z3780,Z7575,Z507⟩,⟨(R Z1385 u28 28),Z4992,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2189,Z6032,Z2189,Z2189⟩,⟨Z2862,Z6819,Z2862,Z2862⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4099,(R Z7742 u104 104),(R u16 (R u15 Z787 15) 16)⟩,⟨(R Z1552 u126 126),Z5143,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2338 45),Z6226,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 (R u92 Z3085 92) 124),(R Z7011 u104 104),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3412,Z7311,(R u1 Z91 1)⟩,⟨Z1128,Z4486,Z1128,Z1128⟩,⟨Z1829,Z5580,Z1829,Z1829⟩,⟨(R u113 Z2558 113),Z6492,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3641,Z7506,(R u72 Z332 72)⟩,⟨(R u72 Z1237 72),Z4705,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u103 Z2022 103),Z5770,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2787,Z6686,Z2787,Z2787⟩⟩,⟨⟨Z547,Z3829,(R Z7610 u104 104),Z547⟩,⟨(R u124 (R u92 Z1443 92) 124),Z5016,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R Z2239 u108 108),(R Z6076 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z2891 u104 104),(R Z6849 u108 108),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u20 Z896 20),Z4152,(R Z7776 u108 108),(R u20 Z896 20)⟩,⟨(R u93 Z1592 93),Z5174,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2409 109),Z6284,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7088 u108 108),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u62 Z3268 62),(R Z7148 u104 104),(R u1 Z14 1)⟩,⟨(R Z985 u84 84),Z4326,(R Z7819 u108 108),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5455,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),Z6394,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u20 Z161 20),Z3498,Z7334,(R u20 Z161 20)⟩,⟨Z1152,Z4533,Z1152,Z1152⟩,⟨(R (R Z1869 u104 104) u108 108),Z5654,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2617 113),(R Z6576 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3710,(R (R Z7539 u104 104) u108 108),(R u65 Z447 65)⟩,⟨Z1315,Z4954,Z1315,Z1315⟩,⟨(R u109 Z2115 109),Z5960,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2827 103),Z6765,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 Z583 16),Z3878,Z7655,(R u16 Z583 16)⟩,⟨(R u93 Z1489 93),Z5092,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2302 45),(R Z6138 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2997 u126 126),Z6900,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3310,Z7209,(R u65 Z31 65)⟩,⟨(R (R u20 Z1014 20) u28 28),Z4370,(R (R u20 Z1014 20) u28 28),(R (R u20 Z1014 20) u28 28)⟩,⟨Z1761,Z5499,Z1761,Z1761⟩,⟨(R u113 Z2514 113),Z6432,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3540,(R Z7372 u104 104),Z247⟩,⟨Z1181,Z4587,Z1181,Z1181⟩,⟨Z1934,Z5701,Z1934,Z1934⟩,⟨(R u113 Z2713 113),(R Z6620 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z489,Z3756,Z7556,Z489⟩,⟨(R u92 Z1349 92),Z4975,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2162,(R Z6004 u108 108),Z2162,Z2162⟩,⟨Z2849,Z6802,Z2849,Z2849⟩⟩,⟨⟨(R Z719 u80 80),Z4074,Z7677,(R Z719 u80 80)⟩,⟨(R u29 Z1505 29),Z5121,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z6194,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3033 124),(R Z6963 u104 104),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3351,Z7237,(R u65 Z64 65)⟩,⟨Z1108,Z4446,Z1108,Z1108⟩,⟨Z1815,Z5546,Z1815,Z1815⟩,⟨(R u49 Z2531 49),(R Z6468 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3596,Z7492,(R u72 Z288 72)⟩,⟨(R u20 Z1206 20),Z4656,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1969,Z5738,Z1969,Z1969⟩,⟨Z2764,Z6662,Z2764,Z2764⟩⟩,⟨⟨Z511,Z3797,(R Z7589 u104 104),Z511⟩,⟨(R u92 Z1390 92),Z4998,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2205,Z6048,Z2205,Z2205⟩,⟨Z2868,Z6823,Z2868,Z2868⟩⟩,⟨⟨(R u16 Z796 16),Z4104,(R Z7749 u108 108),(R u16 Z796 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5150,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2359 109),Z6246,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7029,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3422,Z7315,(R u1 Z101 1)⟩,⟨Z1134,Z4494,Z1134,Z1134⟩,⟨Z1833,Z5601,Z1833,Z1833⟩,⟨(R u49 Z2578 49),(R Z6540 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3647,Z7510,(R u72 Z380 72)⟩,⟨(R u72 Z1247 72),Z4718,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5782,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2794,Z6694,Z2794,Z2794⟩⟩,⟨⟨(R Z559 u79 79),Z3848,(R Z7617 u108 108),(R Z559 u79 79)⟩,⟨(R u92 Z1451 92),Z5023,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨Z2244,Z6084,Z2244,Z2244⟩,⟨(R u113 Z2927 113),(R Z6857 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z908,Z4162,Z7786,Z908⟩,⟨(R u16 Z1626 16),Z5183,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 Z2420 109),Z6350,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3229,Z7093,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u62 Z3279 62),Z7165,(R u65 Z19 65)⟩,⟨(R u20 Z992 20),Z4336,(R Z7825 u108 108),(R u20 Z992 20)⟩,⟨Z1734,Z5460,Z1734,Z1734⟩,⟨(R u49 Z2496 49),Z6404,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z176,Z3508,Z7338,Z176⟩,⟨Z1160,Z4538,Z1160,Z1160⟩,⟨(R u45 Z1880 45),Z5659,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u124 Z2659 124),Z6584,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z469,Z3722,(R Z7543 u104 104),Z469⟩,⟨(R Z1328 u28 28),Z4960,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2128 109),Z5976,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2831,(R Z6771 u104 104),Z2831,Z2831⟩⟩,⟨⟨(R u92 Z599 92),Z3882,(R Z7661 u104 104),(R u92 Z599 92)⟩,⟨(R u93 Z1493 93),Z5098,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),Z6146,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3017,Z6947,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3319,Z7214,(R u1 Z36 1)⟩,⟨(R u29 Z1050 29),Z4402,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1786 u39 39),Z5521,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2518 113),Z6440,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3569,(R Z7380 u108 108),(R Z268 u8 8)⟩,⟨Z1192,Z4599,Z1192,Z1192⟩,⟨Z1941,Z5712,Z1941,Z1941⟩,⟨Z2731,(R Z6632 u108 108),Z2731,Z2731⟩⟩,⟨⟨Z497,Z3762,Z7563,Z497⟩,⟨Z1360,Z4981,Z1360,Z1360⟩,⟨Z2180,Z6012,Z2180,Z2180⟩,⟨Z2853,Z6806,Z2853,Z2853⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4079,Z7681,(R u16 (R u15 Z729 15) 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5127,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2330 45),(R Z6204 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3042,(R Z6974 u104 104),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3359,(R Z7272 u108 108),(R u65 Z68 65)⟩,⟨Z1117,Z4452,Z1117,Z1117⟩,⟨Z1821,Z5553,Z1821,Z1821⟩,⟨(R u113 Z2550 113),Z6476,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z293,Z3617,Z7496,Z293⟩,⟨(R u20 Z1214 20),Z4674,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R Z1973 u104 104),Z5746,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2776,Z6670,Z2776,Z2776⟩⟩,⟨⟨Z522,Z3813,(R Z7597 u104 104),Z522⟩,⟨(R u92 Z1394 92),Z5005,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2229,Z6056,Z2229,Z2229⟩,⟨Z2875,Z6827,Z2875,Z2875⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4119,Z7758,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1566 29),Z5156,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2381 u126 126),(R Z6262 u104 104),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7055,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3456,Z7319,(R u65 Z115 65)⟩,⟨Z1138,Z4510,Z1138,Z1138⟩,⟨Z1837,Z5607,Z1837,Z1837⟩,⟨(R u49 Z2589 49),Z6548,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3665,(R Z7524 u108 108),(R (R u72 Z400 72) u80 80)⟩,⟨(R u29 Z1260 29),Z4908,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2042,Z5807,Z2042,Z2042⟩,⟨(R Z2808 u39 39),Z6734,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R Z563 u79 79),Z3854,Z7625,(R Z563 u79 79)⟩,⟨(R u92 (R Z1460 u84 84) 92),Z5036,(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨Z2251,Z6092,Z2251,Z2251⟩,⟨Z2942,(R Z6863 u108 108),Z2942,Z2942⟩⟩,⟨⟨(R Z932 u84 84),Z4169,(R (R Z7797 u104 104) u108 108),(R Z932 u84 84)⟩,⟨Z1641,Z5421,Z1641,Z1641⟩,⟨(R u16 Z2444 16),Z6362,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨(R Z3237 u61 61),Z7102,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3296 124),(R Z7180 u104 104),(R u65 Z23 65)⟩,⟨(R u20 Z999 20),Z4347,Z7841,(R u20 Z999 20)⟩,⟨Z1749,Z5468,Z1749,Z1749⟩,⟨(R u113 Z2506 113),Z6416,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z185 72),Z3527,Z7342,(R u72 Z185 72)⟩,⟨Z1170,Z4554,Z1170,Z1170⟩,⟨(R u109 Z1906 109),Z5671,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2666,Z6600,Z2666,Z2666⟩⟩,⟨⟨Z478,Z3729,(R Z7547 u108 108),Z478⟩,⟨(R u92 Z1335 92),Z4966,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2150,Z5984,Z2150,Z2150⟩,⟨Z2840,Z6793,Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3886,(R Z7667 u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),Z5105,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2317 109),Z6158,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3023 u60 60),(R Z6952 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3324,(R Z7220 u108 108),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),Z4418,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1791 u39 39),Z5533,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2523 49),Z6448,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3575,Z7384,(R u72 Z275 72)⟩,⟨Z1197,Z4606,Z1197,Z1197⟩,⟨Z1947,Z5719,Z1947,Z1947⟩,⟨(R u62 Z2743 62),(R Z6640 u108 108),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z502,Z3769,(R Z7570 u104 104),Z502⟩,⟨(R Z1381 u28 28),Z4986,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2185 u108 108),Z6022,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2857,Z6812,Z2857,Z2857⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4088,(R Z7733 u104 104),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u93 Z1529 93),Z5138,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2334 45),Z6212,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3079 124),(R Z7002 u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨Z87,Z3380,Z7286,Z87⟩,⟨Z1121,Z4467,Z1121,Z1121⟩,⟨Z1825,Z5568,Z1825,Z1825⟩,⟨(R u113 Z2554 113),Z6484,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3633,Z7502,(R u15 Z317 15)⟩,⟨(R u72 Z1230 72),Z4693,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u103 Z2015 103),Z5757,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2783,Z6678,Z2783,Z2783⟩⟩,⟨⟨Z536,Z3821,(R (R Z7605 u104 104) u108 108),Z536⟩,⟨Z1403,Z5011,Z1403,Z1403⟩,⟨Z2235,Z6068,Z2235,Z2235⟩,⟨Z2884,(R Z6841 u108 108),Z2884,Z2884⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4142,Z7765,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),Z5161,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6274,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R u62 (R Z3179 u61 61) 62),Z7083,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3463,(R Z7324 u104 104),(R u65 Z125 65)⟩,⟨Z1142,Z4516,Z1142,Z1142⟩,⟨Z1847,Z5621,Z1847,Z1847⟩,⟨(R u113 Z2603 113),Z6556,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),Z3689,Z7528,(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨(R u93 Z1281 93),Z4912,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5843,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u103 Z2816 103),Z6751,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z567,Z3861,Z7643,Z567⟩,⟨(R u29 Z1474 29),Z5042,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2260,Z6114,Z2260,Z2260⟩,⟨(R u62 Z2963 62),Z6871,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u20 Z941 20),Z4174,(R Z7804 u104 104),(R u20 Z941 20)⟩,⟨(R Z1656 u80 80),Z5432,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u16 Z2455 16),(R Z6370 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3258,(R Z7129 u104 104),Z3258,Z3258⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40938 ok40938)
