import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s38287 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 78072305287182) (lf 57349)) (node (lf 3020251147) (lf 1080971125838446656) (lf 3020251147) (lf 3020251147)) (node (lf 1035937878814244998) (lf 9298077842039919706156) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6778560549) (lf 1130511267736879112) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205138888510980100) (lf 3473729) (lf 1098960780235505686) (lf 9740205138888510980100)) (node (lf 62126769446957) (lf 1135030264486920288) (lf 62126769446957) (lf 62126769446957)) (node (lf 8117504253868195217548) (lf 8855446057362144362542) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 1130534359494672422) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10134659219) (lf 3375485) (lf 891813885987192880) (lf 10134659219)) (node (lf 105015642742935) (lf 963882476215304208) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112149942421) (lf 1008906378532208694) (lf 117112149942421) (lf 117112149942421)) (node (lf 64329148440629) (lf 8781289765007005958152) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 86441664369572064459407374) (lf 1134996726899245086) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980091053) (lf 8265042151815214858270) (lf 16980091053) (lf 16980091053)) (node (lf 6510321741) (lf 8855401035659521736776) (lf 6510321741) (lf 6510321741)) (node (lf 8121131113) (lf 7305577262904345001996) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1597587) (lf 3473695) (lf 8781713106670514438158) (lf 1597587)) (node (lf 59926403915789) (lf 1080973874818842696) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 9150666019036560490540) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 1130517865075179532) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740152582149) (lf 3457357) (lf 1062931982680129558) (lf 24740152582149)) (node (lf 16308920467) (lf 1080950779503951888) (lf 16308920467) (lf 16308920467)) (node (lf 44535523156041) (lf 9150449850652492824628) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449731119) (lf 1130517868027969592) (lf 7449731119) (lf 7449731119))) (node (node (lf 14295670933) (lf 105564055535632) (lf 1107999865461932080) (lf 14295670933)) (node (lf 4362543157) (lf 1117010363385823248) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164807) (lf 9298276005921082507318) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028021) (lf 8707538817509052563464) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1368227) (lf 900815593925050414) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 8265096195010743402526) (lf 12819292335) (lf 12819292335)) (node (lf 6510338127) (lf 8855401037858544992332) (lf 6510338127) (lf 6510338127)) (node (lf 2072701) (lf 828739301008605196) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000375941) (lf 3391789) (lf 936830091722620948) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 116559171977294) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302231115) (lf 7527136368864564609070) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 1130537656418992142) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603766799) (lf 3277145) (lf 1071946878650023972) (lf 25840603766799)) (node (lf 134702859493557) (lf 1080959575597105168) (lf 134702859493557) (lf 134702859493557)) (node (lf 101553901283135817486237712) (lf 9150539922645040398388) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584210993) (lf 1130537660177088582) (lf 7584210993) (lf 7584210993))) (node (node (lf 118209782210711) (lf 123156241842192) (lf 9076861034940148318264) (lf 118209782210711)) (node (lf 516147) (lf 8855211861385427648542) (lf 516147) (lf 516147)) (node (lf 712777) (lf 954868679756595264) (lf 712777) (lf 712777)) (node (lf 66528440148023) (lf 1062924286098276360) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 99517413499013) (lf 1008913530995081268) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 783720898397323308) (lf 1630403) (lf 1630403)) (node (lf 15101305041) (lf 1135024762163740750) (lf 15101305041) (lf 15101305041)) (node (lf 991329) (lf 1107962482066784268) (lf 991329) (lf 991329)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 6125057705276382412822) (lf 4765048839)) (node (lf 105015105872015) (lf 1135023665269669972) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939107644646129676) (lf 8265060175009817395246) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792233005) (lf 137998776467478) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361898509) (lf 3309929) (lf 8781587017975575740452) (lf 44531361898509)) (node (lf 65424633258023) (lf 1135007169977434128) (lf 65424633258023) (lf 65424633258023)) (node (lf 16309199059) (lf 9150449851752004452406) (lf 16309199059) (lf 16309199059)) (node (lf 132507124990160) (lf 5239505895649074839560) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 466953) (lf 900806791725080606) (lf 1107994367903989830) (lf 466953)) (node (lf 2056363) (lf 7084369466302363254814) (lf 2056363) (lf 2056363)) (node (lf 679963) (lf 9150593972437638709312) (lf 679963) (lf 679963)) (node (lf 1117028513516011702) (lf 8781587002582412951560) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 100617059360903) (lf 900825483422752832) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172896167502018) (lf 7379562415175108132908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 8855446079352376918102) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 6125057700878335901710) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138821) (lf 3408145) (lf 7674674275065304383502) (lf 1138821)) (node (lf 11611234443) (lf 1135012670153392192) (lf 11611234443) (lf 11611234443)) (node (lf 4899528773) (lf 1135001672419491884) (lf 4899528773) (lf 4899528773)) (node (lf 16443547845) (lf 1130533257969762312) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3195205) (lf 7674674279463350894614) (lf 1138699)) (node (lf 11216124826914795126800) (lf 1135039060579942512) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8707854109071898083468) (lf 9298239972726016966702) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167084) (lf 138001057775664) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161207443) (lf 3473789) (lf 1071957873766367280) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 117653516173328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 8265096208204882935862) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329300533) (lf 6789068426640514777096) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12819095695) (lf 864785697394393132) (lf 12819095695) (lf 12819095695)) (node (lf 4362592303) (lf 7822338308443889827870) (lf 4362592303) (lf 4362592303)) (node (lf 8389369933) (lf 9150666034429723279432) (lf 8389369933) (lf 8389369933)) (node (lf 8121032761) (lf 6789077436038792790028) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 7305586274501646270484) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 112161125417036) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028745) (lf 8264952088618760306734) (lf 7047028745) (lf 7047028745)) (node (lf 16040911015) (lf 1130534357749841932) (lf 16040911015) (lf 16040911015))) (node (node (lf 11610988683) (lf 3408207) (lf 747687701318516772) (lf 11610988683)) (node (lf 64324987412517) (lf 864785690750451728) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843434569) (lf 9298059832039456702516) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080995317913796782) (lf 1130537659237564472) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3691175955) (lf 109955995164688) (lf 1071986461069115440) (lf 3691175955)) (node (lf 12416639157) (lf 1135030259721961488) (lf 12416639157) (lf 12416639157)) (node (lf 122609976533143) (lf 7896107289032050409536) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664461525) (lf 738665108900970504) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 29140078338053) (lf 1008901980485607470) (lf 29140078338053) (lf 29140078338053)) (node (lf 1581121) (lf 8265105202209998159902) (lf 1581121) (lf 1581121)) (node (lf 778327) (lf 9150593979034708475980) (lf 778327) (lf 778327)) (node (lf 1139548161054703836) (lf 7674674273965792755724) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13221666949) (lf 3522861) (lf 882786897804951572) (lf 13221666949)) (node (lf 26941189349391) (lf 131952334995534) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980235) (lf 8265006131814288850990) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 137998641790996) (lf 15906726059) (lf 15906726059))) (node (node (lf 81604190059559036492267526) (lf 3539291) (lf 7674674287159932289060) (lf 81604190059559036492267526)) (node (lf 103915996881045) (lf 954862082686615568) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178579145) (lf 9298122882434240004148) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695729) (lf 1130534362313244752) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 963870385950048390) (lf 131948912074768) (lf 8707755023276515573828) (lf 963870385950048390)) (node (lf 417819) (lf 8264925058224903012382) (lf 417819) (lf 417819)) (node (lf 696393) (lf 1116998268757852224) (lf 696393) (lf 696393)) (node (lf 7986798647) (lf 9076626821371245559816) (lf 7986798647) (lf 7986798647))) (node (node (lf 30239724199943) (lf 1135006073083625524) (lf 30239724199943) (lf 30239724199943)) (node (lf 46734412161093) (lf 8855220876281263800364) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 1117024657037197390) (lf 876647) (lf 876647)) (node (lf 794689) (lf 666610813397794830) (lf 794689) (lf 794689)))) (node (node (node (lf 11208302727) (lf 3408183) (lf 7674584207470803320854) (lf 11208302727)) (node (lf 1071961176664260774) (lf 1135024764781297750) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724082829) (lf 1008901980485697582) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057873101) (lf 1130538756467507222) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 26939175837705) (lf 3285391) (lf 1098968476817358884) (lf 26939175837705)) (node (lf 93696104730989123407855638) (lf 954868679756480528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309182611) (lf 7822320307239519846454) (lf 16309182611) (lf 16309182611)) (node (lf 1990771) (lf 6789032397843495747592) (lf 1990771) (lf 1990771))) (node (node (lf 221195) (lf 954849988058832926) (lf 1107999865462128720) (lf 221195)) (node (lf 4362575917) (lf 8855256897381701435422) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 9298276011418640646208) (lf 1810643) (lf 1810643)) (node (lf 2039929) (lf 1107960283043528712) (lf 2039929) (lf 2039929))) (node (node (lf 12416508069) (lf 105564055650368) (lf 12416508069) (lf 12416508069)) (node (lf 8412670172895966150788) (lf 7896071249239915102252) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 9298239994716249522262) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 7305649321597894688782) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3391763) (lf 882783599270068238) (lf 1138823)) (node (lf 8633859947400709554314) (lf 918844280247222339) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874311) (lf 9298113870836938735660) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 1130485979237498892) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3211591) (lf 9076680872263355498518) (lf 11476770955)) (node (lf 3691421747) (lf 1135043458626453624) (lf 3691421747) (lf 3691421747)) (node (lf 61028197523471) (lf 8855256909476329340980) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007367613317292) (lf 16845176880) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3556941843) (lf 3408255) (lf 107759119401008) (lf 3556941843)) (node (lf 9076653868811560468630) (lf 138546787237904) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 8855401025763917086774) (lf 1761367) (lf 1761367)) (node (lf 112434528969722038816768052) (lf 9076464691784659927048) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1843359) (lf 1008900885470511148) (lf 1843359) (lf 1843359)) (node (lf 4228309023) (lf 9150503881753393463326) (lf 4228309023) (lf 4228309023)) (node (lf 1843421) (lf 1008918473160114252) (lf 1843421) (lf 1843421)) (node (lf 16712122612) (lf 9002686724887965515788) (lf 16712122612) (lf 16712122612)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 9002686729286012026900) (lf 4630618117)) (node (lf 130303739125901) (lf 1008918477656555596) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455598217) (lf 7084369475098456277038) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108016365720617126) (lf 1130494775464869902) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13758472325) (lf 3178833) (lf 747687705076613156) (lf 13758472325)) (node (lf 93089501971846011145191444) (lf 1008900880973791248) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750395977) (lf 8855355988668131672116) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 1130533261996294212) (lf 1974385) (lf 1974385))) (node (node (lf 3691175943) (lf 112155286855696) (lf 7674737348549831868472) (lf 3691175943)) (node (lf 16711622839) (lf 6420241643651337650206) (lf 16711622839) (lf 16711622839)) (node (lf 999917328870719638) (lf 9298059838636526469184) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298276040563618513076) (lf 9076536749378697986056) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10773348927598900822020) (lf 1135002774548742190) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575609) (lf 8855446048566051340318) (lf 12953575609) (lf 12953575609)) (node (lf 778271) (lf 9298276018015710412876) (lf 778271) (lf 778271)) (node (lf 9335178535360133824700) (lf 9076680866765797359628) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1543577607) (lf 3506479) (lf 891794097059708948) (lf 1543577607)) (node (lf 61026049777679) (lf 136352529055822) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 900815588220796974) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 1130534358286712852) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911367) (lf 3195235) (lf 882795693897973796) (lf 96217938911367)) (node (lf 9002857885867424759956) (lf 1116991671687872528) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131955422757064) (lf 9150666023434607001652) (lf 131955422757064) (lf 131955422757064)) (node (lf 7584161873) (lf 138004682096744) (lf 7584161873) (lf 7584161873))) (node (node (lf 3825393685) (lf 138549404860432) (lf 1062957271447568452) (lf 3825393685)) (node (lf 1548467) (lf 6715425577628246376478) (lf 1548467) (lf 1548467)) (node (lf 991305) (lf 8855392024062220468288) (lf 991305) (lf 991305)) (node (lf 136905775538359) (lf 8707745983091911983112) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10847144907794593103878) (lf 1008913531129298998) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115941660810297348) (lf 8264952087519248678956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 8855401042256591503444) (lf 1925349) (lf 1925349)) (node (lf 8389533761) (lf 6051207674188580175886) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 747680004737122326) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 1080987068958376032) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 8265096203806836424750) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 91262686642203) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10035244958226898321416) (lf 3277173) (lf 882796790993518630) (lf 10035244958226898321416)) (node (lf 101717107957911) (lf 1116998268757737488) (lf 101717107957911) (lf 101717107957911)) (node (lf 7852433491) (lf 9150485880549023481910) (lf 7852433491) (lf 7852433491)) (node (lf 16443662547) (lf 5460875831733246869512) (lf 16443662547) (lf 16443662547))) (node (node (lf 1548429) (lf 1008893184392585246) (lf 1099008059235991656) (lf 1548429)) (node (lf 12953559221) (lf 7527136360068471586846) (lf 12953559221) (lf 12953559221)) (node (lf 1827019) (lf 1008916274136858696) (lf 1827019) (lf 1827019)) (node (lf 66528440393785) (lf 6051171644292049518604) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 101166211170440) (lf 963875884313002048) (lf 101166211170440) (lf 101166211170440)) (node (lf 98531217785703672605851654) (lf 9298023798844391161900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852597349) (lf 9298276029010826690656) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 9002749776382260445198) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3490073) (lf 9076689875064563744782) (lf 1204363)) (node (lf 24741897609229) (lf 963880277192015939) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416069) (lf 9298122878036193493036) (lf 5436416069) (lf 5436416069)) (node (lf 7047274535) (lf 137998104920076) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 3342663) (lf 936831192845123606) (lf 13624500363)) (node (lf 12148170899) (lf 864777994168942608) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929465358) (lf 864790089736650804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856700463) (lf 135247849455643) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14295408787) (lf 86865915133968) (lf 1107994367903711280) (lf 14295408787)) (node (lf 66524279136309) (lf 1117009263874179088) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426781003847) (lf 9150593966940080570422) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664576213) (lf 7231799291609604079624) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 303139) (lf 1116987276527599660) (lf 303139) (lf 303139)) (node (lf 516127) (lf 1080950779504345118) (lf 516127) (lf 516127)) (node (lf 16980353229) (lf 8265096220299510841420) (lf 16980353229) (lf 16980353229)) (node (lf 16712106168) (lf 7305649320498383061004) (lf 16712106168) (lf 16712106168)))) (node (node (node (lf 9463472261) (lf 3260711) (lf 7674584206371291693076) (lf 9463472261)) (node (lf 846771849111306380) (lf 1080976068271767619) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 110514207752328) (lf 8855256906177794457646) (lf 110514207752328) (lf 110514207752328)) (node (lf 13282196222757368004680) (lf 1130511268139532302) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1171471) (lf 3391829) (lf 891802890870849572) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 864786790262095888) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53331750363153) (lf 1116991671688085556) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584211049) (lf 1130517868967493702) (lf 7584211049) (lf 7584211049))) (node (node (lf 100615985488019) (lf 13086867472) (lf 8781587028970692018232) (lf 100615985488019)) (node (lf 16711688377) (lf 774706002561171486) (lf 16711688377) (lf 16711688377)) (node (lf 9076798001593970114710) (lf 8265060184905422045248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040562678857908) (lf 882780298319101960) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15369347237) (lf 98961281540148) (lf 15369347237) (lf 15369347237)) (node (lf 581699) (lf 9298239963929923944478) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 1135023662652096590) (lf 1843297) (lf 1843297)) (node (lf 1024113) (lf 9076689873965052117004) (lf 1024113) (lf 1024113)))) (node (node (node (lf 2617368583) (lf 3244337) (lf 1098959680724336660) (lf 2617368583)) (node (lf 91277957943850287122137102) (lf 1008922871206674499) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947140) (lf 9150485876150976970798) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930637) (lf 1130504671606538262) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95668115988618) (lf 3178857) (lf 8781541981979301953572) (lf 95668115988618)) (node (lf 1499191) (lf 963870381587218448) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 864791189248278582) (lf 1728595) (lf 1728595)) (node (lf 111225344864161882050265136) (lf 1130537662727225452) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 466967) (lf 810737553727979550) (lf 8707800060372300988486) (lf 466967)) (node (lf 1564843) (lf 8264952079822667284510) (lf 1564843) (lf 1564843)) (node (lf 761883) (lf 8855401031261475225664) (lf 761883) (lf 761883)) (node (lf 135805995245751) (lf 8707754990291166740488) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 11745419399) (lf 1116999922186387510) (lf 11745419399) (lf 11745419399)) (node (lf 125908377215173) (lf 7896026213243641315372) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 9298167936022699835476) (lf 1925351) (lf 1925351)) (node (lf 8120967233) (lf 7674521152677973508110) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 1122313) (lf 3350935) (lf 891795194289455126) (lf 1122313)) (node (lf 35737416622097) (lf 1117015865977405536) (lf 35737416622097) (lf 35737416622097)) (node (lf 130306960629957) (lf 8265105211006091182126) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091597) (lf 1130512369261789222) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10035389090457605734408) (lf 3342711) (lf 7674737338654227218470) (lf 10035389090457605734408)) (node (lf 101717107859607) (lf 1008916274136809488) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852433429) (lf 8265060179407863906358) (lf 7852433429) (lf 7852433429)) (node (lf 16309182643) (lf 7231763262812585050120) (lf 16309182643) (lf 16309182643))) (node (node (lf 10551816850382935736334) (lf 1080971123556745246) (lf 9076897092324469669996) (lf 10551816850382935736334)) (node (lf 12685058221) (lf 8265006123018195828766) (lf 12685058221) (lf 12685058221)) (node (lf 2056395) (lf 8265096218100487585864) (lf 2056395) (lf 2056395)) (node (lf 66528440295481) (lf 7674485122781442850828) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12349390984) (lf 1008911876090257472) (lf 12349390984) (lf 12349390984)) (node (lf 127007083520135) (lf 9298059827641410191404) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315693637) (lf 1130485978969063432) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 828740400520232974) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 548871) (lf 3211535) (lf 1062927584633159694) (lf 548871)) (node (lf 3154468875) (lf 1116998271643877440) (lf 3154468875) (lf 3154468875)) (node (lf 8486466154191170060422) (lf 963864884029276204) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 1130512367248523272) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490004103) (lf 3522881) (lf 1107967979624464406) (lf 13490004103)) (node (lf 62125695672337) (lf 1117024659922944112) (lf 62125695672337) (lf 62125695672337)) (node (lf 8707800064226900869260) (lf 9150593962542034059310) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307497500845) (lf 1130537658029604902) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013707411) (lf 3391869) (lf 936849882931986480) (lf 12013707411)) (node (lf 135802505322647) (lf 1080976068271767568) (lf 135802505322647) (lf 135802505322647)) (node (lf 134704470319253) (lf 1080963973643878454) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867093) (lf 9076437670186895654920) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671546511) (lf 1134993975838007326) (lf 10671546511) (lf 10671546511)) (node (lf 2072765) (lf 8855337962174994251806) (lf 2072765) (lf 2072765)) (node (lf 8389402717) (lf 9298122893429356281928) (lf 8389402717) (lf 8389402717)) (node (lf 66528306077753) (lf 7674512144379207122956) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 9076861011850404134926) (lf 7158066364012550996100)) (node (lf 90671650296583557193433100) (lf 1117002666804314179) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047094345) (lf 9298239971626505338924) (lf 7047094345) (lf 7047094345)) (node (lf 6912794663) (lf 76972793487372) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217707533) (lf 3490125) (lf 1071939182069088278) (lf 42334217707533)) (node (lf 8929043885775664726162) (lf 1116979577059786768) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412365) (lf 9298023803242437673012) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192090799) (lf 138001058168888) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954862087049461892) (lf 105557613084688) (lf 129749620686896) (lf 954862087049461892)) (node (lf 66524816023605) (lf 1135024762163740688) (lf 66524816023605) (lf 66524816023605)) (node (lf 118211661586583) (lf 7527172407557188288576) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641205973) (lf 8781325793804024987656) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1400995) (lf 900827139535339566) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 8855392005370522796062) (lf 12819292319) (lf 12819292319)) (node (lf 794719) (lf 9150548943038434689100) (lf 794719) (lf 794719)) (node (lf 8389566573) (lf 891789696731316236) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 11074117765) (lf 3440941) (lf 1098959680723877908) (lf 11074117765)) (node (lf 1062952877763625100) (lf 116553870327875) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7181295691) (lf 864786791201767470) (lf 7181295691) (lf 7181295691)) (node (lf 7181262891) (lf 1130538755930636302) (lf 7181262891) (lf 7181262891))) (node (node (lf 43432789811215) (lf 3359067) (lf 1098968476816900132) (lf 43432789811215)) (node (lf 101716973625493) (lf 1116988373152940048) (lf 101716973625493) (lf 101716973625493)) (node (lf 101553901350691461298454544) (lf 8265105214304626065460) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856716849) (lf 1130538759688732742) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 819742003734659206) (lf 123151745310736) (lf 9076897063737167347768) (lf 819742003734659206)) (node (lf 516139) (lf 9150359766565317345310) (lf 516139) (lf 516139)) (node (lf 991319) (lf 963875879145553984) (lf 991319) (lf 991319)) (node (lf 7986896983) (lf 1098953083654111240) (lf 7986896983) (lf 7986896983))) (node (node (lf 125906229502117) (lf 1080962877555081268) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 7822203208151649861676) (lf 1663171) (lf 1663171)) (node (lf 123709958095056) (lf 1080987063388209230) (lf 123709958095056) (lf 123709958095056)) (node (lf 991297) (lf 9076861010750892507148) (lf 991297) (lf 991297)))) (node (node (node (lf 79187223900077411688054791) (lf 3473717) (lf 738672805482364950) (lf 79187223900077411688054791)) (node (lf 131404458746023) (lf 1135023662652096579) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114897932) (lf 9150503890549486485550) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016824881924623630630956) (lf 1130533258909286422) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 26939175854089) (lf 3342697) (lf 9002947946860493013028) (lf 26939175854089)) (node (lf 65424633159703) (lf 900825483422728208) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916691) (lf 9298023804341949300790) (lf 14295916691) (lf 14295916691)) (node (lf 132507124990160) (lf 5460866824533992112136) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1261038683465875464) (lf 918821190502998046) (lf 9076861042636729712710) (lf 1261038683465875464)) (node (lf 1126004373065187498) (lf 7379517371482252951582) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 614427) (lf 9298167925027583557696) (lf 614427) (lf 614427)) (node (lf 9150697582724241866934) (lf 9076734907762302648328) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 127005875364007) (lf 900827140743299136) (lf 127005875364007) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 7527136367765052981292) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 9150593984532266614870) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 738668407435853838) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 828740403741523982) (lf 1204357)) (node (lf 15772000427) (lf 1135012667535679552) (lf 15772000427) (lf 15772000427)) (node (lf 57729259987013) (lf 8265096202707324796972) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 1130534357481406472) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 3227973) (lf 828744801788035094) (lf 1006739467)) (node (lf 11216124835161333678096) (lf 1135043453861691427) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 61028331806791) (lf 9298276001523035996206) (lf 61028331806791) (lf 61028331806791)) (node (lf 8855504637150434525356) (lf 138001863180336) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161436819) (lf 3506557) (lf 1098979471933243440) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 123151745400848) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364932) (lf 8855392018564662329398) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329169461) (lf 7674512142180183867400) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14966579343) (lf 900827139401121836) (lf 14966579343) (lf 14966579343)) (node (lf 4362592287) (lf 7896125284738862252062) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 9298239987019668127816) (lf 15101305045) (lf 15101305045)) (node (lf 991289) (lf 7305586270103599759372) (lf 991289) (lf 991289)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 7674521155976508391444) (lf 2483101701)) (node (lf 90673421238057828838834188) (lf 112155421147203) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912455614661) (lf 8855247898978539700270) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 1130537656284774412) (lf 16577781959) (lf 16577781959))) (node (node (lf 13758472331) (lf 3440975) (lf 7231871364596804927524) (lf 13758472331)) (node (lf 31339638464533) (lf 900814488306286608) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523123217) (lf 7822338320538517733428) (lf 44535523123217) (lf 44535523123217)) (node (lf 131957436268718) (lf 1130538758749208632) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 5838659603) (lf 109964249595920) (lf 1108015258624950320) (lf 5838659603)) (node (lf 136901614297269) (lf 1117024657037197328) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804653068439) (lf 8265042170506912530496) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104664461493) (lf 7674584199774221926408) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 55528894341157) (lf 1008913530592428078) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592305) (lf 8855401012569777553438) (lf 4362592305) (lf 4362592305)) (node (lf 6376054815) (lf 9298167931624653324364) (lf 6376054815) (lf 6376054815)) (node (lf 1139548161054703804) (lf 9076626823570268815372) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13221798021) (lf 3359023) (lf 9002893894868871446548) (lf 13221798021)) (node (lf 26941189316623) (lf 131948912164931) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772246155) (lf 8855301942174068244526) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 1130511268542185492) (lf 16040943819) (lf 16040943819))) (node (node (lf 81605370723237347941498886) (lf 3318163) (lf 828752498369429540) (lf 81605370723237347941498886)) (node (lf 134702322458773) (lf 963869282075574288) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353741) (lf 8855446060660679245876) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584194641) (lf 1130537660848177232) (lf 7584194641) (lf 7584194641))) (node (node (lf 963870386419851398) (lf 131954482479120) (lf 9076689904751377694788) (lf 963870386419851398)) (node (lf 352283) (lf 8855220868584682405918) (lf 352283) (lf 352283)) (node (lf 991317) (lf 1135012667535769664) (lf 991317) (lf 991317)) (node (lf 7986667575) (lf 7305793433487435923464) (lf 7986667575) (lf 7986667575))) (node (node (lf 56628540203047) (lf 864791194952532022) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042086981) (lf 9150368781461153497132) (lf 55531042086981) (lf 55531042086981)) (node (lf 942183) (lf 1135039055815114830) (lf 942183) (lf 942183)) (node (lf 8389599329) (lf 6789068429939049660430) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 738672809240461334) (lf 13355786375)) (node (lf 1071952929991475342) (lf 1135024762163740739) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886871749) (lf 1080959575597367342) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873069) (lf 137999715532836) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44531361882121) (lf 3457393) (lf 1107975676206317604) (lf 44531361882121)) (node (lf 93696104703966975552176150) (lf 963875879145439248) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8929188018558074372242) (lf 7896107283534492270646) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913395) (lf 7674476113383164837896) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220749) (lf 963857187447791646) (lf 8781713142954398154832) (lf 1220749)) (node (lf 4094074925) (lf 9150404802561591132190) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 8265060189303468556360) (lf 1810635) (lf 1810635)) (node (lf 8121147509) (lf 9003074032256896827400) (lf 8121147509) (lf 8121147509))) (node (node (lf 11208532105) (lf 105558351306816) (lf 11208532105) (lf 11208532105)) (node (lf 1630279) (lf 8265006130714777223212) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 9298276023513268551766) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3449251) (lf 7674584203072756809742) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 3424531) (lf 7674737325460087685134) (lf 1204359)) (node (lf 1417261) (lf 918844288233209928) (lf 1417261) (lf 1417261)) (node (lf 7047028807) (lf 8265105209906579554348) (lf 7047028807) (lf 7047028807)) (node (lf 7449944167) (lf 738667307118845964) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624254603) (lf 3227975) (lf 7674737329858134196246) (lf 13624254603)) (node (lf 3557187603) (lf 774706000279355408) (lf 3557187603) (lf 3557187603)) (node (lf 100949364644900102929465414) (lf 9150404814656219037748) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 138004547862576) (lf 1957999) (lf 1957999))) (node (node (lf 3556941829) (lf 3441023) (lf 936857579513495600) (lf 3556941829)) (node (lf 1515577) (lf 963886874261880848) (lf 1515577) (lf 1515577)) (node (lf 7986667591) (lf 9150548930943806783542) (lf 7986667591) (lf 7986667591)) (node (lf 139104933028083) (lf 6124994647185017716744) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15101075615) (lf 1008900880973979692) (lf 15101075615) (lf 15101075615)) (node (lf 516151) (lf 9298077834343338311710) (lf 516151) (lf 516151)) (node (lf 14832804045) (lf 1080976068271784012) (lf 14832804045) (lf 14832804045)) (node (lf 136905708437688) (lf 9076473701182937939980) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 6125057704176870785044) (lf 2483200005)) (node (lf 130304812884133) (lf 1008918473160097859) (lf 130304812884133) (lf 130304812884133)) (node (lf 114362699792580) (lf 7379517380278345973806) (lf 114362699792580) (lf 114362699792580)) (node (lf 108807751488355205487820872) (lf 78068547018766) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 112711552835717) (lf 3244369) (lf 8781397866791225835556) (lf 112711552835717)) (node (lf 93091568025198314593337380) (lf 1080958476085461008) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 44535388905489) (lf 963869282075787316) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946281) (lf 1130534361507938372) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5838921751) (lf 112163272884240) (lf 891813888269008952) (lf 5838921751)) (node (lf 12953526453) (lf 6641602572536254922782) (lf 12953526453) (lf 12953526453)) (node (lf 1108007568553951382) (lf 918839882334961728) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298276040563618382004) (lf 8707610875103090622472) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 88255274414894044026257412) (lf 1135014320159031342) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559225) (lf 9150593953745941037086) (lf 12953559225) (lf 12953559225)) (node (lf 15101321431) (lf 963886874261880910) (lf 15101321431) (lf 15101321431)) (node (lf 974959) (lf 7674737324360576057356) (lf 974959) (lf 974959)))) (node (node (node (lf 2617319431) (lf 3522863) (lf 9002902902068126203924) (lf 2617319431)) (node (lf 91276186993368266130636814) (lf 138546787237955) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535388872717) (lf 7822320302841473335342) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1130538756333289492) (lf 1941613) (lf 1941613))) (node (node (lf 783713206178758790) (lf 3260771) (lf 7674737337554715590692) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 1135006070465789968) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 131956429430988) (lf 9298239976024551850036) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584161841) (lf 138005084799080) (lf 7584161841) (lf 7584161841))) (node (node (lf 188437) (lf 138546787147792) (lf 1107993268392362052) (lf 188437)) (node (lf 1548459) (lf 7084360459103108497438) (lf 1548459) (lf 1548459)) (node (lf 12691900407449786155080) (lf 9150539929242110165056) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 136905775440087) (lf 9076680864566774104072) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10847144912192639614982) (lf 1080963977066709046) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747322053) (lf 8855247897879028072492) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 9150548947436481200212) (lf 1990885) (lf 1990885)) (node (lf 8389402689) (lf 675618012652552206) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 11208417415) (lf 3440955) (lf 7231871356900223533078) (lf 11208417415)) (node (lf 35737416622125) (lf 1117015860944044067) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724033677) (lf 8855392014166615818286) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091621) (lf 137999849750566) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10035389073414974177288) (lf 3162487) (lf 91266444820518) (lf 10035389073414974177288)) (node (lf 135802102669491) (lf 1135012667535654928) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852499029) (lf 9298059833138968330294) (lf 7852499029) (lf 7852499029)) (node (lf 16443662515) (lf 5534662808028219293704) (lf 16443662515) (lf 16443662515))) (node (node (lf 1810573) (lf 1008913529518686238) (lf 1108015258624950376) (lf 1810573)) (node (lf 12953559213) (lf 864777995108745246) (lf 12953559213) (lf 12953559213)) (node (lf 2056415) (lf 1080973869248528456) (lf 2056415) (lf 2056415)) (node (lf 8121147497) (lf 639588116121894924) (lf 8121147497) (lf 8121147497))) (node (node (lf 12349391012) (lf 963875879145463872) (lf 12349391012) (lf 12349391012)) (node (lf 98531217821732469624815622) (lf 8265042159511796252716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 9298276037806919712880) (lf 7047258181) (lf 7047258181)) (node (lf 3424519) (lf 9076536752677232869390) (lf 3424519) (lf 3424519))))) (node (node (node (node (lf 1335435) (lf 3359007) (lf 8781587005880947834894) (lf 1335435)) (node (lf 26941055082509) (lf 1008916280780783688) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874309) (lf 8855446056262632734764) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 1130504670935449612) (lf 7449927751) (lf 7449927751))) (node (node (lf 909820592747806859) (lf 3375437) (lf 8781587010278994346006) (lf 909820592747806859)) (node (lf 16308936883) (lf 918821190502694928) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644900102929432590) (lf 7822284277342989189172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960527) (lf 138005219033136) (lf 7449960527) (lf 7449960527))) (node (node (lf 117110136283283) (lf 94568939094032) (lf 114356189265968) (lf 117110136283283)) (node (lf 4362543159) (lf 1135023662652096528) (lf 4362543159) (lf 4362543159)) (node (lf 65426781003799) (lf 9298167919530025418806) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664576181) (lf 7305586267904576503816) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 319523) (lf 1116999921515298860) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 1116979577060179998) (lf 12953575607) (lf 12953575607)) (node (lf 1810637) (lf 8855392030659290234956) (lf 1810637) (lf 1810637)) (node (lf 2072827) (lf 7674584201973245181964) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 738671709728833556) (lf 10000343173)) (node (lf 1062952877763674276) (lf 1080976073842098252) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114362699792520) (lf 9150404811357684154414) (lf 114362699792520) (lf 114362699792520)) (node (lf 13282196226605860044872) (lf 1130512367651176462) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 25839664226315) (lf 3424597) (lf 936838887815643172) (lf 25839664226315)) (node (lf 134702591025331) (lf 954858784151683088) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843385361) (lf 1135006070466002996) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856913489) (lf 138001997692998) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118208171532435) (lf 116559171977232) (lf 9076734934150581715000) (lf 118208171532435)) (node (lf 1116998273120780468) (lf 7822194193255813709854) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 712789) (lf 8855355995265201438784) (lf 712789) (lf 712789)) (node (lf 2023543) (lf 891787497708060680) (lf 2023543) (lf 2023543))) (node (node (lf 12148056197) (lf 954862087988478004) (lf 12148056197) (lf 12148056197)) (node (lf 614467) (lf 9298275992726942973982) (lf 614467) (lf 614467)) (node (lf 6510321745) (lf 1008923970718318670) (lf 6510321745) (lf 6510321745)) (node (lf 1024097) (lf 8707800028486463782924) (lf 1024097) (lf 1024097)))) (node (node (node (lf 4764852231) (lf 3309873) (lf 1107966880113295380) (lf 4764852231)) (node (lf 91277957943849737030778894) (lf 1008922877850550356) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344237589254090412032012) (lf 9298059828740921819182) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930605) (lf 1130511268676403222) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95668115988614) (lf 3211625) (lf 9076689887159191650340) (lf 95668115988614)) (node (lf 31339772796967) (lf 1008906378532012048) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167571) (lf 7896071254737473241142) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107217) (lf 1130537662861443182) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3825377289) (lf 810734798842003486) (lf 9002947965552190685254) (lf 3825377289)) (node (lf 2056383) (lf 8855247890182446678046) (lf 2056383) (lf 2056383)) (node (lf 778315) (lf 9150548936441364922432) (lf 778315) (lf 778315)) (node (lf 135805189939383) (lf 9076689871766028861448) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15503581351) (lf 1135007172595253302) (lf 15503581351) (lf 15503581351)) (node (lf 117111478853765) (lf 8264961094718503436332) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 9150666041026793046100) (lf 1990887) (lf 1990887)) (node (lf 7584096321) (lf 675618016410648590) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 1140924423) (lf 3375425) (lf 936831191234248726) (lf 1140924423)) (node (lf 62126769446959) (lf 1135030259721961507) (lf 62126769446959) (lf 62126769446959)) (node (lf 121509793800333) (lf 8855401021365870575662) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091565) (lf 1130517866820010022) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1204243) (lf 3449251) (lf 1062940778773151782) (lf 1204243)) (node (lf 135802102669463) (lf 1080973869248479248) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135043605) (lf 8855355989767643299894) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 7305550239107557474312) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960965571011592206) (lf 1116982328389730334) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548469) (lf 8855301933377975222302) (lf 1548469) (lf 1548469)) (node (lf 1126021967398977738) (lf 8855392028460266979400) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 8121147449) (lf 639588119879991308) (lf 8121147449) (lf 8121147449))) (node (node (lf 12349374600) (lf 1008913531800387648) (lf 12349374600) (lf 12349374600)) (node (lf 127008023044231) (lf 7822338316140471222316) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693605) (lf 1130494775062216712) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 882783596853985294) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 1071934784022118414) (lf 77978150488493595035746308)) (node (lf 7181033515) (lf 1116998268757762112) (lf 7181033515) (lf 7181033515)) (node (lf 1035945575395639430) (lf 1008900880974069804) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 1130517864806744072) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490004101) (lf 3547567) (lf 7231952421693516349462) (lf 13490004101)) (node (lf 62126769446929) (lf 1117024657037197379) (lf 62126769446929) (lf 62126769446929)) (node (lf 8707854109071898132620) (lf 9298167915131978907694) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 1130538757541249062) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161191059) (lf 3416479) (lf 101162049536048) (lf 14161191059)) (node (lf 135801968320663) (lf 1117004865827602448) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206597) (lf 1116992771199713334) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727597867061) (lf 5534689829625983565832) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12819095703) (lf 1135014319085289502) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 9150485867354883948574) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 9150593976835685220424) (lf 6241820749) (lf 6241820749)) (node (lf 8121131065) (lf 6051207673089068548108) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1089541) (lf 3522847) (lf 675621311187435540) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 1117002671837872200) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436416009) (lf 9298276000423524368428) (lf 5436416009) (lf 5436416009)) (node (lf 16577847527) (lf 137998105378828) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887652990688889487364) (lf 3539277) (lf 1107967979624923158) (lf 9887652990688889487364)) (node (lf 1482805) (lf 1134993975837704208) (lf 1482805) (lf 1482805)) (node (lf 62127843434573) (lf 8265042163909842763828) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192058031) (lf 1130533261190987832) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237015) (lf 107215269134352) (lf 130849266532400) (lf 1237015)) (node (lf 8120639541) (lf 1080987063388209168) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164759) (lf 900825483825446976) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641205941) (lf 9002686722688942260232) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1466531) (lf 95668451000366) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 9150539910550412492830) (lf 12819226783) (lf 12819226783)) (node (lf 6510338079) (lf 9298122895628379537484) (lf 6510338079) (lf 6510338079)) (node (lf 14020088509751603462204) (lf 936825693676109836) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 8781478922788425629716) (lf 13221601413)) (node (lf 1433647) (lf 117653516173379) (lf 1433647) (lf 1433647)) (node (lf 5302214667) (lf 7822284274044454305838) (lf 5302214667) (lf 5302214667)) (node (lf 16040960235) (lf 1130485979774369812) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863553039) (lf 3391835) (lf 1107975676205858852) (lf 43433863553039)) (node (lf 134702591025317) (lf 1135002771930857488) (lf 134702591025317) (lf 134702591025317)) (node (lf 101553901350691461164236816) (lf 8855401024664405458996) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584194665) (lf 138002668781648) (lf 7584194665) (lf 7584194665))) (node (node (lf 963857191810515078) (lf 123158389325840) (lf 7674737355146901635140) (lf 963857191810515078)) (node (lf 516123) (lf 7084333437505344225310) (lf 516123) (lf 516123)) (node (lf 794709) (lf 1008911876090347584) (lf 794709) (lf 794709)) (node (lf 7986896951) (lf 7674674271766769500168) (lf 7986896951) (lf 7986896951))) (node (node (lf 8412526040113556504708) (lf 1080971125033140276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 7895990184446622285868) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 1117015860944044110) (lf 843877) (lf 843877)) (node (lf 925793) (lf 5534689832924518449166) (lf 925793) (lf 925793)))) (node (node (node (lf 9597689991) (lf 3506485) (lf 6789140491931134230550) (lf 9597689991)) (node (lf 131403384938639) (lf 1080981565829988419) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 9298077843139431333934) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016382146554406048989228) (lf 1130534358420930582) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 44531361898505) (lf 3244397) (lf 9076734923155465437220) (lf 44531361898505)) (node (lf 93694038668630720082395158) (lf 918839882200645648) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309215443) (lf 7527172402059630149686) (lf 16309215443) (lf 16309215443)) (node (lf 16175186128) (lf 5534653800828964536328) (lf 16175186128) (lf 16175186128))) (node (node (lf 253979) (lf 86866653634590) (lf 1062963868517335120) (lf 253979)) (node (lf 1548349) (lf 819741998834958366) (lf 1548349) (lf 1548349)) (node (lf 12765570287955020955674) (lf 9150666030031676768320) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1117028512710705334) (lf 1062924286098735112) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 127005338427527) (lf 918839888039215168) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412634141899923931268) (lf 864785691690139692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 9298167937122211463254) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 6789140487533087719438) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335429) (lf 3490065) (lf 8707691943194918322190) (lf 1335429)) (node (lf 11745452171) (lf 1135014321366990912) (lf 11745452171) (lf 11745452171)) (node (lf 40136939708425) (lf 8855392013067104190508) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 1130537656016338952) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033517067) (lf 3293509) (lf 8707691947592964833302) (lf 5033517067)) (node (lf 11216124835161333661712) (lf 1135043456478969976) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 44535523106831) (lf 7084369478396991160372) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298240007368015970476) (lf 138001997414448) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 945853788350218387) (lf 3359103) (lf 1107986671322202160) (lf 945853788350218387)) (node (lf 9076626847213796245654) (lf 131948912164880) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990909030104334484) (lf 9150539923744552026166) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 64328208916533) (lf 8707529810309797806088) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 999903581552427150) (lf 918841537910636588) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 532543) (lf 8265060166213724373022) (lf 532543) (lf 532543)) (node (lf 15101305037) (lf 9298276015816687157320) (lf 15101305037) (lf 15101305037)) (node (lf 8121032761) (lf 7674521151578461880332) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 4630585349) (lf 3260709) (lf 675621314945531924) (lf 4630585349)) (node (lf 90673421238059478307602444) (lf 954875276826345539) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 110514274869385) (lf 9150395804158429397038) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 1130538755796418572) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835723) (lf 3457359) (lf 7305658340891777351716) (lf 112711552835723)) (node (lf 64325255864357) (lf 954857684640038928) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412305) (lf 7896125296833490157620) (lf 53331750412305) (lf 53331750412305)) (node (lf 131957436235950) (lf 1130512371275055172) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3691241495) (lf 112155286593552) (lf 7674728341350577111096) (lf 3691241495)) (node (lf 12953526455) (lf 1135039055815114768) (lf 12953526455) (lf 12953526455)) (node (lf 135804116066455) (lf 8855337980866691924032) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664330421) (lf 8707601867903835865096) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10773348927599370608674) (lf 1080971124630487086) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362543153) (lf 9150548917749667250206) (lf 4362543153) (lf 4362543153)) (node (lf 778319) (lf 9150666036628746534988) (lf 778319) (lf 778319)) (node (lf 1139548161054572732) (lf 7305793435686459179020) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1105927) (lf 3408175) (lf 9076680871163843870740) (lf 1105927)) (node (lf 61026184060967) (lf 136350381572174) (lf 61026184060967) (lf 61026184060967)) (node (lf 1053954476615417994) (lf 9150449847353957941294) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943787) (lf 1130512368053829652) (lf 16040943787) (lf 16040943787))) (node (node (lf 81605370723245044590043142) (lf 3514795) (lf 7305793448880598712356) (lf 81605370723245044590043142)) (node (lf 6936804533563976614036) (lf 1008905279020367888) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132506252353737) (lf 9150593965840568942644) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584194609) (lf 1130538760359821392) (lf 7584194609) (lf 7584194609))) (node (node (lf 7896026205551422750854) (lf 136350381572112) (lf 936856481612562500) (lf 7896026205551422750854)) (node (lf 11584834534455200006170) (lf 9150368773764572102686) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 794697) (lf 7896161332227578953792) (lf 794697) (lf 794697)) (node (lf 113038991888536552793096246) (lf 7674728314962298044424) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10846928735012479320070) (lf 900819991971561526) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681115943860034904130) (lf 9297942734051098345516) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 106994141370981130044981282) (lf 1135043453861691470) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389599297) (lf 7674512145478718750734) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 10134610055) (lf 3506487) (lf 9002749780780306956310) (lf 10134610055)) (node (lf 1071961176664260750) (lf 1080987066810892384) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 112713566560397) (lf 1116988373153202222) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639757) (lf 1130517866685792292) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44533509398541) (lf 3482023) (lf 9076861023945032040484) (lf 44533509398541)) (node (lf 93696104730989123407757334) (lf 1008911876090232848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 8265042165009354391606) (lf 1744981) (lf 1744981)) (node (lf 13651122103080490516530) (lf 9002641686692668473352) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 1548437) (lf 1008893184392323102) (lf 9076861048134287851600) (lf 1548437)) (node (lf 8389107765) (lf 9297978755151535980574) (lf 8389107765) (lf 8389107765)) (node (lf 2056413) (lf 9150503904843137646664) (lf 2056413) (lf 2056413)) (node (lf 66528440393833) (lf 9076861008551869251592) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416508041) (lf 954868685058244672) (lf 12416508041) (lf 12416508041)) (node (lf 47834058006599) (lf 8855301941074556616748) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 9150666047623862812768) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 738668411193950222) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 3375385) (lf 891790798524825614) (lf 1335431)) (node (lf 26941055131685) (lf 109956397858883) (lf 26941055131685) (lf 26941055131685)) (node (lf 4899528713) (lf 8855401020266358947884) (lf 4899528713) (lf 4899528713)) (node (lf 7986815079) (lf 1130493675819008012) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476787339) (lf 3260743) (lf 891795196571336726) (lf 11476787339)) (node (lf 7717969971) (lf 783713199668314128) (lf 7717969971) (lf 7717969971)) (node (lf 100948774286038799349235726) (lf 7379562419573154644020) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584211023) (lf 138004682096688) (lf 7584211023) (lf 7584211023))) (node (node (lf 5704687637) (lf 3473791) (lf 108858631045168) (lf 5704687637)) (node (lf 35737953558581) (lf 1008922871206674448) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839052823) (lf 9298122883533751631926) (lf 5839052823) (lf 5839052823)) (node (lf 136905641320661) (lf 675614714117668872) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1843393) (lf 1008913530458210348) (lf 1843393) (lf 1843393)) (node (lf 4228243487) (lf 963857187447881758) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 1117004865827618892) (lf 16980353237) (lf 16980353237)) (node (lf 136905708437688) (lf 6125057699778824273932) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 738671705970737172) (lf 4630683653)) (node (lf 130303739076749) (lf 1008918479804039244) (lf 130303739076749) (lf 130303739076749)) (node (lf 936859236700815496) (lf 7896026214343152943150) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13282196226605860044900) (lf 137998239137806) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13758734477) (lf 3293521) (lf 828752495148138532) (lf 13758734477)) (node (lf 93091568025198314593337364) (lf 1116987273641295888) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395921) (lf 1008905279020580916) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584211053) (lf 1130537660042870852) (lf 7584211053) (lf 7584211053))) (node (node (lf 47832446984211) (lf 10939383824) (lf 9076689898154307928120) (lf 47832446984211)) (node (lf 136902151184565) (lf 7084324430306089467934) (lf 136902151184565) (lf 136902151184565)) (node (lf 1108003719927611542) (lf 7822338327135587500096) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9150688575524852891828) (lf 9076545756577952743432) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12148121765) (lf 864790095440904244) (lf 12148121765) (lf 12148121765)) (node (lf 106115624304824) (lf 9298167906335885885470) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101321375) (lf 1080980466318344270) (lf 15101321375) (lf 15101321375)) (node (lf 1720439936224313406) (lf 891789699013197836) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 4764803079) (lf 3178801) (lf 8781587009179482718228) (lf 4764803079)) (node (lf 91277957943850287122169894) (lf 138551552344142) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928820162573) (lf 8265042160611307880494) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478797) (lf 1130494776001740822) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 86871016292486) (lf 3309923) (lf 891802893152731172) (lf 86871016292486)) (node (lf 9002857884217955877012) (lf 864791188308672528) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 131956429430984) (lf 9298276004821570879540) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129454063665) (lf 138005219033192) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825393673) (lf 138551552344080) (lf 9076861041537218084932) (lf 3825393673)) (node (lf 2056381) (lf 7822230222052832739358) (lf 2056381) (lf 2056381)) (node (lf 778333) (lf 9298113881832055013440) (lf 778333) (lf 778333)) (node (lf 136905775440055) (lf 7674737322161552801800) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 88859811120685952352403462) (lf 1080971125167358006) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840344261) (lf 9297969755648862617644) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 8855446078252865290324) (lf 1876163) (lf 1876163)) (node (lf 8121098337) (lf 6789077437138304417806) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 13355901063) (lf 3473723) (lf 7674593214670058078230) (lf 13355901063)) (node (lf 26941189365777) (lf 1117015863829921888) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306960662733) (lf 9150539919346505515054) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057823949) (lf 1130504672680280102) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10035389090457605750796) (lf 3252619) (lf 7674674288259443916838) (lf 10035389090457605750796)) (node (lf 105015777091735) (lf 109956397858832) (lf 105015777091735) (lf 105015777091735)) (node (lf 7852433477) (lf 7822338321638029361206) (lf 7852433477) (lf 7852433477)) (node (lf 16577880275) (lf 639585917098639368) (lf 16577880275) (lf 16577880275))) (node (node (lf 120958896734348) (lf 1080953531370700830) (lf 1108019656671527016) (lf 120958896734348)) (node (lf 1581245) (lf 7822284265248361283614) (lf 1581245) (lf 1581245)) (node (lf 1728715) (lf 1117002666804363336) (lf 1728715) (lf 1728715)) (node (lf 991351) (lf 7231763265011608305676) (lf 991351) (lf 991351))) (node (node (lf 11141415048) (lf 1008911876090232867) (lf 11141415048) (lf 11141415048)) (node (lf 127008023060679) (lf 8855337969871575646252) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 1130480481410842632) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 747675606690611214) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597579) (lf 3408159) (lf 9076734911060837531662) (lf 1597579)) (node (lf 59926672416805) (lf 1080973872671359048) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047028805) (lf 9150593961442522431532) (lf 7047028805) (lf 7047028805)) (node (lf 7449927719) (lf 1130511268005314572) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 3391821) (lf 9002947939163911618582) (lf 1155085)) (node (lf 12282388627) (lf 963857187447488528) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644899552838074382) (lf 8265006135112823734324) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449960495) (lf 1130511270958104632) (lf 7449960495) (lf 7449960495))) (node (node (lf 12147925125) (lf 95668450738192) (lf 1062963868517138480) (lf 12147925125)) (node (lf 66524816023607) (lf 1008923970718318608) (lf 66524816023607) (lf 66524816023607)) (node (lf 65426780905495) (lf 9150666024534118629430) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028069) (lf 7674521149379438624776) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 417827) (lf 864786796906020910) (lf 417827) (lf 417827)) (node (lf 12953575599) (lf 1134993975838097438) (lf 12953575599) (lf 12953575599)) (node (lf 2072797) (lf 9150539935839179931724) (lf 2072797) (lf 2072797)) (node (lf 2056435) (lf 738667311682322444) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074084997) (lf 3326247) (lf 828743699055116308) (lf 11074084997)) (node (lf 1062944631225090188) (lf 1117004868713644108) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114362699776136) (lf 9297978763947629002798) (lf 114362699776136) (lf 114362699776136)) (node (lf 13282196226605860028488) (lf 137998239596558) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 43431850270731) (lf 3424599) (lf 90166933192740) (lf 43431850270731)) (node (lf 99517816152213) (lf 963865983540641808) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192721) (lf 8265096207105371308084) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913457) (lf 1130533262130511942) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615985488007) (lf 116553870237712) (lf 1098979471933636664) (lf 100615985488007)) (node (lf 499763) (lf 7895981169550786134046) (lf 499763) (lf 499763)) (node (lf 6510272585) (lf 9150503900445091135552) (lf 6510272585) (lf 6510272585)) (node (lf 8121147479) (lf 936823494652854280) (lf 8121147479) (lf 8121147479))) (node (node (lf 15369412773) (lf 963869287243235380) (lf 15369412773) (lf 15369412773)) (node (lf 680003) (lf 7084333445201925619756) (lf 680003) (lf 680003)) (node (lf 794705) (lf 1080981565829988430) (lf 794705) (lf 794705)) (node (lf 1024065) (lf 8781587004781436207116) (lf 1024065) (lf 1024065)))) (node (node (node (lf 2617434119) (lf 3375413) (lf 9076861015148939018260) (lf 2617434119)) (node (lf 96218744414351) (lf 1080980469741125716) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827885064449117683724) (lf 918829986730311726) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792429645) (lf 1130512368188047382) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9346855575561) (lf 3228009) (lf 936838889426518052) (lf 9346855575561)) (node (lf 31339772698647) (lf 1080963973643681808) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839151123) (lf 8265006136212335362102) (lf 5839151123) (lf 5839151123)) (node (lf 132507124990160) (lf 1130538762373087342) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 172041) (lf 864780749256523806) (lf 9076734941847163109446) (lf 172041)) (node (lf 1466539) (lf 9150395795362336374814) (lf 1466539) (lf 1466539)) (node (lf 778267) (lf 9298122889031309770816) (lf 778267) (lf 778267)) (node (lf 1117028513516142806) (lf 936823496263729160) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 12282290311) (lf 900825483422728227) (lf 12282290311) (lf 12282290311)) (node (lf 125907571875973) (lf 8855256905078282829868) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892547) (lf 9298239993616737894484) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 8781325797102559870990) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1140924421) (lf 3408193) (lf 82470351798294) (lf 1140924421)) (node (lf 62125695688721) (lf 1135030262339436640) (lf 62125695688721) (lf 62125695688721)) (node (lf 130305886822541) (lf 9150548926545760272430) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057627309) (lf 137999850209318) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5570207763) (lf 3187075) (lf 9076861025044543668262) (lf 5570207763)) (node (lf 100617327796375) (lf 1117002666804314128) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726246480931749908) (lf 9150503894947532996662) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007157) (lf 7674485120582419595272) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399830) (lf 1116979577060089886) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091061) (lf 9150449838557864919070) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 9150539933640156676168) (lf 1810525) (lf 1810525)) (node (lf 8121131113) (lf 9076437672385918910476) (lf 8121131113) (lf 8121131113))) (node (node (lf 1400875) (lf 1080969474624847936) (lf 1400875) (lf 1400875)) (node (lf 1035945575462789314) (lf 8265060173910305767468) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564549) (lf 137997836484616) (lf 7852564549) (lf 7852564549)) (node (lf 3195149) (lf 891790796242944014) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 1106053) (lf 3375377) (lf 1107963581577953294) (lf 1106053)) (node (lf 11745468587) (lf 1116999922857476160) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 1116987273641574444) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 137997836943368) (lf 15906676901) (lf 15906676901))) (node (node (lf 109960357789828) (lf 3178821) (lf 7305739397988488773654) (lf 109960357789828)) (node (lf 11216124835161333678124) (lf 1117024662070427760) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8707854107422429315212) (lf 9150666020136072118318) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167116) (lf 101158828245019) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12013723795) (lf 3441021) (lf 1062950674377408560) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1135019264605519888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330671253) (lf 1135007169977630774) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528305913909) (lf 666607514862911496) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14966579351) (lf 783720904101576748) (lf 14966579351) (lf 14966579351)) (node (lf 4362592311) (lf 9298059819944828796958) (lf 4362592311) (lf 4362592311)) (node (lf 8389369941) (lf 9298167929425630068808) (lf 8389369941) (lf 8389369941)) (node (lf 991337) (lf 675616913140924428) (lf 991337) (lf 991337)))) (node (node (node (lf 872488965) (lf 3178789) (lf 6789077440436839301140) (lf 872488965)) (node (lf 90673421184014633310388236) (lf 1135017070347386952) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729796874249) (lf 7084360467899201519662) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 1130533258238197772) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797105876965343236) (lf 3359055) (lf 9076861016248450646038) (lf 9887797105876965343236)) (node (lf 29140480991253) (lf 783720896249823248) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523155985) (lf 8855337974269622157364) (lf 44535523155985) (lf 44535523155985)) (node (lf 131957436268774) (lf 1130534360702631992) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 2080563219) (lf 109962102112272) (lf 135247849914416) (lf 2080563219)) (node (lf 8120705081) (lf 1117015860944044048) (lf 8120705081) (lf 8120705081)) (node (lf 135804653068487) (lf 7822320312737077985344) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641074869) (lf 9076473698983914684424) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1351717) (lf 1008901984982138926) (lf 1351717) (lf 1351717)) (node (lf 864796144030826654) (lf 9298113863140357341214) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376054863) (lf 8855446073854818779212) (lf 6376054863) (lf 6376054863)) (node (lf 139104664527037) (lf 1107962482066325516) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11074183301) (lf 3506477) (lf 7305793440084505690132) (lf 11074183301)) (node (lf 26941189349415) (lf 123151745400899) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772262603) (lf 7896071250339426730030) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 1130494775867523092) (lf 15906726091) (lf 15906726091))) (node (node (lf 43433863667727) (lf 3473755) (lf 7305739405685070168100) (lf 43433863667727)) (node (lf 134702591025301) (lf 864790088797028368) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085556937) (lf 9150548929844295155764) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695761) (lf 1130533262801600592) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 963870386419851410) (lf 131952334995472) (lf 891820485338775620) (lf 963870386419851410)) (node (lf 417835) (lf 7895990176750040891422) (lf 417835) (lf 417835)) (node (lf 8120868937) (lf 1080969471202017344) (lf 8120868937) (lf 8120868937)) (node (lf 7986798679) (lf 8781478916191355863048) (lf 7986798679) (lf 7986798679))) (node (node (lf 1368103) (lf 1116999922052169780) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 8264925065921484406828) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 1135030259721961550) (lf 942181) (lf 942181)) (node (lf 925761) (lf 6051198666989325418510) (lf 925761) (lf 925761)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 7305649325995941199894) (lf 10134560903)) (node (lf 855780147877691534) (lf 1117010363385823299) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306155323595) (lf 963865983540903982) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091627) (lf 1130537656955863062) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44533509398543) (lf 3309933) (lf 1071946878650482724) (lf 44533509398543)) (node (lf 93696104730989123407855654) (lf 105558351282192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134419) (lf 900819986267308086) (lf 14430134419) (lf 14430134419)) (node (lf 16175169744) (lf 630578717843881992) (lf 16175169744) (lf 16175169744))) (node (node (lf 221203) (lf 954852741804097566) (lf 1071971067906293840) (lf 221203)) (node (lf 4362575925) (lf 8264961087021922041886) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 9298239982621621616704) (lf 1827037) (lf 1827037)) (node (lf 1112522164304265398) (lf 1071931485487693832) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8486322024707295297670) (lf 918839882200670272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670170696942895236) (lf 7822284272944942678060) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 9150666042126304673878) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 7231862345302922264590) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3522833) (lf 7305793436785970806798) (lf 1597573)) (node (lf 15772016811) (lf 918844286085726280) (lf 15772016811) (lf 15772016811)) (node (lf 5436416071) (lf 9150539918246993887276) (lf 5436416071) (lf 5436416071)) (node (lf 1099008066820014244) (lf 1130538755527983112) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 9597722763) (lf 3162439) (lf 9076626829067826954262) (lf 9597722763)) (node (lf 1466419) (lf 1135043453861691459) (lf 1466419) (lf 1466419)) (node (lf 61028331806735) (lf 8264961099116549947444) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298226494919463764140) (lf 138002668585008) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220629) (lf 3383707) (lf 891820483057057840) (lf 1220629)) (node (lf 9076653869361651826838) (lf 136347495546896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364884) (lf 8265105215404137693238) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 112434676557187077582389300) (lf 8781316786604770230280) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1581215) (lf 963864889196724268) (lf 1581215) (lf 1581215)) (node (lf 4228309039) (lf 8855355976573503766558) (lf 4228309039) (lf 4228309039)) (node (lf 16980386013) (lf 963882476215320652) (lf 16980386013) (lf 16980386013)) (node (lf 136905775554745) (lf 675616916899020812) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 8707538824106122330132) (lf 2483134469)) (node (lf 130303739125925) (lf 963882476215304259) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614601) (lf 9297969756748374245422) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 1130485979371716622) (lf 15503777959) (lf 15503777959))) (node (node (lf 11610988677) (lf 3539279) (lf 7674593222366639472676) (lf 11610988677)) (node (lf 64324987297813) (lf 963864884028997648) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843434513) (lf 8265060178308352278580) (lf 62127843434513) (lf 62127843434513)) (node (lf 131407344877742) (lf 138001863475268) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5838725143) (lf 112161125400592) (lf 9076680890955053170744) (lf 5838725143)) (node (lf 136902151184567) (lf 1135043453861691408) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568553951430) (lf 9150485886046581620800) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040563618513108) (lf 9002749773083725561864) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10773348923200854310916) (lf 1116999921649516590) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11806208975238779568176) (lf 9298122870339612098590) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6375989279) (lf 9298239989218691383372) (lf 6375989279) (lf 6375989279)) (node (lf 1139548160517701820) (lf 882782499758440460) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1006706695) (lf 3457327) (lf 7674737328758622568468) (lf 1006706695)) (node (lf 61026184060943) (lf 136347495546947) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 9298023799943902789678) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 137998642249748) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938911371) (lf 3162467) (lf 7674728330355460833316) (lf 96217938911371)) (node (lf 9002857885867424759972) (lf 1080962874132037648) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329734856) (lf 9298167918430513791028) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129722499121) (lf 138004547862632) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1543675913) (lf 136347495456784) (lf 8707800059272789360708) (lf 1543675913)) (node (lf 1564861) (lf 9297942726354516951070) (lf 1564861) (lf 1564861)) (node (lf 991329) (lf 8265096213702441074752) (lf 991329) (lf 991329)) (node (lf 136905775538391) (lf 882780300735184904) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10847144912193109418018) (lf 100066497511478) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681079912863791333380) (lf 7896017206044386557996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 8265105231896812109908) (lf 1892581) (lf 1892581)) (node (lf 8389533793) (lf 9002677718788222386190) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 9076536757075279380502) (lf 11208351879)) (node (lf 1071961176664227982) (lf 1080987063388209219) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886871693) (lf 1135002771931119662) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639725) (lf 1130533259848810532) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44533509398537) (lf 3359091) (lf 828753594659766310) (lf 44533509398537)) (node (lf 93696104730988573316399126) (lf 1080969471201902608) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5704933445) (lf 8855337975369133785142) (lf 5704933445) (lf 5704933445)) (node (lf 16577896691) (lf 9076428662987640897544) (lf 16577896691) (lf 16577896691))) (node (node (lf 1810581) (lf 1008895937332641822) (lf 1071986461069115496) (lf 1810581)) (node (lf 8389107757) (lf 7379562407478526738462) (lf 8389107757) (lf 8389107757)) (node (lf 1827027) (lf 9298077857433082495048) (lf 1827027) (lf 1827027)) (node (lf 8121147509) (lf 5534662810227242549260) (lf 8121147509) (lf 8121147509))) (node (node (lf 12416491657) (lf 954868679756505152) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821735768226848834) (lf 9150449846254446313516) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315726437) (lf 9298240000213807661152) (lf 7315726437) (lf 7315726437)) (node (lf 3514795) (lf 8781388847497343172622) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 8781541969884674048014) (lf 1597575)) (node (lf 26941055131661) (lf 954873077803057219) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259986953) (lf 9150548925446248644652) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 1130494775330652172) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 3293511) (lf 9076689879462610255894) (lf 13624270987)) (node (lf 12282405043) (lf 819741997224149008) (lf 12282405043) (lf 12282405043)) (node (lf 100949364581849158054887438) (lf 7527136372163099492404) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584210991) (lf 138005084799024) (lf 7584210991) (lf 7584210991))) (node (node (lf 12147925139) (lf 3506559) (lf 1062958370958917680) (lf 12147925139)) (node (lf 3825655861) (lf 1080980466318344208) (lf 3825655861) (lf 3825655861)) (node (lf 7986667543) (lf 8855446061760190873654) (lf 7986667543) (lf 7986667543)) (node (lf 136905641320629) (lf 6789077433839769534472) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 15033958558) (lf 1080971124496269356) (lf 15033958558) (lf 15033958558)) (node (lf 516143) (lf 1008893184392675358) (lf 516143) (lf 516143)) (node (lf 1810645) (lf 1135019264605536332) (lf 1810645) (lf 1810645)) (node (lf 16712122552) (lf 738667307924226060) (lf 16712122552) (lf 16712122552)))) (node (node (node (lf 4630814725) (lf 3227943) (lf 7305649324896429572116) (lf 4630814725)) (node (lf 130304812884109) (lf 1080976071694614604) (lf 130304812884109) (lf 130304812884109)) (node (lf 936859236700815496) (lf 8264961095818015064110) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13282160193960349040712) (lf 1130504671069667342) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 918828891447050372) (lf 3375445) (lf 882795691481890852) (lf 918828891447050372)) (node (lf 93091568007182266614972436) (lf 819750793317302288) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 62127843418129) (lf 1080962874132250676) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856946225) (lf 1130538759554515012) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 47832447049751) (lf 5235040272) (lf 936849884542795832) (lf 47832447049751)) (node (lf 16711622837) (lf 7379472335485979164702) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553853078) (lf 7896125303430559924288) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298262528114529304756) (lf 828737101985349640) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 11611185285) (lf 98966985883700) (lf 11611185285) (lf 11611185285)) (node (lf 565315) (lf 9150666011339979096094) (lf 565315) (lf 565315)) (node (lf 14967038111) (lf 1117009263874179150) (lf 14967038111) (lf 14967038111)) (node (lf 1024121) (lf 9002902897670079692812) (lf 1024121) (lf 1024121)))) (node (node (node (lf 1543626759) (lf 3211569) (lf 1062930883168501780) (lf 1543626759)) (node (lf 91277957943850287122169870) (lf 963886874261880899) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551661581) (lf 8855337970971087274030) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478765) (lf 137998776008726) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95667109314694) (lf 3342691) (lf 8707755005684329529380) (lf 95667109314694)) (node (lf 9002857885867424645268) (lf 900819985864507408) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1080987069898653896) (lf 7379562420672666271798) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7583965233) (lf 1130534364192292972) (lf 7583965233) (lf 7583965233))) (node (node (lf 188425) (lf 774706001822973982) (lf 936857581124190278) (lf 188425)) (node (lf 1564851) (lf 7896017198347805163550) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 8265105220901695832128) (lf 761931) (lf 761931)) (node (lf 136905775308983) (lf 891787499989942280) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12282355879) (lf 1116992774085738550) (lf 12282355879) (lf 12282355879)) (node (lf 112713432342661) (lf 7379517379178834346028) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 9150593983432754987092) (lf 1876131) (lf 1876131)) (node (lf 8121098305) (lf 7305586271203111387150) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 13356032135) (lf 3506491) (lf 828744798566744086) (lf 13356032135)) (node (lf 62125695688749) (lf 1117015860944044099) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306155323533) (lf 9298113871936450363438) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057823917) (lf 1130511269750145062) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10035389090457605750792) (lf 3277175) (lf 9076680881059448520742) (lf 10035389090457605750792)) (node (lf 135802505339063) (lf 963880277192015888) (lf 135802505339063) (lf 135802505339063)) (node (lf 5704818709) (lf 7896125297933001785398) (lf 5704818709) (lf 5704818709)) (node (lf 16577880243) (lf 6789041405042750504968) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302559) (lf 1080950779504255006) (lf 9076870070726705397868) (lf 1302559)) (node (lf 16980123837) (lf 7896071241543333707806) (lf 16980123837) (lf 16980123837)) (node (lf 2056403) (lf 1135017065582280776) (lf 2056403) (lf 2056403)) (node (lf 8121147497) (lf 7305550241306580729868) (lf 8121147497) (lf 8121147497))) (node (node (lf 101166211170440) (lf 1008911880586788928) (lf 101166211170440) (lf 101166211170440)) (node (lf 118210990497927) (lf 9150485875051465343020) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852630117) (lf 1130481580922486792) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 7674593210272011567118) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335443) (lf 3440927) (lf 1071934784022577166) (lf 1335443)) (node (lf 59926672416781) (lf 1080973869248479299) (lf 59926672416781) (lf 59926672416781)) (node (lf 4899512329) (lf 9298167914032467279916) (lf 4899512329) (lf 4899512329)) (node (lf 7986798663) (lf 1130512367516958732) (lf 7986798663) (lf 7986798663))) (node (node (lf 42332338626571) (lf 3440973) (lf 9076734915458884042774) (lf 42332338626571)) (node (lf 16308953267) (lf 1008893184392282128) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 8855301945472603127860) (lf 1712209) (lf 1712209)) (node (lf 7449927759) (lf 1130512370469748792) (lf 7449927759) (lf 7449927759))) (node (node (lf 14295408773) (lf 98966985670672) (lf 1071971067906097200) (lf 14295408773)) (node (lf 8120639543) (lf 1080981565829988368) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038389123694614) (lf 9298239977124063477814) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104933028053) (lf 675614717875765256) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1351843) (lf 878307492130979886) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 7896161313535881281566) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 8265105227498765598796) (lf 1826911) (lf 1826911)) (node (lf 2056427) (lf 747674507178983436) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221568645) (lf 3375405) (lf 891794094777827348) (lf 13221568645)) (node (lf 1062952877763674252) (lf 1117004865827602499) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1663051) (lf 7379562416274619760686) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 1130534357884059662) (lf 1925227) (lf 1925227))) (node (node (lf 43431850270727) (lf 3211609) (lf 1062939679261065252) (lf 43431850270727)) (node (lf 134702322573461) (lf 1008901980485435408) (lf 134702322573461) (lf 134702322573461)) (node (lf 101553901350691461298487368) (lf 8855392017465150701620) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7584211025) (lf 1130534361642156102) (lf 7584211025) (lf 7584211025))) (node (node (lf 118208171532423) (lf 117653516083216) (lf 1107986671322595384) (lf 118208171532423)) (node (lf 499755) (lf 8264916051025648255006) (lf 499755) (lf 499755)) (node (lf 794711) (lf 9298077853035035983936) (lf 794711) (lf 794711)) (node (lf 8121147447) (lf 74773770403848) (lf 8121147447) (lf 8121147447))) (node (node (lf 15369281669) (lf 1008905279020490804) (lf 15369281669) (lf 15369281669)) (node (lf 1614019) (lf 7527055302971760164908) (lf 1614019) (lf 1614019)) (node (lf 15101321425) (lf 1117010363385823310) (lf 15101321425) (lf 15101321425)) (node (lf 991345) (lf 9076734909961325903884) (lf 991345) (lf 991345)))) (node (node (node (lf 4764917767) (lf 3391797) (lf 9076897043945958047764) (lf 4764917767)) (node (lf 131403384971431) (lf 1080980466318344259) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 7822338317239982850094) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792429613) (lf 1130517865746268182) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 26939175854093) (lf 3260777) (lf 8707800041680603316260) (lf 26939175854093)) (node (lf 65424767508519) (lf 1116992771199516688) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430150867) (lf 8855301946572114755638) (lf 14430150867) (lf 14430150867)) (node (lf 16175186156) (lf 1130538762775740532) (lf 16175186156) (lf 16175186156))) (node (node (lf 466965) (lf 864777994370547742) (lf 1062958370959196230) (lf 466965)) (node (lf 2056371) (lf 9297969747952281223198) (lf 2056371) (lf 2056371)) (node (lf 680011) (lf 8855446067257749012544) (lf 680011) (lf 680011)) (node (lf 1117028513516142774) (lf 8707800026287440527368) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 15503646887) (lf 900825489529700416) (lf 15503646887) (lf 15503646887)) (node (lf 125908377247941) (lf 9297978762848117375020) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 9298276022413756923988) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 9076473702282449567758) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4899086345) (lf 3440961) (lf 1062931982679670806) (lf 4899086345)) (node (lf 35737416605713) (lf 1135030259721961539) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854109071898132676) (lf 9298122879135705120814) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 1130533259983028262) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 882806686598234160) (lf 82814444134824463330082835)) (node (lf 135801968418967) (lf 1135017065582231568) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470319301) (lf 963870381587415094) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329415221) (lf 639585920856735752) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10551960982613777399822) (lf 1116999920575774750) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548461) (lf 9298023791147809767454) (lf 1548461) (lf 1548461)) (node (lf 6510321749) (lf 9298113886230101524552) (lf 6510321749) (lf 6510321749)) (node (lf 991349) (lf 5534689831825006821388) (lf 991349) (lf 991349))) (node (node (lf 3154485291) (lf 1080969471201927232) (lf 3154485291) (lf 3154485291)) (node (lf 963880284776317062) (lf 9150503889449974857772) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564517) (lf 1130504670667014152) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 936826793187737614) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p38287 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ca955c3b905c64aac96c92c7a58e225a97ec18324314bee23e83e488f711ec236857a8a4314842bd52f9830649da97bc24501ad4bd60c580d4a5e7015496852f18de60d8a977c183250d234647f88d10b994bb628482c70e694bae04780d6a4cb188493252e98c8a1a2a973c3b7005a0f42972c51125c70b640a452e18dde1d7a96fc20f06c54b7601692b6a5b7066c31082e303a54b660cd862303a54b5e1d6828aa5ab092c0e852bba5760202969c897258e0742968c3b90c3e144c1f952cf8f0e18e2966c15d20714b2e09983f2912322b444852c9858e048a963c8cb10754b162b8847ea58717bc31c52c18c4a1d9c95fc5e10d5d4af692188d8a57700a481c92ad82d64ab295cc24d03a14ade1db85fd09ea0f4295acfeb0a6f060c0a345358a6a15bc29b51cd80ee4732959c4df0a654ac637786090bd54abe27b83d08d5b0efc35652a585c64a92956c02b004e3e6a955c61f0a3a0fca3fcc8cb0ff10c3e315806b08050c361868357061d4aa601c911ca54f015c04580048557066415552a583361cca951c19b05be074c927863aa543066c12581d10192201641b88f510094a7e005800702851ce600381448e67186402e81d287fb1bbc3c7876285af0f041fe42d380e210020a5c2d706a20b4a0a3c14b0026051a348c7390ba61cca346c6910ba21a3294ec909108b23b4422529b8e0a1c1c6aa4849910a212294cc6170c714a5e0ff8256a52b18340e25293860a0bec0f952918a0215ea947c6ef0e614a3637786090e614a2e17b82f306c53eee0518fba83cf0e8c1d281e6a5130e84183528782020512941c4af25054a1644e890511514a0e062869920354a0625784bd096e364293fc87911c543e630b861921f106be0cc802f044206ba93ec101024549ee09082d0a4f319143475277811e034a88ec08f016d1d96080808f00451d863b085db0ec9446e88e911f0d66446a93ac1a124e718b40f35271873a4702937c3bf0b1616341f4526d85d2244c435c8fb10d549ae2ed8736a4d3138437d5219811e0352893d219224d499e0d182090045499616f81d2a4c700542f552618c460fc61dc83f0a2871e043c69142a4bf0ee403083f2a4bb20b4478c8e911e1496e14b8362a4b3068431485eaa4af1aac3fa4ac9a4ae2b4c3818ac8a4af1c143838b1a9053020441488ff0fed495647a8858a4a718dc928c1d1249f1aac46c48b5919622d242ac8fd10a9493692188b0a497020444788fd0fe94836009920ca493081c13348bb91f622ea923c5eb0f3a1bd42bd41b3833200bc2fa81b2a48b0edc1e743ef87720fba921c8fd111d49060cc81aea47f019c043523b8f3a48ea91ec3b70be6106c1e7523b8de215ea155c2ab0bea00cc0d852398be6107431c52378e5a1eb291ac4410b02116a919c4b501e948c62c983d3090148be0b28391025a05f2916c165072a031c0bf522b89921b9a231c7290e3217aa22ec45d0aae118a914c7b90f6e37b2913c7b9176148969128d5f0f72358a912c7c70f7a37ba3d7c5990f5d488e3cd87ad0f5e1bbc30185eaa44301241f147e3800a1f8c3f0521f8c96113290ec09308d202da90dc0752435205e47d8816a4370f04296862b0809449e882877b224d48663c687772219485e35e86130c7548562fa81ae8a0b13fc282857aa42718b43cb52118c261ae431d520f83060514906c01901a947a62c881968007000c00091e8a4170a7c1b15209852e0c22902c183240a034a903c0490245481600c8144a40723f446c5201820205228ffc3bf033e012c01151fd89be15ea8fdce3f0af547e68f888daa3ef10ac8f051f58c1a012c1f2488d919622328f9c1830286006406951f191fe20a28f7c18301b147b60818362a3d704048e8c0470596048a418c18323a11fa63f48830a3d317cc31c91ab07a1230647488c0a3cf025c06a51e58af60d540ba43ff87820ffa8f1d1bb087147861e08400a3bf189c3178268a39b0f048e651dd8f8a1eec61151db836e008a8ecc0190299475e1ce83b4a3ab12548e9c7ed1041474606a80190285473e32286a6a39b18bc20051cb8342079a8e4c7050e62442a8e3c107028547160808142a387047c08c8022a383081c13651bf8b2614328dec62b23770f0420251b9878218bc20251b7834218bc0f347ff91ea1ffa453c90f114d239647a88e4a36b46d46f7867d183d46d633c8685183546ce2c7837d117b1e6c3d748ad91fe22223f6c7ed1159210648288408fd71fac45e51b1911a232c41751af86e6465a8d6c3390f2d46ae44488ff11b546a63228688a34f218447d8906a34b081c13451a3840e1a0c0dc823aa343176c2f086a6a33f173c2e886a6a33b18943af48eb8fda23aa8cdc33d05d146660d181a506c5465e103823e919f233c57d827f17e9465603680d491070e1c441480d8fda202c07a47ef8fde20328c9c1b506f208e28c8c2b510fa217e482885ea31f0f0c1e2857aa31b0a5c555c20706f20d8a467c281050a2aaa441c29105d11ab630483e68d5723f441940db8d56176435640d981b2004406d47f18fe2220a429c7f110a51f7e3ef88cf0b99462e12b8915109f23b4427518980f207e2425c90f1095461e0808022a30b137c2874903920a240a8c1c06501a9460643d881b921e206a411c8cd10452436487890ca2ff027411f517d86f208ea8bdc44708fd) (ReplayFast.packedGroup 6 0x1eb63cd87ac8f571e6c3d547a98f361ea2201c3c108050a8e0d282a289d70f1427547b18f361ec21f2c3bf07c90f861df83e091c718ac992488980ee46da42cc3bf23e9101602d80611fc10f3e23983e484870d741ac830881930f3c86992b500c242bc02d8feb0192090c0338405106220f60a0883383ae0362202c0c9079e434c95a805b1fd6483c12143d189be14ba1e7d0690192090c03383d103da43249b4815f207200ec86e921b21ca185431783c1080a144408081a1004610b486785f3080e18e446d88d911ba23fc47e88f5111223cc42c83cf0e9a0b6418d91b7238a0e940b588311f36083412290bb1fd609b404d80df08960a2c200c6b10d4d0f3e12183d10c5e0f040648067080a14a4291921b21ca07b4864936902be40e408081a10076008c86e842d219e17cc1db84071cda1ba437590e302de15ec22580930bd63e6c3018031079d0f4686e80c9080210b48678407215e18640cd824300ce4d1491c903911b6236447f88fd111220cc41e90c907a200040e882452176092c9b98fea907b4374064842d219e17cc20386190336090c90d90e505be4d0c0e78059048a47bc7f54401a15e0f04064824300ce10042ef862721c2238c86490dd0c320f04064824300ce20f47f5934f219e107491c934511b640e447f803b020222249b8802291c703241218067254d20f6064824321ba18640cd806700b209440e8883d10f2238c91c931ca59310749a25069848643743c687770f02432487290e30a5a18ac17d83fc87a3090c08080c9007643742f983b707a1074e30c819b262e074a187c1012591090e187936a847b08f41a98242861f03240f6830e8e6710b48f0430fa0d2032486e90af0336186402e92b500d64dac0a9903921764c4c399883d10f2238c47c9311061e4dba988d0dd256a18640648407085a433c2f99310a6274374064805d256a01ac85d861903360b8c872862b26663fac12581d1107a21e447191e10192437421693132472433a999d2b5019200ec03590dd0c32066c85d8087080e10b486785f3266618dc46d88d911fe23f4444883303a209149b9c0d726e3032401d90dd0be60edc00c808f1f3600c41e8c3d1256e13b496490e2a6df478486e862b0c4e439487087770d7a1d342e38634861f0f0418780c8a6db01ac043536ba0d20564864430f8a22145c18790e4a6d318bc064936780d6478211bc23706c54abe01a92aea6cb01ac9afc62723c14d5e30a931725494ad698992b4a6ab191434352fb82ee065a972c303030a050a901c61725ca480c94c52b5a1ba434c209861721764d5c9aa90dd21764bec83490d30826066c30b83b925694d5e47e88d926714bee86e90d308264d540a98159111e4aac81c90c90be217cc87290e325da433a965c60525f5223e0cd861707724a6446c88fd1066223c96581d2a31b0e848c65355a1ba434c06490af00d24d54203840b26394d56857935f26aa07b40645355a072434c864815920d204049aa88971196238485d935721b94d8e32286ae860b04041825361854a048a9afc0c9215e07b40af90c8a6bb060c069535b90f220f29acc3a5032d4b960cd83b91066223c0e992e507e54d5e30b9338a6ab032403490dd0826185c1dc83f325a214448728305860a05229a9c03b247d4d462248484a4a3066c90b824d24a14d3e064803f269b0194043534b8012035a929c19b049a1af49295349a49e18da95ac833111e074c0e883f305b2092c28892b4a68f1bbc3b35345806a48e48d592aea6871de486f9317a49e18e2907c067241d4c469998636a60b10f48f048b9920a22e2976c78f25d94abe1db85f3255d4b4e1dc9310a52348ec2bd810909d5141e2839290a59b0edc1e852bb8336074a956c19b0c324c12939c37d06c5032606490ba9e57066c98a825125a5200606e80808ff701cc0d0830524e5032698b8f2b259a144495d90d30782437421481f5034201dc0ab90690a5a0be487291b70c2a1ddc122815d207204048e2817703063fac02780e301924ab404040c9a1ba1fec3fa887911fa238c40092390192433c044804900454c4e3c390dca577437421483b90c2e01541f9888f11fa05743fa9039257603a498952cd9e564c5c0fa92cd02ae41a403982f924014ae60cd92b8a683186496a533f812615ea99ec07123754cee2f986130d7a18da99cc6d30c754cde0748080a66b17c43be9298a5db1bbc30492eca6671b4c86e53318c8e15ea997c23106c54cb603b91b8a4ff1fec93f8636a65749fc3fd53298bde1b2431b45218a4e1482993c83d0b9a21e446b532387824c8a992c3c100ea14b42015323880e1002332c8fd100117e610f85f908ae1992990c85505114c7e0c18144a63b433c98dc03f010d21be487886f06994b560cd92d4a6331bbc3ae5317a1920584795530d8a2a4c3298ac61b09220fc2986c3b90c464c3416e92d8a62705ac7cd53118a2a0fca987c75706194a9e0af903924cb00ec043480380c249923f0c62300c2066c1dc808b04964a9c3f387e50fc221e446588ff113220ec40183f303aa04dc06443e7877e0f9a986d2c707e54c2e2ba85710a5d215642a8832a6130d4c13353078072021a8ecd1d901a54c1616e81d2a5f70efc02292faa4cb4b4496390df833649921e7c3cf08ae437a332c6410cc94c0e2888760a603060c06a52ff89ce)) (q (ReplayFast.packedGroup 6 0x29c0418407019207cc2028fed216242f444790d5085a2bd406683fd116a41ac858888f21aa2bd407380590196022c7ce816b02a640ea1fec6650c22188487582fb07fa1dfc874466581ce20140bb8145250e04242a5854f0a862c4c58e848f8b161432066c4071fda42c485e888f21aa020c57a824b01ce0164247906b0dae16f426188b10cca1aac066812d0399223e02c91f2891f020c45a8fed15ea42c485e80e703e620140bb814706622c3a202c0c9014e07cc2028787080e123c47d8fe11fc63fa402e86190daa171446c924321ce223a47dc0571f8e42a485686d5091a40ca247c083080e10b42478fe11fc63f9c02e861911f617cc91c8fef26ae074c46f86271fe60b6446083fd21563fc2247d0cf2152123c07387fea19f015c30c92c7216e17cc91c935703a6237c86282d9118218ac1fe90c3215713d42de81330aa5101606480a70f0e10127cad2690daa4a82202c1f3080e3e548558fe11fc63fa430c86d5080a171447d88d90d56490c85d81d1048a0b647f792d125823fca855cfc7215242b436a848d00b640ce30b92b49f8f4b1c86790b89f2b020c0428407085a3e547e88fe11fce18642f992c91f8e040490082d90652074c09184ed00053e5691a90a921561b542e288db115a481444290331f2948d69639235216d4b1e93486d50d5618f291ac61900b217cc91c92c903a6236416c86ab24d2418c9009034a1cf101c2f98fe7085a4b4c7f450dd82be3f1a867d0cf2167490c86e503382d640ca247c48f2376189c85950dd91b24c527f5c8e126292bd624791bb0c4e439a45ac61123751ffe36885bd098622d42e240a78192029c86e87ff15ea3f4403490d31fd2017c0f68fed1fca3f8c30b86d525e6236492192d295eb032405390dd0ffe3fac03490d303da48d42468af502b242d208dc11b02194a562f887830c7148d60ac90c6a40b00c491a4feb80d2434c833805b091a07b496345fd8bfa4b3257ac0e715e91ffe3ff80a71fa23f8c0648feb01da3dc40a9906182d63f1a7f5c0a721ba4aac7f48fd10a2a2bda41bc13307e51ffe95590dd014e03247f5848d21aa42b494a90e121723e6430c92690ffe20dc35588b311b2494c31d90cd007e48142a784c49fd7418402b81f315ea039c85e90b92152185c47a8feb219e232c86082d92486431446c862507fa430c2f886d10c6d13062608637089e4b62830d067091a418298ac6d10b894c4e28b90c4a6232bdc0998ad68197092c065480581ce201286ec0c925564372986c03f26d94bce3c685c4a5b317b41f252c7a0ca41ac83186170f1a1b5495ac3f124434af42e2506f8a2641ba830d06100b2419c9109062a56315bc2e1489191220fca86dc5150a2e436a31ec8d90b8b18f42e2863aa1b3123c24690d8a55f142435652ab80d60ffa47fc77911fd4a9e224809aa1c70d74188488b8fca20ea053d23f007200fc01280670192438c95380a71fda3fa47b88fe70c2e48d445688db24a61b547f140a7a54e0324033923f007e00e487180a7091a2bd43ffc0e701c23e5a053c02521aa3e6486680e10116114c91a888b0ffe029a953c06707fd4a8e8d59252a543493c92950e387fe438a94ad0d51fd242b485c90e10c3249a435588d90c6e494c2f790cd2596435a948c61707e149a602c9340a4c318640e848b5916a2382929c5f30c6d201602c824b03a2201406652518daa1b0c8734feb9fd648de96390baa46b114c91e522d8f321bbc3cb503782be40da910c6230496487e8728feaa42b17c43c1863ca40b113c2298455219a435c8fac60507c947ce8678623049643928dbd1a10eb9032e065880503a1439644c935b03a1438e20c840f2199438685c86d521a94376211840f21a9434e31784029e57463c94847e181be1f82487c625268d241602c92a091ff186495148fd8c32494a47dc61924a123de30c933891eb186c79548ef80c24c32476c06d23e523a60369204906301b441848d78f3e15ea1e7c3bf079d0c16039830491ab104c99a45f98d6e17e2469c05325a923361df92b09197018495548c983324852463c79b246d228e251923482f305940bc417f82ca05fa0d6c199035906c60cc81b0879b0edc1e64883862a220a0c0c165030105f60b2817c82f705940bd41d5833607520e6c19b03990fce1dc83f283a3066c0e841cf8336073a442c41d255d20964428824901f22144074879919a228a40cc8cd10311f9e43c87e68fcb232c3f248979196225a450c8ed1141202e476880a81ff23ec07f406391f6018a430c8fb10c121c648288708fe724143f947dd920a1f7244ec90511391bb648786ec90e7243c4394867921e219a462c8e911ed22ce47a88b28ffb23fc3fe400591fa0012376c8ef0dd9173646b85cc918723542e6487791a617322b2c8c90ac921d6463856490e7230c2b24871918a15921a6c8770699204e439834c902321d41a647f390e20d3207fc81301fd1f7640880fe80c71fcc03140058fba00123f2c7e500091f9e3f38004a19f188c030848d07e1432602d9314a177018496c50af882a4bca169c3c105a5079e0d081e6a0d3067c94a50398f3a49a20d7c5fb035d3fae03092609f370f0c90f47af8f361eba736c5af245923ce1df92208df71e7437d421183460842226c3c3089907160cf81c487c70efc1f143e9877e0fa2328c79f0ca1) (q (ReplayFast.packedGroup 6 0x9c04080e922554a8602583e6a4ff49fc040524fa2e6049c2148f6ca47b055c8535061824e3db40a79060a46b07a48a0521f84a24982901c10123e7429c8dcc12702ae3db28dbc42b079d46c628488d522f143ae0ae905ca1d303a47e1808f02ae429c873c06d2601439602492ae879f01141e750e188be228443a50dd82d63f0a86dc61d2571435e28891baa15b107c8aa4ff19fe242b27f9c61d004e03747f950d5888e1942859c06d26b942b60b5905ca0c3060c853503b830601b490c50379fe241727f9c2510102495c0e84ff1824e05747b64f95a696021a017c02f0436490257ac05d05ba4aea482c6d30c6913de2b385328913173c8f0430fa5aa493c91c42aba3e2236c31b4127824e12248b18ff322e643b4033912b0c2e104c2fa84f7061e45043c6863903e6236c46c81a1115a47c492182ab20ba04040438f9522aa0efc218802322da241415282ad024614248bc4905835a06c410d80011f860fc4047848d204513de8958025007e00ec01c915520ba3f0c27b821b12090c3e2fa84130c2e019c895808703da43f40308ff10f0245e41879155086245b436a888f15ea18da187d03709da13dc187905ca06f00dc2fa8905259a221c45686ab11b6074413b86369fe30184209861700ce3fc49019155020240ea7f9c48922c6049c8b98ff303de45027f9cff303d643f27f9c03d0f1a104c03380611fe64174080808724063fc42f991549fe700f430b878d0826019c9649155010e3fc6030861700ce44ac218916d0daa223c2e28af5a04623649218ff10a220fca244d12b0912009401f803d007600e48aa90ed20ba3f0c27b821b22e6241620e88c88913049c24490230782019c895890521fa48fc203842d085e45548b9916d0be6186436a86371fa2236c7e188ad011e418444290ed20ba067c8c3490580ce021c0f6914103420f04033912b080e10b4217915522e645b43c686d50b8a236c4568885240a41743b28fc28913049c89580b9247e101c216842f22aa45cc8b685f309121b5487e81ed22821e342e288db115a47c4442905d020207ac7f941358d7a42ca093d17315ea458c0358135024e3f0c01c890521fa021c244c4070911241648290a695eb429c09a902300ae145457a90fd22e607b40f586170826450487683f30f1a17d481b4af58a2a015c895824b22e6188c20990e507e5224e3c69140826b049c7e190a7026a43b48568407112643f40f6914122e61e342fa8af522c6017c28a861707e640de95e929895eb0684203808f00ca00e41e0842d206e4554830861322ee3f941328af49127101c09a90ed1126458c216915522e640dc30c90609127017404780650a2a188c1f9889926b6224a856c1271f8601949834a9b8a2a103c1f9413583de42b2093d0a7024e408c09a8a9aa19700f40434a9b80ca432a496c03d04792326300924123624b323f0d2bd07e504d60939023080e0194853912b120a43f40ac914103de43b48b9802f043617d430c88c9104e47c409a88db22c618dc21786d522d9049e853912b0116037c09381770fc243f4482c1ed21591f86895890508a718648b94127a1aa101c89580df0116429c02b845322c614d428a8159153a4504093892d0fc207b487e492d805e07bc8764453813a10b4217915522e645b424183b70062114c902892d1536221c0938004a1ab44ac06f90a721aa435c57b854302b24c4457e83312281435e9559163082645ca86ad0a70a6a01ac865c0870076054c82e50c786b208fa244c42d085e1222859d35f22ed42b60ac9140a0df0064091506b885e021a830c0370bea18dc46d88ad23e24914920844f04264aa281dd2c920b940de217916d0daa44aa244d16d22aa408c244912a9fe743b47cac037259a06c42769360891318647ca4483890615ac2444ff18d5622cc85d801925c504d6311806103360ee43559243116642ec1f98089026a00127f6c62300c20934245921e9167188c03086ab11274bdc0e844c18c2e10441f88893248622cc46c84c09fcb099431491ca9fc314548374fd1a546481257ac02301a60a74332c3a30615032e3b384e90dee0432053c665014e032c06481ed15ea3f8a7b8c05f25a52bd67f280ed1ee2057c83047ff8e2617aa332c0a7019619947e881ed02b23f92332c0a71fe2032c0f68fe51fda3fa43c686651fe6144c3cb8b208ccb3f9418290dc814f032c0f680a6898b08c422ac6491fdd029e22a805b0192123406580a7080e131407390bd1fc2185c85983f0898b1314865845501921234065815920d62c24289815f21d60c1481d44c58192115424680a7080e1e1c3ff44c38daa1aec8604455819607b40658069014e101c06484c3215a18a48dd90d521c22bd42e288dd24aa22cc0348629237642e407390c7080e115412292d688ab18a48dd90b901ce431c81b816b1f3216f4262845526c6435a261c0a7080e03247f890d52172438457a80e70b8a237445984c30192039c33250d9841e17aa867c3a925f542c68d585c4a15b46e486c50ab8a2e1d32833c50907d140ce2ec86869fe3032c03491b89fdf02441084fe7a1b6419a7f0c78d03da42d27e3d1ab0c653e7631291b699ff142c0914af5a1aa1e3486348fb88a248f245ac5b50b8522c62c685c2900b2e540968cfe8ccb14fc584440580ce4a1a1fec6272375033602e92ac8197) (ReplayFast.packedGroup 6 0xac29bfc2f926fb01cc8e2537b8dee41729bcd37504ad4dde3f9886905c94dd64118850a34f469c159537383ae09a29b8c1c703e54dbe30586070f614dae0ff827704514da633093638b121e929b0c38311794d763f888a4a68b210442f9344a6af0d1c10a82b2a69f110422f534584520d1c15a53438e421eb29a0c60325d14ce60f09288a6671f9446153258cee19ac2f5524f8702493a991c3eb0a5d4c7614b82d0890b15c4242531783ba0c1a97ec38125df163c3d652d988821162957c2e924e721ac40f524f8b1e45e291ec60907c948ce271810ca4074b2c28651f38b5e031c0c051d9836a0b3a8dcc4df0a6146c63dd87b71b09461e2208498a2f319ec45e517380ea47128b6d1d30931458e312875ca2ab18ac16b451b818e16bc3508499115222bc3f68871104a24540c0851b0f69450639f874b1bcd44ae8d382b4a1fb0d6411d50ed8ab6117a875c29110dd43a643082b4a1bb071c134485390a622ba856c62b26cd242e43c890aa14f11342bd50379212228422f502390b208f47f8c04923e93fae30187310bc21a1a7e1c1d704cd3db603a83fe9127028c060827502fe48cc42dc80b104120a603790ac8c7701b48c34453820247fa146c62303a104d639a872f052e49ca093c873116e13f2028c24505b200be288882e8057114c31d81271eda00ac026805100a6015485390fd22c618a41328889107a46ea015d037005e458c31d862708a601c499181271eda00ac7e18027026a1fe4146912a826b45cc42d91550be600bc8b181350c76189c229807126462384414485b824e3db40179163026a00ac7e1802722e618ec313845300e24c8c2fe842b22da3fc404087f91fd500ae01590ed008e067c1e0845300e2023c9018022826b45cc3b48893005e458c31d862708a601c499181271eda44ac09a88e10ff20a3401390dc851b049c8118f6c826b45cc01590ed03d243f430c912b005e458c31d862708a601c499181271eda0a343fc885b026a455401690238102408c0748fc290b745cc31d862708a601c4991802b21da049c7b692530c6e45542f891790a124744080923c851b45cc01590ed03d243f430c912b0586011c01791630c76189c2298071264617f441d885b25760b6419d83a90da6494c8aa842b20d245b41098ff10519417608182a2905318e42e286190d6243f4132924e805f049c7b68829004a00b4014802722aa41747e190e922e6185c0938f6d082e20a4012802d22aa00a482e80271f8643ac1f988d90d5600ba874c02b21da18340938f6d22e6105c30b90e8a1d700ac876860d024e3db48b984170c2e225c47090e9a1d20b0c8d892aea1d300ac876860d22e6450494a92d89053049c7b69173082e185c41487f50d56490c01783f2a0c31da42e24fe580de3f92417c18300da4762017c511005643b422981271eda20bc83090a7005e07a48a0815b25de4172017c45321fa42ec16c8147240200ba830c1271eda05540999141217607a487e482f88a601bc03690fd214e04cc85d482988a6049c7b6808121d244aa015c02b08a601b48f9402fa0c24172015c1271eda45cc4179163082e01548758fc3225600ac0748829005d43ae09381a708a643ac31d482f834e114c31d812700e220bc7e190eb811e07d4856c26501ad408e22980712372429c97e8452905f45cc31d862708a601c499181271eda00ac0d3912b01d200bc0fd81f5105e3f943fc82f901020144853481184ae213c4084ff1824e3db4077912a8bfb01c49af414d8306053227dc4fb0bf920063f6887488a742b40938f6d2046013c4009155005a3fc404087f50d5643ac87e845325aa44aa229d0eb08a643f298ac6190f1a48e2988c5e10e693fc681181271eda03747f850ad824e3db440090aca60321bc97bc83f045120064008ff19fe23f0a96cd17905961424957c1c5016a0fa2400d037009243ac87e9023024e3db48b9861925b24abc8bc85f108521e0440092e3a65618e296cc40721d643f40938f6d204645cc30c88010fea1aac469912aa543183495050eba1d645ca96bc36325731bcc15150eb824e3db4895902301c618ec314804f21d6458c03b93232572455401685f301021fdc3fc88ad11c24b34369854b0b894ae68759163024e3db4811912b01c6013c31d862900ee4c8c0938f6d257202043fc88e1026a1e1c2e24135826a1b54215916ca57318ec31480772646049c7b6802b004e43b47e181e90c1a45048db916d0daa4ae291ac6d324a543ae0938f6d082e185c811804f2256038c91a87f524863dc4853807307e6144496b914105f2480487552d7824e3db48959023009e038c20b92350ff223843c686d30b894ae695c9234a5a714a48dd5235824e3db4040802b02c248d4876402f8bea00ba963c60d00960fa295ec0931f354ae63c687f911c2171295ac21106c54ab635892f2a5470414275524f81b618ea8bbc5e10ba21cd231dcff11f86493c8bb91730c7643b489582ab8bea184c35e82ab005d2006013804f100118ee8dc90a7024e3db48bb863b21fa014c9278ff11f863fcc81192a30fea1aac8b99261048a47ba31dd17322ee18ec35e912a8c774a8c3fc88e1249e45dc8b986130c761e3491a52a3a372429c0938f6d25460134029804f21fa408c0c181271eda05740b0905d22820be48e252a3a49e049c7b68ff11f86)))) (q (q (ReplayFast.packedGroup 6 0x53e625583ed092953de0da81f2a9eb0e540bf54f3818a3512555c2991555534e06894d29217242ca4854f1823a4e9aa77c1a7059953b60608395291953ae93b80072239532ea6585eb03fe26aaa74d1070f46442a9cdc173016a4e6aa73c53b1bad53965b38d010b5e2d9ca5a817ea9c70c9c18d8d18a9c30f4c241527b86f649eaa48c5890cc25242a6fc4db28795376322823aa9b703045d854d984f20a14640414b836a052aa6bc3d5293553561ae835321b1534e0678022a9a310ec2388438a99f343c0978b66a99b0a6c37d54cb932226542f554c994da29c42f554859b8652145d854c7a93652e41f454c58532008aa61ce6d072a4de2a5ec27503fe0dbc2c48661014651ac4238879297953062c389030f4952fe45094bda69e3512a5dc59b02e952e6a4d8007007e46ec21d54b7808a10f286cd19921b20d8aa5acd0101862d9aa59c27904fe2f1aa58c071087152be93982eaa95b06d40fa54ab85360d8aa54c3bf078210caa53c0c102fd5296a528c6901862d22a52c0c1018a2e5aa51d18f24cd52868c083aea93f01141f4549d8032052237ac6f50bd5526e21e843300d646eaa4cc0950421525e06185af02fd5256142827f1835524e0908174a923028c9a7c4a7269d1386270850aa8d71984a35548f814603d286ac20b21a952362d5817ea9170dfc05a823ea91303040968178a90f0dfc05a9196a90b030c0bf548390f60ebaa40c1a703e551fe1d18362a8fb2094a1e547b826e16ac0be5479837a07eaa3bc20d1f8551d6a2d8268a8e717aca3681e3061151c63cf946f8c920d8aa36c7510eaa17aaa35c0a3045151a643c8846a8cf069c14782cea8cb516c36f546384ae212c43d4665852e1992a30c1b503f5517e1bc81c328bb081c11d545b8d461a942f54893872a224a187c619061d51262cc945a85db102c17654018c325002925c41524954d5e1b593569fe701647f9543b8b2e5122a12c5f128492ace13c8ab2a75f128c9d753cf8b564f3a8ecc37923b12a6e02f8a9aa63f01b498f521f80a6487a464c03711914b5602c92d481ff059c07f47dd82ce1f72a16c37d28750a36030828c89f7107c96e4035806a13ea969c62725a54da61b79368a2871ddc8a153e18c0e4f8215fc2bf2859419e3049066a71b0ddc9c6539d8b3a4e72869c07721a541a60259068a8b71e6c232857aa8b321649658238a8af077403281f4a8ab047c0ba545383ae4a22a28c7510eaa4f2aa27c58d0996170aa26c36904fe0ebaa25c15720f5512609087270a1d511e103837f047202bc054802303b207caa22d4430bd61e7414d8aaaa887076c35291a4a88305fc42d80f6a87f16ac097817c9f870e847e1543d888216142b2543b8e421eaaa1cc359069e19f411f50ed896e03d2404c0f5100e202440d889d21da05faa1bc06f24e950d634287aea86716e40cb5431859a045c93342db85b6094a9f0c043046a0712448c46b08f215ea1a0c60327c10bb630b802d0be60bb494c854b0a86224496642ed805a236c46c88ad24864b3429d93e285d70bb41a082eaa85f16bc8ea817aa85b040c95c526180a64982833c04920cd50ae033920096d704bc0998b6aa85305747e254278c8a4fa2a12c6150eda18e2a11c00723c150861e9843ca6934d240e8541f8f0218e2a0ec4710d0d506e31286ae91eb018447a4601806e1804920541980de4862931c01724c520de3559243106e42eaa0bc5f32489505612286aea7bf10ac9ef5413885650462388858a81f351c3e18dc8a81b1f046e4540b8ffa0292a04c4070101501e1f58438a4af495c469540580a602027e8c41b1fa1500e2d8817ea80317bc31b53ffa7fe2bb43e18b26a7ff1f249fec7c115e14fee3de8c6ea7f3211444053f78f7a2c42990c24d2642436a9fac85908e208fa9f9cb47018a2e529edc605007e10c49ed53f1885a17f29f7c7130df54fb66d487c31a714fae38987ac954f2a9c5598aa904ee2bba559c27304f62aca553caa715820a0455c53b3808e4eca925c055249642ba9f4c6270d4d4f9e2f0868ea7cb018447e53e380aa0fca9f0c64524b14f7e30293daa7bb18543bb8638a7b711c41f253d98e3e1eb29ebc5d90d1d1fa63f485cca7ab1ef466a527f80aa1b242f784170c2e49fa9e9c45708424912473cc230f7a2fb2446c8e7111a491292bd25701014f4621681f4a79f04bc0bd48c78b2a0df446353cd8d4a47829e5c6690cea17aa9e4c6050c06142a9e3c5b70eae050429953c5870616749ce88bd0e264eb29e1c75307ea1a940ed8630a78321ac43f53bf8f3e192c2bd53bd8346068413353bb827604fc01153b9899219e42cc84df07a64ea4285917b08c54ede26f850ca76b077c0fa53b3859609ba9d8c20d04d94ebe2c0934ea75b19cc33385eaa757176c2e78734a7530fd421953a7816205d2116c5750ae214ca113c22d067e089a9d2d14d1eba10348ab52e98db64ba29d1c5970e3e4e729d0c1d704d54e7e323844ca73b0e0c3d6539ba57a15ea81bc589206e4da29b0c59d26c14e661b48273273109be30581c484d709bc1ac826aa73307fc11453978cf211fa9cac1d706194e4e06393918d42095a86ec1fd21b94e3e4508820a71b163c45e518b8d42462c3da538b89ce04329c4c37711794e1e2bc8362a70b0274111538384ae214c24c53118c064c443455381842a) (ReplayFast.packedGroup 6 0x2cfc0608b3f0b620ed41cd8bdb0dbe1a4c3da825901b20b7c7fc55bda982063c1cb81ad04ea2cfca9b85b12b3e208c48b86df2b771a4cadcc7b52b6b1cec3cb5585a982063cac255b38f6e2ecaad8c7b71b5156161cb81ad2b6256cc0ff86e70dbe127c34994a52b0956ce1cb8b3f0182529c410880b01ea127c37355b1872e06b413a8b3f0dce1b7c06094a70b62127c3498821180a202c3f6849901e6110403f8bfd24562fcaa60cc852b62194c0d68bc706de0dec0c78b490dfa0ed41cd9431186e1c9caa28c7129822072ad8c1ad06f6063cad895b3013a524c6388587178e028c630809d06de2d2437e8c6901b25294ada82210f4a240440d95b78732525aadac59b02ea4ecc7f155b3ab6206b45e386fd06f60ed40c7839b169230dcaa2881d1042240c405936918c248ac62a807f294a03c2ad8c1ad178e0dbc37e837b076a063c1cd8b49286230dcaa28727103a208463886e71206202c2c3849f26d21e94a528c61043e03cc915807f18a956be1149301108e158c43c845eab5b09e413a8bea9013030440455aba69e3012ad4c1c7061146a630391a8ab4f37c43df8deea667072c0e49332ab4b1ed43508c04ab4716dc0c655a1871e21baacfcc1f0f6e3072ac0d5312b0156760d68beb2b371f0c60e55998f86320a9c8c397018a4e42acbcded072e1a5c12b529d86de4da494e946aab2b16dc0a0818cab2718ac3af46998d32530aac8c62d0ebd563e60f87b91835563613e827518350b6e40e88210fe6213c16d558baac63212abcc81b294d06b60d69579273956262a58dd4ab0f0c9c53c5579835a55e439095872a6155e6abc95871abe06b439087bf1ac1561ea8981acab0b03d43f78256a947061c09e81392945560e1c89440a3034604a535581aafa3582abfc06500d2099aabec7bf1abd55ee06e8f36aaf30de498bc333076a06d41998379262d43f687e83b4a65f1e6c1bc859d273a4d8416382bb265e05d2abbc3e9258e011411c41c186f207042e455758bba178c353556d9a2e1efc68c554d8f7e320aa66cbb128bf1efc5d951078cf61b7a0f8c0c31a8906b60d681f128be553488341f183e20ec4883c1f106b20d5c1bc9106a3b313943a787172999441e0da91d883e355b40d689f713f607c4883956d2449441e1038379036a441c11d55739a321cf4687557182d608e2ab7c40b1ea955b61bc83330769557614b8306a8631edc64141f1835a50c40f8945f2a9b0cdcaaf5431866607c283fd0810f4641fa7a1c81b2a893d067a187a31e8107c60d683792a9a27ec4fb81f1036a557414b81dd059a0474a18555daa9a065c0d6954d189233740da956d03f507c60d6954d03e233740cb8297060e27dc4fd955c83e306b4aa68c49036a07c40cb956daa8e06b44fb89fb28620194041806b00ce063469585b71a8a355c06283ed02663f5aa18c1b506f250c2aa6c37907693fd60968ff4a86355348c9835d28613dce77a8f7301d63ffa773cef51dce038479e556b80ce050aa8bd4a52a2d55a6096831f2acf3fe447690769feb0c7c7ea48ef9fea3fe47fe88ef1fa5551e0da8379007600e4aa3556586c615e404d55638f723202428c7b91a2d1fbe3f78850aac31a846e142bd857a0d8aaafc7b71ac1557609e813906f25574933802306c602a42bc8183013555761bc81c1023a0b32aadc6270a695536057954caab301fc695555780ce0522a2fc1ad1ac60ccca2f5555807208e2a7ec0c1294e1a5ca7e8820aaa7002c0a4555183c609a2aa6c37902d602a4a6282cca8bf06d40d68d6306f20ed498bc35706b24766166816b2325442e2038638a20f172c335944491cb1e742f5482d83f607cc415c06924e906b61d481ac8ea354042f5946d03be0c22387c13d262d06b60d692248cc70b8c0b141ad86f206b410387bd14fa2a042e581b5047619aca2283570f8637c419b9447022e0b322e5c67728bd17260578238835b1ac41bc8213054a1ef453e8a81190a09e4aa681b5066e53dc0fd8069035a0c6c8ec8d1a835b1da485a91050bea06b4415882d23e2239447888db0c6a17242e586110c2a184c331870f23964434884910722161d441a042559096219c12a87b305cd54fe350953eaa9f1d5c0a0830aaa9b1ef4a92554b825a0ba2aa4c07903e9476614b81df23b20b3438b811d022e4c94933823aaa8f464c1ae82ccaa4f02d4a9354938b2e524aaa2c5b1245d550e0629541895603daa9fc0c504b154f6099874b05d554ee06185af2881497692e8710a91332145da94891a3554e634b9378aa6f2cfca538bc6aa6b320ca538bb2aa670df4a8555318f861f1c6f6552fa8b6076c13454efa9de088aa96c6250ecd54ae24f9440aa531cec34987b4aa4f06d411e55258f8637c2a91c7212739548604e80a302ea166c6d5551f8cfa08f2a8dc4af2a3554762538dc2aa37525ca8cc0c31019202625b85851011545e06c8ff8aa2b51349fcd3f92731544e33d9360aa23463c911550f83760b32a86c81b292d542e33c87aeaa13075c18455078716525aa82c1a5298912162b38484aa070d5c16655018f3e082c1b141c386f2070c39282cea94f16c4a53517fa2fe03d29c2c37b10821fcca35828f270a369aa7fc65b03fe0892a7ec84f04b1536ea6d8c80a9f702d4a5d5385859a166c0d3938502e920364068820a9f353e41f6855f0a3d)) (q (ReplayFast.packedGroup 6 0x55f60ed826aaad31d2c3da5473852e1c9438b9472a5bf1e7c96f528984ba4a22aafc4df0b26553e1e9850aaa87030c257880d2a2954e62ec8688827304f409c8022aa4b04d41b891d6aa2b0e44a4b54ab8f3a52aaa87c37d268547f62c991fc9ee7523ca924ee79dce3dcc06e80e51f4953fe2a58dce826b550caa781ff2a1e0e5ca9c94ff0b3a0df409a8313035a4d849ce8653058e05d404e95151ac255f4a8590ef28cd553ea9c950f2b39550e09a953918920cdcacc5539866604d2a9bc2251b5554ae01c8174a9e3166c1bd94f08fdf1fbcaa154ffa9fe063ca87952b2a4b54946b1552ba9fe063ca47950f866e04d2a7fc1350666065aa79cd190f6e346aa77c4e70af5538e1bd811d2a1d28d61d1954e946328c451a8022a99b463c2cd8a34a4f71c9c93d54718e4e195e2cb8656a8632d24aa28c36a71f50c4642508da71e4d3a6e1c4a7096635c20cec6fd0f3104d66e1939d0e4251c4a98908d06f6370ca859471071a06749ce872126c2194c463859d035a43bc09a95992b3607fca26887b10fa212c42093912732028c6c841358cce1c6c39086030f36561ca7183a3026a466410893ad012a02640ef95952aba061c7955471a73a1c840ce8d612afa06740d690ef18922fac0ff837b2a16519e69c918ba96635126e1c19d28e2358ca92819d28e2519c1cb81ad21de370c0ff8dc7018a462aa59c397018a1a842d684a708824e0aa38c19d28e2523e3de955ea8ff0dec04e816b29dd51c60d6819d21de519c6e181ff0f7a0e5ca798d45231716b4ada918aa8cf519c642470f87461c3aa33c19d0f7a31229c2c29728fd489e12c94a6a1df52ccad68c48a11b06740cb4dc397d625be3de8c1e8d3307fc34c4225894e523a0cec19d273a1c840c7896f299a06b4112896f2b1a06749ce8721118e370c1cb81ff211a1efcac4508d8182565c9ba94a69b87306c4c8c7bf183925be1bd818f044a06749ce871b0e4206b4a858991076a09d49b0839b1b8625bc4b98bb3171a2d9c39f93ad01460c7c7d094eb221a3fe48ce9109221a094431690ee9b870e6c0ff8275072e4d8406094a7103a2084420884f04a6071c06082750ca64234ab48dc319f142363298da91b87028ca40822693230e5c59f8c1d2a6e207c411886b122e26441cd83b4932316c40608bdb025a1cfc18f87b505d60934ab34225833a4e7439088c718e2152c641419d844a063c0d6958f033a32145da8def0cbf09d40ff8295872e030414a419d831e0894913837b044a06744c88397035a563c0ff827506de059432f94a7103a21043f9946729fd197e0ff8275294e2084427865e93230894ab14657824246120cec225031e067416dd227176906760d682252b1e562c13a81ff072e03044c8819d1bde0a56a9c94a6833b03041cb81ad2b1e07fc13a816506f60dbc0ce8297294e2074410884f04a6071c18487b9270a1edc09095971baa1d5c29d8de0833b563c1b780c1072e07fc13a8165294e214440e8821025a0b6c3f9884f051e067414a86570c0651c4344465784ea07fc1cb825704a6187432b88ed201a196c32fd3911b85195e846865b0cbe195c9148a6f11a21da484594e991b618d24c8c0c1072e07fc13a94a71042213c12b89910d2e37ba4c8c3970736529c06081ff04ea05941b78851025a0b6cab3425990460d32112c99104b20dec0c794e90ca654ac5a48bb504ea07fc1b783b506ae0b3c0d382252b8a20faac2c6930dc954aea748653132209641bd9585076a0d5c1c282cf034e54ac0ff94a7103a2084420884f044a0dbc9c88dc6ab0b264412c82752a5732143cc9430a9d3264412c837b031e5614a958b49176a07fc1cb83b529d20e6c5b3831f17661e4c39d94a5172e56fe2d6918aaa570dec0c7825913225614adf952aab931a4c36f552b86f6096464285b107320ed41cd952b2861571e0518661044d569640f881702c5561613a83b5190a2d241c2839b286216c4a95cc370f2648bc36f873b10461a4ca60c9170f6926460d68bc7031e2cfc1ca95371046245c2d882592b3e1e4c39d95a484b3096432994c1031e264413a81ff2a562ed41b79585120257164259391172d561637e87a50b0e1edc5d08727176554ae1bd94c1035a0964329899103fe09d41cb86fd018254ac04e80a32926529c40e88211206213c12981c72b0a166c0ba95c3a76607caac2cd991b56161c1b787a4aa5703040ff8275072e529c40e88211082202c427822701e2094c0d381c72a912646a60837b031e0e5c12c8653035a1bf460f8b3f018254dc2d8881d1042240c42787ed2b0a0274a498c0b0b0e1e9419f87b7183a1c5c4c8825304ae071c34981f90dca01e4a954991813a063c59f85b1018226444ca80ed2b86166c9e581752766484c0f955c397fa30143509186ab8307cc0fd806923955616a60837b031e0e5c0d69537103e21ac410884f103a240c44e8b3f0182307c12c86530dfa0ed41cd8bdb2b3e04b43938c0b0b0e1e9419f833d2b0a166cae08175276607cc0e3825b0f660bbaae0c9910e2e26549e584772b7b1b94ad5c6250f2d561632995ab17f909661bd9585013a063c0d695bd04b2028cae08b8d0b3605d49d980d9294a400e80182211fc55706a6082592b7a56fe06081ff072e1b7ca53869326f10966ade94c1072e06b41bd818f2a6e208c48b8821109e) (q (ReplayFast.packedGroup 6 0x95c74c936b01ba198a6f7c18f1abe27dc9b0939d0c060e0c9ec811d1a8a1a546a789fb193a04546f78fbd9abe35142578beb1a721a2c26980a30c8a41540b58fbc9bdf0cc41c196030f2d214619881df03f207cc01e81c48683442481e83412b850b6eb30922506ea047416d92292bfa0ce41da95f3070a21446428ccf1bde346c060827d025a0c5cab3485182ca0474ab1952510a20304a53836d052204b418b881d103e1fcc43582e5048e559ab30c18f24494d568cf9354acbf0cc4a3695b4acbb48ec39b565b83d208e2059c1b701654fae1c093eaacb30c54a505631950258c4b2bc38106c55956084857aaca706e411e4883862a220ab28c1b903e5593e11c86450c0e1a1ab26c0970899592e00c801301ad592618b82e8909b095c9c1884d0aba1fcab23c7071bb143ae1c790eaac8b1bcc39840b3816608e2b21c1b729a556b619896390742075c91286a303e606e4a3696432b590c8e37c84e705450c761918c9d063a323a191d645063a0c8ab22cd6106323372b21c29f0611590614882b2ac7f08e4ac481f4ac7b081c13081db2c6e4c92b1dc7bd176958e60eb83a123491bee27486faa4db0e4cab4874b026649b29a3c797268e1e62472c3a525be23941b156378f3a0a841b156358bbe179435356338662008c14e8750ac63179c01082a2ac5f58646dd562d86e657f2876c27d21d958ae6d487bf1b4d0a5613e8294aad316a4ab4557baaf6333ab14c3151a3550d61c09434ac4f229cb0c5625833e06840f956238ba21abab10c1b90e6d587e3ab8796ab3b567453e561da9b209f46af5605ac0a332ab0dc32f07694f662ca93d8ac3311042538498ac2f06dc059823caac35584640869518d1558634b9560ac2b0dccaf95613862e346ab08c5cf0ea1583e06e8162863b0c5418e8cccac1b0ee4445432386463462b05c4af0925577640d95dcac131f0c66655f58b3257d2b03c3151a2d57160f995c503f107c60f88b78aba7574c5bc56058642357ab01c7550ffd58064fd87c714e157fe1bb95fd873a57ee19c83b4abf31efc60e87c70e3e2facafbc3770f5957d633f871d0f511ffe2cc87af0f5a19b433f87feabe70e6caf8c32d076957be38382b4abdb0c841d755538dfa554aaf5c71f0f5157a600380d6abcf32743e38ccaab2b0e8caca55e58b2a1cd2409c8611025578e66595e18f7e3332aefc397072630da445c06111160a32aedc3990b620e740eb832d2bb6208c48b83b506a20d4c184952904d1577643d944cabb70cb41cc85b1236a05f405c81252b9f573c7e155d98d26575e32986deabab0e44433881b05ca05e40e380b904cd574e6a28d572ba3030c9e755cf86ba514aae6c31706423372ae5c3872899085610a886eab8b00f413755b583ae090c9ca81831f854dc60d39370ab4f01e40795599862e0c9468c557b8f6e3332ab9c2fd04cd557638a9038aaa7069c15954e1899253829e0c13d0aea48c2441c88327820ebaa3dc39128f554f62e78730a4e704dc2d582e924e605f2a9bc861103d54963dc8ccaaa431c8c2f5551d878a0efc28554cfaae61cae39f874b1bc507967d0957b1ff106b6a4a9553016d04d631486a6823b06b409a811d299e065c0f2939d0e4256020f2d39d0e561c6c390837d26c2542c0f2951d13f507961be879b074a46642ce93ad28b6076c0f2826b02ea4aa488e81bb03e954763e18a78a99f0ccca9254cda43201c4032843685a30b4402382cea5034a04a8e8da6a92b004400380b6a80716c41cc817ca36b0e64a014991932246d2a42cbb10b62521231ec6ab080e18f2a3fd29f247d51de1fa843aa8e7083405592a6a77b15046ab5369816e05d238bc09d0e2d48a691495a6a37f180c347411da37e04747b95339a92a2fac1418d5e823b0cdc08e51bf866604728c1c26904d608348c1490ba99e04cc0968ba88e2f043c0ba44758bc217643b1429b89be04f61e991be823b04d4a92829b027a29f454081971216047209ec7bd08e9047638b8297027a0e841bd82d1023a045c0b7816b2672514c0c181871f860d848c753398046534c106956492170a5c1bd83a125be51cc7b94717874206849de81832ab911d6a92829b026a065ca478297027a27dc4fd837b07424b7ca3982d1023a045ca698474827b04f499c4475a8ee008a14dc29b2a4a489214dd5992a4a04d40d68475051e0d7414d8c1f1a36358c1c3827f032e0c6c6e3944d10f62204433880b0e2e099c0e3953d05ca379409295a28e2f06b460f81350172062ca9b829906be069422794f1299a534a14dd52505361e647b9429baa4a3dcc09a84752a4a0a6c39295ad08ea1bf409a835d2a4a065cacc81ad04da1ef414c81a517d627ec6a294d329e234e4485936888eb5664a92837b026a06b423a8a7d1502307c68d8d63070e0da413f819706363a24a26836310fa07f4420947f29263e846ec95210146047408b8dab29a63fe40709103099215246c34475aa4a3dcc3cc9525026a1c9438b84752b5b5674acd945aab3b1ef44fb4475aa4a065c09a837b2b324b7c0d6847483cb565c08e81e488eb11d4acdc7bd13f511d6acb87170e4a0dec2f586df0dca1a3c23b847529e205d40f2c11729a64ec413581e500455666a9293590269565e0d181a104d1563e10680d4ab17020c0fc541984da5064134558980ca4862ac3c6070d11) (ReplayFast.packedGroup 6 0xa4409682e51abe567c33e81cb03360a44481873f0e8a37c453b8da906da16243f982b9040a091c38487df11b218d480088ed20f9357e0ff836b0fe5269e1ba95f304aa063c1a0938f0626577c4d3959f023a55ec36f86e70d26127c47794a71046245c40f886b1042202c40e80c102ca16c43da94f30e7e0a440968df105ca0db43f981fd048e45fa4d3d38f2bbe572413a81ff11de03049bc94a686830dd4af995df04aa04740c7938f2af656641a088ef294e207c40b886b29e60a4409682b705ca071c0fc81f300f24f840b1810f022a05d42cb873f1bad0d061ba83b506b257cc0c782550682567c08e938f2af6566411f809d02d6577c36f86e7093e23bc06094a71042202c079807903f23f9431491cb1f9601cc0a78fd491df56cc5da465f8cfa522a1a0c11d271e55ecacc95df03fe09d41b58e8729e60a443f9881d29121edca9a425586ea57cc08e95fd067209542ce939d26c219ec4d393e11901095619c82550f310ade14883172a95095612a833906ea57ec1ac818f2be657f4aef811d0dfa197c329867d1abe206440e881f1046217c481886b122e48b415b42ef8d42586215cc36d0f490ade08e83752be657f419c818f0dfa194c33e8d5f0b620d04b1287370b2e32040d393e102ea043c3cb873b0f6a0adc4e08c29199e323c6579325018204b42c487530c5618b43d2814719860cf41778541049a036447742b79bda0ae415b836d2c2537b619e82911a364d8c67c4d5f96b22ed45b38b8d06da0c5c14885890f4a241c43082b3034e320641687968cbf1bf4aef811d291608ec36f81a70d26197c5ac8bb516ce2e341b68317052252945cb82b30b5a589c42e47178522096212ac33906ea063caf995fd2bbe047412a85b11032208c48b87170f261cec3da86930dbe320441681c5000e00f493a81f89903173c30395c08e2f0dd4af995fd0672063caef82551032208c48b85b1023a0d0438b8c810d1e17842ec87372b82165c9f093b302e9320619c8c812b761b92640c59b06ea0ce4afe95f308ee269e0ba8797276620b240cd5df294e50c238bc3752be657f4aef83752be657f419c86df031e095432fc6930b6252948da8823122e56e226ac5db257d0d062e7860b2b81095608e8b59167e2d245b3827509a9086616d82550432065a14ac33128a508669b0939d0dfa0e0c2ce879b0f42047410c94350cde57cc1a082950c060e7410391992c620d8c37982bf0bd605d40ed93e12c7e099a14ac11d2bc65664ab682912bbe047432f954d28be58ac0608295294e0cfc40e882110be202c15a871721d90d061c182192be64d843379435273a180c37e859d023a57f419c93d927d6577c1a095df0672047440c8b591852323c65785b104fa0304a7e84b7038e4624ac148198672577c6af88190b62269c13e8697052a529ca7e8ded067e207441181c710be245c3da82df1a120454a4082b8934f269c4d58c810bd63a663a991ac9bdb0ce4a8b481996922d9c13e84d5862e545a1a0cccb1762345caa28dd505220c5c096881d103e045442f886b056e4dc41724219a73a4d841c1859d0f420d0483784d5073a0ed4189811d0cbe578408e865f10321bf410c945e9323043c15a48198c061a2c322820f25be09b415f92b902ea002c88e4219823a197c10c828313210866ab68291073205940969545103a207c42f886b05d21cfc60e8dc506d6550c3f982190565197e6658bb11a2e37b4aa2829107321cfc09692ae89ab41bc1a0939d0dfa1674aef88190cbe357caa6945f09aa3a62837c3832be5135614a81ff2bf10d069b0939d070657f49ec871309aa1bf440c865f1abe0d0461b8bc718e250c41b58115062e415640e8fbd90be0ad21a0c8190cbe357caef83390dfa563434b8e9912e60d0274cc295294e0cfc0ff881d18162f6c42f8115062e0ad21a0cba116ce045418b83409ce30c5c936445588aa08440ba8def801241ba6afc34705222d9c14a8c36903304746658d170522206226ac38307364e7419c95fd26c2180c26a868b0c8a5584a5280d909a64a0480d465f823a2f445ac865f18513206638853b18f1206608e8c1b1902536c6658bb106d607fc1cb91b502ca096226ac79b23321c4c301866d09aa17744b989ab14e2532c14a44d58f364664331425585b604740c78255103256049b0866f031e27dc4fd939d0c060e0c2ce879b27d617ac26a83a5040e076c133826906c60afc95c81750216062c9cd44d59abe312434b961d13f64d849ce86030cde27dc2ce93eb0bd6327466e8291286a34e425b95cd24da355c3a98def07ea189c26a911e9bdf14d40c283830b3a1e6c09d813f11da4ae41b19267046205d4833803b1dce10e426b481985b6063c12a9361273a180c40c958090cb02bc0ba48198cde27dc4fd83310cc751b43cb425585b6063c9b0939d070656049ec8d4f1bde09540c78d5f13ee1e6c9b0939d0c060e0c9ec8d45095e1a542d683a5048a047464e8cdd05220e4c6a78beb06d64ce44fd89f913ea194c37e95cd022a49b415a8fbd1aae217443187ff0b6e229c42281db0ea6198c1b181fd10de08a42b1816702d239c4050888b0925198e95c810725fd0956ac087131abe312434b8beb03fe047464e8cdd05220e4cac0836b267227ec32986fd2b9a045415a834110ba218c432878f1096095443788451032))))) (q (q (q (ReplayFast.packedGroup 6 0x34aa19ec11d0432095464e8d6309fe06741898cdd052227e44fa8c4923161a4c9368d57067a1d14109867d1a7219746a247458c8a1a4c624811d193a358c1b68cdd05220e4c5f590ef03fe351435780c50ea6189c4088e33106214d219ec21904aa047464e84ff19ba0a440ce831323161a4c9368d57189227dc4fd89f913ea1b9c19e82131a8a197469c9203032d19762d680c506da0a441c9858905de22a43f6885f120624543da873b0e921d143c886fd05660ad415c81130caa19743f49240a407522cb0b820904164eec35787532ab5466e3a784e50a5d462e6248313023a327414889f713f61b7c3728653067a19f469c85891a8a031435085ad05de49b44548d5712061cac15c91898dfa1e428bfc67d1a7216241bf8653023a32741b6829113ee27ec69585411aae1cac3c886fd0f4a241c43082b50a92043c6a7859709be480c0ba472b8e9e1d4c992433da1de31245f581ff0e56519a0cec9f713f6047419e819d273a4d849e2867b03b657120cec11d193a358c1b6833d19ba0a441c989f713f657340ce86931a8a16b43cb922d0f321ceca2d86fd0f6a1c8c48891099a9e206642f81150569067619e89f713f61b7c0ce819706fe0e948e091a52c7a590ca23419d9ac6047464e86df0dca206469c865317d6028c0ce50eda92a4c1a0cecd39093e0db46a28441033a40da40cc9f713f6132469585411aae1e5c91686698ea64f2a19ecc490cd20cf2123c24705c90cf66b1811d193a337414883932b9a43b43498819067a1914884433d99ba1a4c624839322fe34e46a280c50b5a0bbc3f6833ca2ff522c1059109ab561aba40cc11d193a0db46248beb21de20640ff8e870dce440c408865301c24c02876c11d193a358c62486df0dca194c40c867d1a7216246a280c50b5a0bbc4548903033a0ae240cc8190e5634e2428c4e7021a0d7c2bd46638c56491a27fc21904aa0474331885121da065c4fb89fb09fe4d84333939d1ac227dc4fd86a508c6152c6a744ff83ae4d8433986670706542c9ce859d0f360e8437293a104d2133c067835d21ce11340c58311247615ec911873509c6140c27f862b29a654ac21c50ed843209543318f7290a331247b9866987064d84a85867b1a722fac87781ff2315198e10c825513ee27ec1988663278a1d543cb4663843209544fb89fb023a358c33195ad0662075c0fc81f3007a09bc3cc4663843209540cb8d63066219a469c881906fe0cc44fb89fb10a219ac33b8662934f00f491f485187461b7c373885106620d7414f823f047602bc05481b92c660774ac584ce90a30e8c19895010d5e176cb08481998922fac87787ef83fe1fba334c33113ee27ec08e89a728a219f433486750f2621442f5829f1031269e2cd83a3066227dc4fd86e70e5602d4a459617047a0d741b0820b294606e4a36830a8e5731245f590ef03fe1caa40cc9fb13ee51441d18331146a0c246ab81df0a764f2c38a8d4e8fdf067494e47df896603e2395c4c91a8a34acaac87ef27210d062e79622867b2454adc4255823a0dd4af98255031e0d04a8593610ca619ec39591d706261f7c5ac8ccd191e32bc5e883990b62551439f812d01462074410881f10462104405886b122e0ba417587b5068e0cf40e38693045609ac0d380b92a9203cc24f86e48fbf0dd4af98255031e0d04a85939d26c2180c329867b0e56475c189879b073a04743ef83991032269c709d5450e7e37b640f886b056d269e096829102ca466460e8a7906d6551440e881f0fe621ac0fe82e506c6071c379947490330e640b283130f364664a8586530cf61cac33386fd17b634644e88cf906d616c4a72881d1042210442f880b0fda269c40c87f3056a07f408a82691a12076c231481981460dac1a3822b034e20624d3c693296a5864680481993a21b9424f854b1a12118c0ed826b03ea02e4ad347df8f3646649b08667273a180c4b98b6717661f7c0fe83630de654bc2f547dfa6c219ec59f836b2a162e3405182910726194c9ce87df113a1fcc2ac934f172d1f7e59f836b0e7e0a441c9897112da0914488886905d20b9c02e8129038e1f7c437855d02d21ed4349861d04d6074441a87e3004a06a4137911d1c251f7e59f836b0dfa21740a982b48e570474aef872b16b230a46668c8f195e2f44a53831f0e7e04b405181ff04ea207440f884110d6466c114472b8e5620643ef48ef9abe207240cc29102ca577c40c881d103e21ac15b873f183a357c64147dfabbe2f6c61b8cf903fe09d41b580a32af24bda395cb49171a2cfc0ff827529662e5a1a0c255023a0d04abd83752be609540c7839d23ae0c4c47783990e56081c32f94f3025a0a4410385b12a8a208440f87ed10d60adc172873f038e36a48d282670d2602e4b0c8dc48e570dd4af98255031e0e748eb831311de269ca79812d05220594aa2881d103e217c44e886b056e0b9439d872b0e7e071c60e8df114ea29e41b587f303fa09a413386a5106237143ef94912b62166c9e5879d09ca0d8c3798ded0e16553c6eb4deda6ae42024d3c31329e604b414881652a8a207440f889d10d60adc172873b0e561cfc0e38c1d1be20dac3f981fd04d2099c4188dc5292256c491587df8bfa14d21a0c18f04aa0dd4af986b1023a577c1a08313271e55ec4d3865311de059406094a7103a207c43594f3056e) (ReplayFast.packedGroup 6 0x50faa52c0c129e93bae77380e301be039c77554a3874e0d8a770c0ef01da3b82a4fc62f0bd5527607680e701de3b829bcc47d26f1524e0519036a913006400580b6a903067ca40548786f6524aa42c54d2909046e271811aa90b153c57e44b1926612c44955481834608eaa3ac54515d1519e13c8bbea8bf1cfc3a58d5aa8ab151429f8d4ca7cf0e6c1ce8888930f3ba479b80ed1e8924762e993e688ff166c23f491b930e2474139891a930f09fc13c898682370a6408d54478bae179434753d78b9e4f5aa18d3c90d1d4f36004800701a54e3e30283e0a6f31814a4f4b3183060432549ca9316614dc62a785450a9a35f29b5c275188d2cee1bd9199298a0d8a598cb35168a09d454c4a958a9e15145d24a93952a2cc413c8a92952b09cc13f8a94966f153c2a28d528a8f2cdc59d85471685374e29f854f0a8a374a9b1cf3702ba40f29a0c31f15a94ce6008949ca06f19841b79036a6671c54a9053278bce175439a52ff8b2a57aa8c0d18103194bde9ce934126c14abe2ca84630f59264637e8990a53b0a446af528186ea57c26f6c3911bd949ce30587308e8b1d14b238cce8e8b1c143a2500b8f161e1c8055247865a0ccc15152298bd6003c0e242438662075c1218fc2a407182c39b51d38c0e07127fec5151ff9462e83481c50c0e11fa8c0d0e906c545fe18b8fd4a0430b747ec501fa03e1b148105137ac52333a2e4c1b70b9144c62cb850ca1d30bfc8744f839dd605747c14883870e220a896c0092bd144ae004800701a91bd68c786f50af54426340871d0f5543d63c390bca1d3041c82ac6f705453d0e1488e33872249ca177c5ad018a0bba6eac5950a152ec6301873694e30dfca7d4a6d825a5752483c59706fe02bca2a48e580e6471a445c3932ad1210e060944090330e5ca5347e9a3a658623a8c5b725651d163818cbc8ddb0e4c2d884ff825a0cf6ad2817c85b70ddc10cc39b2c35074e1bb93d881430284a988218833b0d9c15a40a1814204740e9833d05b6074c0ce80a10f8e4e7437e838327b24d841d4811d1996345c6ea836709fe4ce43768bb10522551408a90548ddb1c4c38e866f2992076c1038ccb1a2e0a441c1879b074a0d8c13391a525721a4ca13862524da041c0858de1031614e227fc11d19960a441b3838327b237549ce86fd071a13fa12ac0470471074e05083a904aa074a34ec36706d22f4232ec29d0529074e05087c705b64e7438e819d07421e6c1c1919927b24d840eb833105b21da405083a91baa197499c9435040e58e46d39577284e134c940913121ea44b4030913707960f240e9465d823a332c1b38a71071a0ebc43d881b290a1c740eb83312cbe19bcae2456183364c9c0e7419d814204740ce8561067b1f1c19e456185b64e7437e838327b2067405087c729b20e3408e8ccb1a2e37541b3829109ff0ebc40c887c88ab30a418a8c36867b581c665419d81420b6c0ce83a904ab04743e39604833b536408e819c83e346041d7419da73a1c4c38e86fd07064f649b0859d0f360cc41c683a92bce58043e3819706ce29b46ea83a3075e045443e885f056a0a3c1b187510c921152050c11d0432095427f80a1033a3dcc9ce81f126c10c76022911c83e3047464e867b17d60dac3338cdd1ac21cfc18e83930676571437e829113ee27ec0e381db05ce118c8848868833b33746b0873f063a3274148839313f227d46248f7307064e749b0950b0dfa194c33d8d3917d643bc1b580a303fe4c04114855d0ac2059c0b4883f10861bb4486886710c21ed417382b3056a1a7401981ab2665028608e821904aa327427f8cdd0522067418980a107064e749b093d92a161bf4329867b1a9e34e45f58585022a0dac05182b5297e218a050c21904aa13fc0ce8313023a327466e8291072627dc4fd8d6306da0cf432e86930d4a49b46a28d570142194c3a28d390b12129c0f88beb264a1cac3f487908e8b194c1b689f713f619a49e587910dfa1c546a78587022a0ba689582b88143047464e82910d2649b46ab8d450d4a0db41c989f713f61b9c24f80a11a7207c45f5837f040e51740d381b928b61d3c3c886fd0de60acc472885d1e862de20f8c4410b5a1984a4880a3113640dc48686fd0f6a04a639d879081431b9c24f84c92ab20284a438bea814335142d6811d193a0a441c980a116f207c40b295452882207441087f31016085c07940a19a56047464e82910d2649b46ab8d45048a27dc4fd89f913ea0e942db80a10e761e44094945b0e4615246a7412989ca466c2998075279902862d683930f6a244c48a886b10161fb417482e7024a04a40c680b9093203cc24d84450142222a32ec11d193a358c1b6831319ba0a444fb89fb0dbe194c6a2865d06fe19f48bf8d390b121d1439593c30f224c943f4c6fd0e2a1e946a78907022a43a23a2c2071a8a0c4c08e8c9d05220e4c6ab874b02660ba4434886d113a208c9a795d3013a0e9411c81e923491976372849f0dbe194c08e8c9d1ac60db4148839317d619746ab87451a721104a4880a3113640dc43386fd0e161e446a7873b0b2e137c8c2811f05ce4f2428581c5038e4f6c0fa47458dca1b7c4fb89fb0b36119c3348791032e19d41d285b724764f2c39b81db09be09a41b0857a8cd31d3c334465d823a327414883930e9604cc1748869113a524469c84c90a82)) (q (ReplayFast.packedGroup 6 0x23b247dc36106b609a431285f71d5a17cc96684ed110a4adc72691eb1d810a2e0f581ef049e000432080cd0802236c456836106b60a2c13486250bee39dca0b86250bee39dc73c805b1c62019c3cf879d033e060c90c80d50d4e385c00e945b08ae181c73f428b9cf2016c8f78e30849f07ac0f78641019a1aac127828b110e39e402d8e30910f49a40308e3a85170d7c1ad828a849f093c35dc35f06b607ac0f7828b861220c2127c6bb03d607bc32080cd0802237492a86ab007a0d841ad8267049e0a2c9348e4305be38da145ce751c620a2c73d842f247d0a2e36a80e706360a2a127c1c9049d1aee1af835b03d607bc18480010c820334355879f06c21aec1338887049e49a412687791c7d093e3cf8e31049e1de47404887839e30cc718842f1cf6039c55b46bb87820d7c1ad81eb03de0c2432080cd0802236c45686ab0f3e0d843ce819f0d76073c47682690c4e17f49f885eb085e39dc3038e7b11f639fa3bcc6270d5d1aee122835f06b607ac0f7830911d90336355835b06be39cc7448619019a395c35d88db115a221c1848e9b05be437c85d81cf00b23a3471a8e891d361de44cf8e8b085a4fc474a86a119cd267e000803d2592000c95b8e4909da3a5c165927c910f1aac74486bb11b622b40668e5724861e7c2bc85730ada067c4438e8d078218ac47186630bee10bc303860b1d163a3c74984511d2d221e74480cd1cae0a3485d888d048a0b6428892c11d2a23d49078e348d77067c35d464183de07ac0cf88d90c823a447398e890d77221c74d8619252a3a5c3cf93150f1a3a2c2e292c3119a3a4c31293db1d2a1aec74748878c321de42e28639258617cc7498e8b0bee4f6c74788030d531aec74686271d29190646c888703de07ac2008ea31cfa190475d88030d5123fe3cf879d033e17dc2f58eaf0c1600d476946a983d607bc46c84011cfa221c3208ebb0c4601840cf8ed50d52074441d8897111a144467f86250bee23fc4cf4cff9cfa188c03081d11076225c446836106b609a476888f51c7a03640c185151cc1267e3cf879d06b60d7c3b385eb060e3a8c1b0835506b60ed41d6899f18a7483c13348ff83d607bc46c84011d5e39f444386411d76188c03086a903a220ec44b888d0a223b5401e879d06b615b41af85770b9e182c0de87671da60c1c01a8e4f0ee3040467f46a99daa07ac73e879f048a0934a0d8ed08bef1e7c3ce819f077e18342f544518bee13d422883cc8c8307ac73e81ef0f3e0d842bc857306b615b42bb819f07821aa475786411daa198c2f686070c1606e42858ecf1da613d495b83cd0062113c2288e251d8a4aa421782671c7a092c629464183d607bc3548eaf076e0f0473e8ea30f3e1e741ad835f033e1cec31082df061223fc2f585ed0c0e182c7678ed30ee21bac3208ed1282a39f416f862100d6073c41c88c521ae1d32320c24d0c82158247fce7d05be0d841ad862704d23b441268c3307ea30d428b815f1cc250ac72746a9878239f4751879f06c215e43ce857306b615b41af819f0c1a10b433185eb1daa0c2431382df04d23b441268c32880300f43cf85790f3a15cc2b6819f08020f04354860d0cc617ac30886271d424ca43c685c5242e1b5476b93df1d911aa63cf86a91cea3a7430c933b24a63a9c35893e88d530f043cf85790f3a15cc2b6819f0d52198c2f586110c4e23fc7598eb70ef2485a47fc5f3267618e43bc8edc8f133b5c99d8eb08d53181c30586a90c3239fc74186c924291aa699492951db110063cf87891d4a4ab435482452af223fc73b8fed24a6189420048ff91fe48d475648ff8f3a0184146883b112e223428892350da6171447f876922c63adaabcd2ad246a3a72354d2ad0d523a749799252a55b185c30c8e788d531e7cabc8625255a1aa2abcd579246a3adaabcc7790b8a4bce35880da9fdb39e473b8e850ef2553a752c79f0f3a067c1df860d0bd618443128ea51cea3a1499487791cfe17149ed86d51cf53a9675093290f1a171436a8ea510063af49ed8eb89d4b00ac9ed8ecc9d433aac9ee87770bde171436a8ea08f131e2474f8ebf0f1a485a3c4c6171d4a3a9c9948ed70f123acc9ed8ec90daa4bca3c4c7892a9d3a9630b92170d7a4cec31b85ef1d4a1e2474e4ea5aaf23fb43c68ea19d4a4f6c75055798f1a39d29f2d5771c7638c49f28e3eaaef490c35592691d02432473c55739d763abc2068e06aadb17cc2f88eb4aad34a8426392c6aacf0874920556382ae3e1aab0c6092a41556619a91d6aa9f17cc2059298aa9b18a40fa461f8a26187c3a6554b8c3218e29a4c619269155262d883971cda1a8441194c0aa870d74ab94699818e1a629a1c37d0b1e4d0a293c52722a92156030824d21b6215414353378eae050a92fc027266d2236311925e8bf3115c018888d0bf154d62ba856b0a1554c660686611b3554be2d991b8aa57162c958850a8b27164c28550fd86e643f2962c58d258a170aa92c59102e954862c59184aa2f4f2434393318f3e4cc2a7ec67925fd53ee1bb950aa9ef031c8b64dc3896a370aa47c7bb291d53d619b94f6a9e71f24a9842ed80aa0bb2884c38122111bee15086faa5a701d4969534586d64d1228dc3990a3553962a685451a4d536e1c98c30a9b31d5c29754cb86b615eaa62c34f061552fe0488362a96b18241f454a78716) (q (ReplayFast.packedGroup 6 0x436c2fb860d0f3e1e6c3b28627039a00ac36d941c8ecb17dc31894131dad11463649400839b17dc93082450c62036c35887730b8901460668e911c0e39f43fb845100a21d942fb86110c4e189475d8ed511963984401883b11a6073471e476580a211440668e071cfa014c748879f06c20d6c757802d0eca099c71e86af01c6184492b4765819a381c02884510fee39f40298e9111fe073441d87f924be40ec71241cd80a6073476a862125760b6441841cd8f3e1e74312919d0d5e0b6412281cc80a3014422880cd1c0e39f40298e9106c20d6c1348ed121b620ec3fc87651d5e00b4a0280e31c7a47bc0ab8e608ecb39f40298e911da2436c41d87f924be389444b861d0c1a46dc75d8f7111ea3982028c451051603347038e7d00a63a4476280ef00a23b4486d86c310764c843fc8213010200b40148eaf1c9e188e161906880a33b1422887f71cfa1e7c3ce819f111e01441e086270bd61a9c30386e680a33a440668ebb00a217dc47189a71da9014675d86231d2203347038ec501de014c0cf85dd0c4a3b544658e61134e012c3b2940500a21fd23b2c06d004e00a471287651c9d269e75d86231c0e3b1407780531d5e00b4a0287f50d56490c95d89058e962232447ce7d1d221e7c1b0835b04ce38f4357888f0c4e3aea228c0cd1c0e2414228499f8f3e0d841ad86270bfa099c3574905880e0334703890525420a2c73e80cd1c0e15b42bb899f20d20b14161850e8fef1fdc47fc8ff1cc1241620a8eba91ff03340ab8e068fef0a2c19883371cfa03347038e91134e3abc0168ab7083e1fdca0280e3106238f23fbc3c1019a381c029879f0f3a067c3fb87f5115a1aac86d8ed10c4e17ac47f85ed037e393c48292e6956f381c757802d1cfa3a4475d95730c4620c471e92d501c620ec3fc940491eb39f40298e9106c20d6c1348ed121b623d441d8e3d0ff201b492f92eb1c49269e73e836106b617dc834899f1d76269c31282691da2105447a88ed1c79269e73e8ed5133e3aec2fb861100a63a44857889926b6234c0e88e3d048a23b24cfc2130bee18340298e910c4e3b444cf8e25046a46dc7678ec50d6e03bc990499f8bee189c768821300a63a441b08355013a03a411f932128261b0c762414d80da04040a6490589da49f2471c79d0eba1d7c28882d911c523a6906931e91c748dc446488782ba391a028c6ab248642ec0e8805107e520de0ad8e4c9007225c85747798d2a315a35dc61900a620dc46c453d804e17bc9e945398ed248e2228c41f1d5d0b762098e06851703340fc424f98761cf461a415182a2380420a8eac82a3102420f8e02819b07ac0f780cd080e093c1458151215a0b72187c059061d0b761af835b060e101c01e83610f3a15cc2bb853108a21d9c30683e50c4a09a429c84131d1a39e472e8ebf05ba1af41268423187230d475c84cb0a7a30da29cc4131d3d10063b4890482a30a2c12780cd03de07ac20085730aee14e41af835b060e101c228841325423a7c73c8e5d1d861aec16e851702a2344c72685090f291dc618d8d648d771ddc3c68eaa8c83308464382731ac91146209841d1d59093e066824f1d2207bc75183ad03d639f40f78ea31cc20b741ad8361007a0334203835f060e4d341338e911c7a092c1aa83b518611006066806b080e432a16fc79f0ef10a2e066824f880e269a066c0cd049e0a2c75d424f819a190435581ef1d4607ac73e8e91049e398492180610c460a3485d888d21b64b5412282d9110e14449608ed08517033432086ab03de3a8c0f58e7d1d22093c730879d051638f4125805925aa073486f861105b223a476a428b83d607bc0668e910c821aac7518e7d049e398490d86ba849f1e7c02e8af505ba436c30881cd282a3b42066c6410d5607bc0f5879f06b60d7c066840111b622b412783070516186493487710f3a15cc2bb8e591c5e019416f8e6908a2397429880610ece436c3128e6488a31e7c2bc85730ada067c1e0862b0cc617dc303860b1cb6398c73384511cbe10bc16942df8ae615dc39d82df100614cc0e78e5d049a0ff4732477180ba2bd495281d121b63a9c755824528350a2e12781eb1caa07bc0ac8e74849f07ac0f78641019a100446d88ad049e184430c87712559093e0f581ef0c820334355879d049e0a2c93481d12576091416c888711c623ee31588e98a5a1d9a471d2430d56436c95d82d903a2091493485790f3a15cc2b6857711c61d9c31288ed23f5238e28883f311da38ea443c2d903de221c4768e36910f190435590df11da390a145c24f03d607bc32080cd24860a2c73c83f30a22238c443879f06c20d6c3128c530d5d238eabb920f1c61221e0f58e790c82490c9688e84851707ac0f78e750c82033420088db115a00f41ad835f05160c243b8888702be391a443c06728560fd4043477183d60f0401e879f0f3a15b42bb819f0bee17ac73b860b037a3a0c01a87711c8d0a2e1e0879f0af215cc2b6819f0c56238c33185f7085e181c3058e771cf639fc2288e82849f07ac0f78641019a100446d88ad0d561e7c2bc879d0ae615b40cf8001049e0a2c1e0862b0a5a198c2fb87670c160b644438e77256e3a0a443d269039e09144748e39256e3902145c24f000207ac0f78641019a100446d88ad0d561e7c1458061110e23ec4cf824d28363afa4cfc1cf05b2) (ReplayFast.packedGroup 6 0x18348db93f520d10f3606680510c32027c1458dfd029a236435581cf05b2114c92188db08a238342f886231c060f34203841d084638047029411079d0f3670682d90c72383c37583c1115a066c3cf879d0ada1e6c2bb819f0a7217dc2f58e010a16181c1db84f51c1223446ef8655079914e616c86391c1e37f41b0835b0c4e09a47058539049a0fd462c46398f3a564a311c06108264b4444693031c1d14e66fe836106b609a4705824d0e9631f20e7c1cf217609141268e0305be382a229c0cd0516027c2298050829b0334145809f00a20534229c76908a21df470644518f3a1e6c3b244018f3e1e6c35886d50d923814a0e8e08829b027c066814d1c0218346fe80510c321e7c3cd84012586171470486b10daa1a1c2388e048803027c066814d1c0237f40288619080e100431a85ef1c1250442118e0488031b543648e05282238220a6c0cd013e37f402886190be60534706877d2a9e18e431a8e03080e1af44cf8e0a839b1e0491c414d80a21864145879d0f360b1429c9272813f0144145809f106a1aac45688d908021fd4028809f0d5623640a68417051610040e6845110761fe4029925f0c321e7c3cd956d0c6e1ac422994251c56188c76c445380a2027c35588d9029a105c30c86370d624a643b48053051610040e688fd08a220ec3fc925f112e223428884530d521d8431283290f124f8471446a98f3e1e6c0158e2d0c4708d4ac344538f3e1a9c4718edc839b105c74581cd0c451006028814d082e027c35588d9051610042298623a66a3a5a229c28b00a2027c41d87f90d5623640a684170802014c92f845111aa38ac40193e11db110063ce879b058a49cc229876911ed053604f86ab11b220d445680510c320a2c3ce879b08021fdc0a682c524e6114c3b48622829b17dc30683bf0f3e15e42b9856d033e1aa42f8814d1d2e3b0421386d50cc617143bb8ede880310043fbc7f52ada1fdc447802d0842152c966488f8f023ad23fbc4292a951fd63ce879b058a182c39b927309da1da435d86231d151aee2f9842125cd188e21488f68803127c3ce879b08020534162927308a61da436984290b89100630c879d0f36188c16292730802114a311c6190d760f3c311842b1d191aeea0994111d82101ca0f4623879e101c21584511d790f3e306836106aa15b42bb92a1079e143c11f86228d531aec21386370daa1aa235dc79f0af215cc2b68e8f1d723b2c33186271d9a3b243b686bd0c69027e0288429013d05362f785f11db23b2ca098ec0813f0144145879d0f36053404f86bb058a49cc3b481cd111e23da0e6c02d03991aee029828b00a2053404f90db24d2186495d82d924c209143fa888f0fee3b6c72082df1d8223b435d8e66911f014c1458051029a027c47087f924be236486d926924c209147598e391c3a023c44792a51cb601b416f88b31d59223e759879f28363ada3fbc051029a1fd446d88ad25b91fd6ab68619259d027e30c805303363a2c01685f3039a3a5ca0f85f3005a0edc46d88e1115a1fe4a0b92e7006a02042768e49008e0b0c09180fb0fc6027c0b58e18839b17cc3ce879b058a182c39b927309da1da496691ab2a950536028828b0f3e15e43ce85730ada1e6c0cf83bf0c1a17dc0a681cd0fea189c3318e951d36509474b82c524e61da490847f5839a3a3499a8e9708a718343ce879b058a1cdc284815d1c9107362fb88d92486073474a86270c4a3a348578e9a839b487c71a88d9248618341df861900a64aec16c9261048a1e7c2bc85730ada067c4768e57254a04cc74d93e30cc63a320a6c05300a2186414590db039a053476486d501de114c16282c31db639442f880290c6e4caca02445380a6436c9348e3f0c1a0efc30c92bb05b21e7c2bc85730ada067c3fb8edd0cc63afc3fa925f1c524f8476b940111b2490c44681331cca01b422947f58fea1fe492188e1111a171428887690ec11fde02990db24d238fc2fb879d0f361cec95286311cca01c42298e2924be1fe447094250b8a3b6c3a0c76924e5114e02993e1011e3b5c8ff94010202238472887f9005202020a6c1cd00a249a42fb9261048a186402992bb05161e743cd862508a61d0492f814d0fee1144a12880311a64f84710888f1c55234e3ce879b1d8e3b64447c6d520c249ca401c60d0f3e1e6c16281b51db238ac23e868e8fef0144145861900a64aec93481cd0bee18942299261048a1d040a688d9248624120a6c05324be0b647218ecd1c5a1b5407780810052394c16193e10056500446c9243111a1444099814d1cd11d0630c879d0f361fd43fc924311c2223406d86b10b8a18dc3b487410be21d9476f44538bee189431392690f3a1e6c71d8ec31d724a9436a80ef1cba114c3fc88e1284a171476087690ecb0b14939445380da014c92f80811c3e00a404784531c99073602990db00a249a42fb9261048a18640e688d911c21fe492f87650c4e18943fb8e3b1d86387c952808f216639723fbc5f700a21864934805321b6073446c88e10ff2497c3b2862524864aec16c888d0a2218647b8815d215e39a4729814d1c851d96921860d1c7e38a48db808f1d7e22cc7b8806d1cc9073602990db0bee18341df8051051603343cf85790f3a15cc2b6879b033e11440e686250cc63b5c75f84710d1e2354a568edb0f1e49ca0e6c45100a6)))) (q (q (ReplayFast.packedGroup 6 0x17de2fb840709211d963e287c9140117de2fb83bf07821aca3a0c83521b51ace20a8429083e451a311c71f0c4517de1df85f70d5310242098f4e8bef0f041df85f68cc71f0432ac7bb152119062f185dd0baa179c31c94c90f722a0231cc7c50f762a22311c3bf078a37522fcc0a1128917de7a5853d883a3d5a29cc3c3078a170427dc5bf0af513d6210956e898313047a5840f1e99130620c84091ea9124600b800f010d114e1b8955888a30f041df84cd0865109e4a2811d1381106e26494a8880300e4a5b43cfa40a106c7e343cd8c8a192413642df8b9e176434542dd8bea18da145d37920ce05d20efc5fb2acd073e2c795f6839b18ac46641bb9bba1ef46a8414d8f76363209ace0f0a26380a066c42d2555029625a8dac811347344cf4051a56e46ac0e6404f8c521aba026c9550cb224ca01ac6a10d2e35ca017c19b2c19000e001802f080e47340e7402f805e000c0f480a505ba014474f8ebb026a0134303860b037e06f475e8ec1079e0f342e288db115a1aec01a84ed24fa3932026c2df05ba000c01780511d7617cc74681e91d3e029401681df019a053414581bb0802109c75f933b11b6238445687f9282e02040aa844f009a013c72e808925f238ea213c79f0f3a49647468e9f06aa0d6c1da83ad1249100675e879f0af21e742b68e1f090e17e410f84571d7e263492c428b819a0534028802f1d7a0b740018ebb0be63a343cf879d033e071491480430c52387c2fc8ebe829b000c017805103d23a7c052836106aa053411f40cd800600bc0288ebb03d23a7c05282dd005a03343cf879b0516236c45686bb282e0554276844f02b639743478e4d28c206dc93e428b826a0a2c01780511d72000c7468ebb03d23a7c16e879b0b8a4cec1e78ebf036a1b6c8d44135805e01440018e8d1d761e7c35886bd026a3afa1e7c79d0f361da43c192731d810b7e028802f014a000c74680e91c3e07a474f814d82d620da028c19f0006053430586070c5e0b7405281e900a23a4474982df0f3e1ac435986a71d29014600181e9014a067c0a686070c160b743178050879b1e0c2e288db115a00d429e81551c8a05ac70840518f3e014416f86b10d921af43538ed685bf00b40b08ea90f0242c495b42dd83be029400181e902c23a720efc0a5005e000c0f4819f03bd0a2e00180cd039e18bc2fb849f0c5e01dc98241cf814a00bc00181e9039d077e306814d039f058474f414d8f3e1e741e0949e814b00bc00181e9019a1e7c3ce819f1c0e380c1e0862f0bee17ac3058dff1c1a1e0c700856d0aee142c27a8dfd1bfe0d541ad83b50f320eb46a9408986c20d6c88e826c805f000c0f480cd0f3e1e742b9857707d600bc7038dff1bfa185c044878d029a23649218f711bf2073c70083bf0c1a17dc92c81db03be18b4705852f0149073e00180cd005e022470381e91bfe1e341f5856d0aee0f1c21c81cf0c16383428584f50f3235f20e7c0cd005e000c0f483eb078e10e4044819f1bfe381c3c68dfd0f3e1e741aa835b076a0eb44f18d2f242617aa0a6d2992a9e17142f684011c010296864882f1bed027e3508c468113033416e802f805e000c0f4805182c23a8a017c161000600bc2fb862d0f3e1e7430683bf24b2105c0f48e891d4e3aac35e809e805f105c30b8055000607a401781611d123a747548051037606d491a802d11b6238445687f9282e020422780e901c6386c88e8e3680a3182c3ce879b24e61cdc3b484ed2a9e46ac35d402f882e185c02a800303d20bb474e929511b2490c9f183f10a223a743cf815b02aa392c72d830500e604049438149263e56d40ef8e390d5e12447594003819a0a2c02880031ce637ec0178e7701120bb473c4089878210843cf85790ae615b40cf80891d0a198c303860b1cfe3a0c36484fb0f0242c2044c4210be600b43ce879b0c2a1ddc9ee92c911b6391c45682c30d764adc27692031d0500be06680031bf60a2c73980510f3e0d842bc83550ae60d6c2b6819f077e18342fb802f1cf2198c3138e8504d23a0435e80891cf6504c8db823f20d20b1419b83331d061b7c3b68640811303bc21385f70c4e3a042b983bf033e18342b6879f0af2198c7428777242e236c3fe815702ba3954723810100ea0b0c8ff906902d602241098e17004e0292017c5f7009603340018dfb1ce601441f58055082e00bc21d8e7b0daa03bc260848b1d021894742809f8eee4884857402f80060a2c0288e73019a37ec20b83eb0bee18441b0835b005e009c0148e171c8e11cc8338e830be2235446c924327c642bc7b885111d0a395431282fb04d220bc9f2402f800639cc0668dfb005e03a470b816b110d00be00180511ce603346fd841700aa17dc3ce879b2496020493f8e850ff239fc31288e108e23a0446a93d7242e3a0ca56874080070144066809f0006380c209809f019a01440a688d90d5637f40018e0300c2436c705828d048a0b7c3128e0f254a37e430c92691bee073c16c9243005e223216fc79f0d5d000e229809f019a01440a688d90d5618643cf879d033e0f041e683cf0c4e0b7c2fb85eb048a380430581d1000613d470643cf819a014430c809f1bfa053446c86ab039e0b643ce8e0b21b601746fc83cf11f6383a1e7c09f019a1ecc70543cd813e03341458051079a0cdc203836106aa10742118e011c0a) (q (ReplayFast.packedGroup 6 0x552452a43bfac5a003a010c04d042a198c02684fe801f0f0c2ce804d09fe0efc1ba83c10bc61754010800f117a4e74345847702ea048c2fc82c723ad0f0e1e0804d042a19041e184c90a9a25fa1e1c6410556178c2ea8954877f178c1df85d507861a3c02683c109a60aac36f43c5873250fa1e1c3bf0782013427f84d2877f0efc0e983c508150efe1e285970bc617541e183bf0d12121c0b5888e878b0f0400b800f0992021c02684ff0b2e17542f383bf078a142c28693b308360484398441b867207ea205c53906ee106c205447f82ca0e6491343c1932a0f041e183bf08fe178c2ea868909620f0c1e083bf08fe178c2ea8689083624941ba840b809a085420585f889630ddc02684f4881757cc47143c1809a0854a5484b10bc617541e089950d150f062fb94a907820efc8ac914f22ca102c509898b001e007405b8fbb125517de32982ab0dc652a402682150bee2512464c21b1191265615586e488371e6c32085f70f36013410a897f05561e6c2f185d50836255634786de8c83013432045dd86c22552155c2ab009a0852155c5dd05562654aba46558042003c00e8654932b0084007801d0ffa105c32ac3830b3a548ca8993d902464da22eec5e30bba1abcaba83752bfa1f0432a44b1896212d425c8a128cab16e420b84ff0ca926362ce871f0923048c0ba4451a942529a20bc7c90f82281a155d5750bc6177415584c90db61abc9b087fd0f8219542ea800f067257f41b98371092207140fd42abaaea0aac22894a912fe124420b497f8f76289a4bcc3752bf91146aba849f05561eec22847fd8f921ff24b9c68728b92556001823a9297000c1b08355047525163e28a2092730cc49ca490586e2241227ad5fd0bf1105e1e083bf09ea4e9420584171e9913d61e083bf228a13d48ab4933870222f2492c59b231d241619a83b491c7063c1ce80210bce0ed4199924706c607f4471897913aa2a1c4e288ff8722384a471c59f0faa266c4bf89d9138e22ce0b28391245e0966148836b04b117e627f82150bf250d40c7906f1166238c47f87d5135d23fea1a85d5001e23fa471c5f9286a41bc2ea800f11c623fea9181c5067223fa471c4ff0bf250d410a818f20de22cc47187d51335238e27f85f9286a08540c7906f1166241427f85f9286a08540c7906f116609dc34c88e29167005c00e80d30bc6084429c859f004225e44ea894b135a265c0b28391018205fc40e89252a4622cc0a18ff5150d24964ea929d1389210e1ca8842920b1f544bf48e38faa2942459d39d07061e6c15d83b106c517e627f9361273a16741c1879b0bc6175401085e70d1617e40ba84c5046a22cc471821905460d8c1d888ff8bba5702471c3bf078a143499348b3a6c20e0c2ce8175046a1e0c1d8932e8f07540c1da45f989fe0f041df816b0bf2134c21945f989fe005c00e818f01a6003c26b80870bee24ac4d18a2104fa3b9a27fd39d26c219ec1c1859d116605d49d982150bba13fc8eb83b50736570227fd39d26c219ec1c1859d116605d4a7d85390f36008400783b1058e048c9ec95f30baa17dc2f183c1077e007415f8363042213fc219843925d21e0c0f6826a89ff153c51244278cf24d8210ac427054a08542fc88e30782008400783bf003a14e42ce838326c2167ca85867b016e05d409193d914f217dc1928a1b11fe27ec0c795f312e610e44e8807909fd23fe21382150706003c15280210b3a17e4a85801d26c219ec05b817502464f6453c8325128a005c518899501464e7437e865311c60e3413f944d11fb4d1443e48fb870219ec3d54637870245e2155c59905550f2e0ff80c72985085610a959b150108562ea800f06ea063c21382a5079626540e2821511f618dc18b95f313a118de1528a8111c617542f3903d0c6e472453c48fb86ea26544a2827523ae26aa10ac97302ca2a041b682a511c6175401080170bce0c4c19c832d14f21cc44e881430e0a0a441c8812d056a4204836821510b90f2e2fc8427054a063c1d485d50bce0f2c2cb888f0c6e1cc4a8e4637831e25cc4a28375002e007419c95fd043226ac06989d1238a0304096917e8797084c1528973128a2a0435888e30baa0f040108017001e179c1df801d14b61cdc091870b14e2410c829904b14620f241e590590c2e18dc46e9255050e091406080d31f9d23de2ca88f58cf64e22409c8130561238e0878427022a223c52d48d38b5e059426d947d294d22ce007801d29f6544c05b488f877e0f148984837870605d241ac5992a1d188e2ca850c8a731e6c2ce918e82970cdc0a5445192aa12b452a42ab87860efc9cb404d8bc617742ea83c1077e188c21984c708a20aac49c894b0a721e6c3538687009a1a5476b42ab877e0f04311843308a2131c2fb85e30bba175400b800f003a14e43cd835506c2000c3538687047602dc0c880d5055620d441b42ab800639bc7678ed71c4e0aac74948378bc6175434385dd0d4e20da311c5f70c4606544f146238bee1f1c3118a20911b16cc29746238bee0084007801d0f7a1f0c5138a250b1e493c9a186230706048ca859368910f1cdc3cc4837930a2a2452a86950186407a41ac835147619844cb48358cb2196c4c6482f8b6614c227fc39109fd200e88b90b904423e8a3fec7bb14191fde1ce92488feb163c3c4c5b30b851e0e00b801d25e9) (ReplayFast.packedGroup 6 0x1fb443587eb122e259c4e589750e760cc4186497592ba0e644f885ab1242177c00a801b0f6a1ee44fe897501aa27a48dd80c31fae122c7ec49758b5613344f489df018653e24b3c74b13c525460c888090f7a0a5600f8015028a06944e48a01141226044a88a6906ce0e2ca53881b10f60ebc13c89b1052a276c49dc74b13b124be3dc89fc924f1ef44da491f924e003400f84ed0246175c2f488090e6e00540c8891f127628244ae870b125e25d48188967028925d60d08125025e27c4198930e925f257400a801f028624bc4e5493b8f7a26041c5893b13b614ec53489678eae1e4249dc12d2a8a207c435812913c524be0969030923f202448f49279012045448fca131369233e2c585c2901328341c293a326c24e741c1891f0b1e003400a801f024606440ca8175013a4de44de893b1012257449089fd022a233c13e899d0742050c4e5812d0da640b2467c921013a546c4f4480990121f1c4ba4809813a194c37e858f0f3620242e185b3119e1f1c52448cf802a177c8dd86fd070a0034a4d808712ce1304a1a8927143a233ca8d4809864204541b3809d0ca60e142f2801b093e16fc23b844d0af6136449789a1033a202451b8a29050a546a4d0c85d10be206c43e9497075e0a1452448098b0a0e141488935139e29241d082851012269249ac165134124be0b2892f126a16144d0c4410b5e43824b3c9670a92249a4b3c32106ce0e144b383af050a152450e4967864204541c2887d10be06741488549139a287450783a1050a20244d0493b92ce24ec4f68a5d050a546c52049bd801a006c927950b016d26ee26385c2936f5774a4b49599fc23f9a48fc91f274626ea48fc9bd001a007c9ce891f0e3e048a48fc58f0b66170c0c88959001a006c1c18a0d26c206540ba8385136a027423b891f016e493c4e182852a3626da4dec53b1379284e3de89c8941b1e6c1c19198940f1f243de8a7c93cb28f43e189e4940327241908a0893f727ec50487cb140527ee3e987d91519278e148964893b30c547a149d5894a461a4e9c1d7241127467738eeb1dc23bf40748f78938f2c9c39f8ada938b047457c44c18d6613024e0c6a91e9526ce4a28432935f09b4acb8778935b1d5c12146858d0a522a4d5c58710e1269e2d384ab07da126a4cbd0250a2a40fa4cad497095a5462145c28b1a2e26543e48cde897f1104253880b11421fb4079845b092a01e41e3940685170a2c64889a71a3e4d0c68e89950f86337a145c9a71a3e265466f819116d20e2c56e859113a60a9419089ab1a16265c3e1944d1a3a2f741458985097e1e5a4d5c99519be269c68f93a30f8634724d3c9950f7a337a4cac995032a345a4d1d345103926561ba89950a8a342a4cac7bb0f82265468f499f89ce04ec299499b8b4a52924cbc87b2a1a340a4cad3d91a3912fe3a984be86cb0f2422c428b87520cec0c88b69132a0a2c092836485174e742ce85b30b861e3c9b093a31a160e0c4e985330a6a139c4cb81750246474401d81f50c5e1e0c1454997a746342c9b0847705170a2c2a48cee932b2da46888147025e265a145ccfb0b0a163c14585c30b3e16d42d98d0316d23444220816509b621c440e95b715b90a2e67d8d0308822b7424f858f0b0a13b432989d3032a0e0c9ce81910516337c5b4838b0b5e030ca4b881d104222743f6934f092a586405183eb0d262f7429d8d110f8634744c28753087218c40f6879686cb16c41cc817d103a227441281650f92345c1b285b31a16152467785910b86127c2638cfb1a061614220943d09de116432993611329265e2d8839902fa20940b283651a1614ec2a48d1119de16cc2c885c3098e2b7467d8d03124a50f41f584d90a610d961b289958f7a347a1b2c5b1073205f440d887b26864f64648836507020c845ee83af04fe2b724c5c37d0f5912fe29d8d10882353dc7364233845e08cc1b14041882212fc9269290801f023c020800e930b0e049f59109117a19bc29c497f8c4a22f432285d492ab01c41ff49458c8a189c29c492b87ae02c4240492581861104253942e87a316cc1e848e3808a4de41f486090f6118ee32380930899003e007863a9177003ca82488f801e2cea3ffc00f255d1ff600793328273003c09c4669801e19a2395c00f0e551e0e00787fe8ef3003ca694765801e436239cc00f29a91cce00794448e63003ca2846e3801e4c92344c00f28b5198e00794648cab003ca364641801e4eea31cc00f278917e600793ac8bef003c9dc45eb801e4f2a2f3c00f2385178e00792668bbb003c92c4463801e118a2eac00f244514e600785ea8047003c01144ff86e21e0a27ad1e10bb21132258c06b0e65121e01f83e288db1e742b6879b0aee1cc434886090a190876001821d1cd638641108e928837021c01d8174881701ac983421d800608742058e6e843b087410d8e26882f000c1b0835504724b2c2ee440b843e385201ac0350ef231421e7c4df0a150f0e0ba850d0a1e0114304846d07c90f06007823f0476023c8ed42ab80161ce210ac7c10f9234f2026c8bb113d003e0268215001e1ff420b87650706542c32a40218ca64d8200ec7571271005e2f983ce801f013410a8021001e18e40c782ab002e007406a92710bf10efe1ce91a48043013410a800f06e60aac01083bf067257ec883839f0f2e1cec3dd89b3130a))) (q (ReplayFast.packedGroup 6 0x116c079840d0929274e18b831b194127162c787b08e8b1d146668dd70e1637c24d9c1ff04ea52ca4d0c27503fe5244a34898e9333145c2899086930b2714652497f841a026a4bac7c50f72361a4a6d0870a26423a0d8c2af03612516375876f215506c692e81b09283180c3238240801b00344eb4921801a274a32ec00d0cb9003e006800e919b00344a24809801a26ca3ffc00d12fd1ff60068984878300341e041cd801a073237ac00d0de91e0e00687fe8ef300343fe4139801a04e2334c00d0cd11cae006872a8e6700343c14731801a1de2371c00d13311a2600687328cc700343984655801a1b8a320c00d0d1118e600686628bf3003432a45f7801a19022f5c00d0c7117a600685f88bcf00342fb45d5801a17aa29cc00d0bcd118e00688cc8797003423142d5801a1752120c00d0a71008e006802280bb017496d41a5a5e21eb20d0c6a10795007e2c885c28037054c0af9076802b054c0ae8f14801b005400d8809003e00344a087c91241007e00a801b1012007a00dc94d002b006c0d0800d002a06542f441a38b6646ea0d0c1950342090416a41a180360684a7a81a306660b520d1c1a30036464c0b581a48bd317a4490494d929a26844ba494d801a25043e0894c85ab276c16a8a088e5f0d9c39749df8b66513a00fc01f2b3926863db89a093b70b543db8a02928f0a443f945e9928e00342f4401f8f92007a4ecc1b928b9275e3fe89d38b2e179c8c249cf8dca1914373465d81a2033c01181390cb927360fc803d03e50c0618082fd06c5272e16293e0939314248e849c38e3e1e424dec58908821592049c09308d23e6a4dac4df278d1eae1c187aa8293002c00381488467000c119492b8b3624aa205c42f08151aa620a86a88d330d5caa1427784ee1a623c4c58b0f11267e2db899e8e730dcc8eb43cf8b160f3a31dc3590e7111be237863a936319c486a49a5885e4d924cec0031cd526663cd95108e67172c39941ada67206b228dc1650a35220e1b38882931f0dbca35498d872e54fa4c4c3972b7d25ee1cd9280856f0e4415b473986c21ce24aec4e30a1924be103865e8bcb09d42f2401587020052449c79b2cad1cbe1c5965928f517a63ed87d712821cbc4a6419d862a0a440ce40158cf65202006c92f001a0054a8980a10f921f144fe419f8b4a224a00ac72f033e493c00a419f8bd206541c1819f137a25ea0cfc3830e5e068c0cf823912b925ee39789a51405232e2c785c290ff028c9cc480389d6429a2f4c72f0bd11d8e36d826a8e5f4d0c12045e98f861f1c54145e59336030440645cd8e121bfc2e641a5834a067c1bc82cc8bbf0ca44e942d58f861ef454642578b4a48ba069c273075d006e0069625125e248406983370035034e006892f1242006c49082410f92250200dc7c312990036b12892f002a0cdc120800d13ee006c069939d1411034e19b82410f7627da00dc01b003f1eec504401b8e3e15144f6400dac4a005419b8241001a006c00f8a07070616740ba80b72a161f24050401fac4a005419b824102da05ac00f898d140d007eb128015066e09049ce8a06802b5894069825712ba0b5418987c3021e26644eb827f2b960e1c43d887f1036205c0b585df13ae005400f814312f604b47c3960f02f1177e0c887c902390b56069825712ba1d8c40182d50baf0deca9242d5925e17942ef85d70342003400a85e9034a067c00d80b702e2064416a80d50e5e2834a8583a70d4e09aa401c5d7001a17a40d2819f003604741bd82d50e5e16740ba80b70fb61f64a858a828ec7095c49781a5033e1d8c08e837b05aa1cb44fd476384ae06940cf876306f60b523b1c1a1001a00540cf8763010e07d23b1c2570b16034c006801b1312263c3b1856f290e26ec05b476392ba09fc069801f04ae00540a485df0bd21d8c203872d125e0684006819f0036143409e93d1016e511c40189e501463e7c7c388cb1f4d263e4cc8543131d26262c585df034217a40cf8989276d2576b12825701a624bc006801b140625744fb854b0a8615444f689f113be137c4ce813d016e521a4cec4df0b16177c0d085e9033e0b1c2858989a7a21d7c1e8495d8f82280a12bc0d32c4a24bc19d40d3ac4a26c44978989002a006c4da838507460bdc1d0895d01a62674060881904ea07fc8038821109e1ecc12b49b5925e280c50687b7141126c63e19625062624bc4cc89b112f60e2ca26887b12f60e2c40d9497149926c61d18191141a27ec53a49a58f7e27f241bc59d106d2636006801f1319268654687bb14e924be49783b12c49260640e940292a31bf49ce492f832a254449787bb0f6e29d2497c92f12a206543cd8975951a1f0453e4951867224bc1aa83b4925f0dd48cc491f86721e6248dc74b1c6509060ca824090130ce4b124295899a1b92120c191125e247c40482410f7a2982120c2950b6647a4404892f12ea170c26f85b30bca177c2eb81a1034600540cf801b12a22604286816b02da03548f08407098e10bc343844d048215ec1ad963504e2246c6fe8e191c6a39cc7f98e94925f0a542d9891f101228244f6858b0b8606444ba892f1303177c00a84cd23c125d62d98015003e46e499b83d092a3177c00a91f6924f04f40b59230852b06444048295124e20240c88295003e00540a281a112a225744f8812f0732500c410881f1046) (q (ReplayFast.packedGroup 6 0x248c49e8545127e16ec43989690732280a439c545127e15fc2138a5f031e1f1c439493f8a8a168c3e48873031e25a40b289e9103a56dc521493d8a8a298a491c5e70a8a24f2439c54513dd02c605580b10045179e2f387bb274621cc4c1818f124521ce1cc8177127d179e3dd85e70a9e2a3a2f3c9b90f82153451185a3076e0ef41dd85e7147e16043e485bd26c22814329818f08b225f4439889a8bcf179c4bb49b98a9e14fc53343db8b2e04fc2fb853907b526ae2cb918492ef1f14542496b8af6254e2379360927f24fc4a94963873625861ba95fa92bf1edc53f417d82fa291a4a4c7bd14fd1cb62ce84df0e5a0484287487382ca21ca2bfc1270afe29642c28a328aff15fc2c08a2c927f294c2568a2091c70e0c2ce88e3106e012483383e90c0a1eaa498c943084e0282491c7c9141522d64df85ab824e04744a1451f86ea542c0508942824f16ac28f8127032a27842a089f28b57147c093819513c216ac4f388b50966248a45ac1950a3e248c0ca851f0322257c45a89ea8b57147c0ca85b30b56513c4ff45ab832a147c49189eb137222bc41295b70b5524a636294e8916b0e644d547eb8b664aca28fc191129222d4093851f125224c4a2785b30a8224fa28fc8b5024e0ef41dc83bb12c628444b08a15289e0e2c2d89497018616cc410881f14321fb43f5812f093a1ecc28f4963916a25dc2558a1d12c6513c2d9854112d525de45a8a2b289e16cc2a08a4492931f1c4a48127143e25dc2558a4a92ef25241c68a4b135606444bb4a0985ae0ffc2e7800707c925961f283ce929f01d48f048b5929e22d44b28a13089e049c3e18a25144625f45278a090942289a512c58b0b8615bc38f92ff2a563fc428748b59426162c45a494f8322127c4b28a13144a289c9d187c3129d289e1c689ab27461f0c5274a25a7461f0c4be496592ca06440938a2512c228541c6817d8186129c0be4a2589660e343de8a21930626ac5294a1d871626aa50bc62b05a512261f183e1000e1222509c191071a284c1dd83bd142e05942c285b110e220740938549125256dc50a4a17824e15244b04a1392d2049c50b893d0966280e52189ab818605f24b2c7bd12a5256e6f7883692af16c4439493789ea00241f241278322049a48cc1331105049e48c84cd024e25dc3e38936923324dc09383b7142628842c78a1d135624644b1838d12ca129c3e38977249e255c9b0836904fe028c329845d0f86229450187f12a1e0ebc190895a9357049c50989ab144306444c14a1d8b1a24dc09385c30b6a1f1c1c1950b12ed0f6e1ed93b69437057407c4a138f7a24da506c2971469280e0c8897c937316b41dc83bb0d2a582a4d5c5b5119524de0ca81270b5706444af417d87720eec2d791d502fd049e09385b107720eec0be849f098e28ac512893082fb16ac2c781270b8616cc49b817d0a7628ba0bec93702fa16ac2c785c30b6614ec52284270b620e641dc83bb0186525c41087ed092a12bc29d8a64926f05f42d5858f0b8616cc2b8856f024e16c41cc83b9077626ac06194971042207c3f687eb092a12bc49b8927084e297a4d5ca2b124e290a49bc5b1077a0ee45178a2d025e150c28f8a3f0e76270a0bec5ab024e24c40ca89230f8e109c4a441278b56163c09385c30b6605f2093c9b90f7e1ac42d581270b621e841db83bb093e24dc4d5894f271a283450186531152161444e845882fb16ac093817c937316ac09389b91413163c2e185b302fb16c41cc83bd077224fc097943f02fa207c2c287eb127a147c9d18775129d26e626689489357248c3e38948824f16ac2c78127099a170c2d989ab018629142d88399025e05f42c289b8935716c40b291b5103a20844f487ed0b0a26ac52289b994864e8c2a18a4e93570ee41dd84a70929049e22785b107720eec50e89ab1442049a4d5c0c3024f292c2d885ab0b1e05941db83bd07761f1c3df89eb149e073ca8781d30dfa26e452181150b0a049a2d5c5ab1356127c26384cd0b6228243de8a1a94131ee451c49ab8aca16ac0b283bd077616c4504812f1426295c4d5881d236a24fc0618a4494271594504812f0b620e642d58165077a162c2e18a450ade15c451389bd142624fa504c5b10b560e640be85890afa170c2b785711412065449387bd13cd289e4938a2e941316ac2d8839902fa161c0ca8a088acb16cc00f417d82ca0ef41dd8565104a05f22d5c5ab14d616cc513801e945316c43da4a2787720eec24f8a5312a616bc512c0c314431254507c8af104a46d22d5c12f0b560ef41dc83bb073250fc410881f0fda1fac28f87b314a6283c24e4a1d943a288451c84af1261288625384a5129128765158a4b096e24da50dc165076e0ef41dd858910e6226c22c8659032a27fa509c825292d26ee2c689ba941f030c4a94a0d87720eec249849501861a544a44a098f7a27ba503ce6d10421fb4350849c9407254c0e9893c940316dc8dc49fd93fa03140608b9893fb31ac0618b4a84ab05ac12a812293f73dcc3e48f730f761f046b4470f8e620632166c11d1651046ea438121052e0dec19494e3059a000c9c280910e1e04e408d470f852e0ca4a71870f004527de1038351053a08ec8cb8043004527c60da882c93db0dccafd49e987760ef443849e58cda09024edc4c90879275e220817f103a208444e880b0fda) (ReplayFast.packedGroup 6 0x37ac6e09497103621ec4978c190cd25134664831306361e6491687971a2a1c9433186389433284450587c71ab927e65088c7f062a27e41c48a19175e20643e18821103637ac427887b1b8255249c8873b067e0ebc1898796943328444fc83ab038216d4a2787c71bd127e65088c7f075607046ae89f9175e28642658dc1034228ae60c8a278cfa1b9a50cca111aba27e45d78c7f062a2064410880b01820eac0e08de91b82036406d86e32506131c6c143ab9422070418a8da51416357450c827f075a09e41d58c1918fe1f0c6f58191175e16c46e080c32b6e208440f87ed10d6586434987b32c72345409682eb13c6071ca7a8cc89433284418a8a0b1aba36940e08949175e0e2c3e38de91b8216c425380c32b6e5104410807f0fda360c50c96189447227422d4a21a50a4d3a50fc4a701861202505c195038123c603f84ab01e521de5058b3c8e231c444788876943b1e749054a198d260a5250acdbd292e2eaa371c07f2a81173637183e6809b01342e64561809a15823f3c04d0fcd001602680049187013446148d1809a234243bc04d10ed1f9602687e48fc701343f14a13841204e2508c7bd013d282eadb8c02940f0dcc10c4a058b0e1c2c15c4a03814627fe0ff8275045127e60c981c093e7133437349f18d461de23efc07f0fbd27be69484cd086d027e0e08195013d27a606080c318cd216e8da880d90b603ca240c80d2369027e4a481c1062a2ddc4dc809f099627a44978be9073216c41b78d43292e20744118903122e12043db8d5b289e15bc2b889271a9a161c14a86930f6a1cec3c886fd0f4a194c91549eb821e1bb2240c3150732525c411891710421fb4405881d018624bc5f4836f0b62132c0b285911a5201fc255944101e6085c04e821b0fe6032414787b71ab61b9437386930d4a1ed424c85d50e7610fcaae92a1090127a60e089b9013e132c18a894916ee311c6a1944f13ae2fa44f3c2750341275e33e80b50909027e4dc831512922ddc0e08d370b12027c1cc85b113ae350c061949710421fb4ac2961893af16c41cc8d37093e13346948d4301861104a4b89d7103a208404e80a3113a1fb45f4849506fe465c329840908b1027e69b831512922ddc62380c11a8639b42d788210fda027cb0c49e18866276e315949a93731ee46ac49498322070214cc3d313b507060e08de512921ef46ab41c18f7626e208bc20706fe0e942e594ab0382190413689af022e2aac14c85771661270e05a951e937f0274a4349b992921f246ae49b783de183a4d4c279071207fca31944c93271954a2e497d873e27b24a4c18f1292065a4bbc27f26d5255e33e922a92930c544ab89771bca02841ba894918f224bc6cf8ba9073216c408e8cc30f6e1ce46f183130432343c48595450522208440f87ed10d60adc17287b3038e1fdc05c962e92930474661836d17520e641ba881912921edc6f149499752059410c8d0f028e242c18b8291048e25224bbc97706ea57f44be497792ae1eec1ba897d0432051c68a897706260c5c1da8cc913070d6427fc1b5232605ac27f4977975e0dd410c8d15025a0c5463f80c1067203647ea495792ae37941ba87b71bc657f46098315175231e413a81a11b75255e1ba89570626475c1ba897712fb1f043dd8dea92ef08643dd8147062a2ebc60c8c7f1a2a030413a812d01b23f4a4abc37512ae0c524b8cb3d04ea2d1a4b4cbd904ea30d24abc7c10f7637ac5d78c19043234540a3812d12ae57f463f495784ea252619c9076928719544fb48b78b3a23d2123c81d103e1fcc435824686cb27c43cb4315916e25245918315249e2c7c3e3819515d50c564a48b23116e2abc4a18aeb0f862c849a18acb0f8e2c7c1c68191273a4d849d185eb084e2a7437e86030ca6199c5898b0102ca255c55e86a512d22b6418a829112e20d942208b0886cb161445b86e5052a127c1b28af692e30da444d889f114a21bc43087f126ae0eba4b4c7c7163e1a943e18b21116e17e40f1863112bf09ac14a895492af09cc0d08b0892931ef45758943832a22de58e88b716461f0459087c915d6074c2a28b12927f168c49ec4a31263110473680c70d4245b245bc7bb163922d66f6922e8dc7002c27546858f2e1b9c91686e50c4a19522ddc2070d0916ae08c813c8aff0f5c21e451f8c120f821dec3770f050eee2ca83cb0f510ee697f89c30ce6199c1dbc7530e9e09020bec20d0271049e371857b0c8e22f2026c5bb024e013453b817d12e2063c1db417d8b76049c0268a7702fa0ede3e189f882fb049c2dd804d14ee257c09385bb076e28cc4a181270b760e640be43b78b76049c28f404d8b76049c2bf8a7f009a25c41dc8a59116a161c1db83bd022a1c2c27e83bb116d15fe2dd812712620ee42bf85bb024e28cc026897114b216ac1ddc165077a0eec4ab45aba6c2194c9ce86fd076e0ef41dd889b116e118427e809d021e20da026c1270b760ee452c818f0b5627e44a189bf022a1ef453f804d26c2028433d86791326028c519404d824e16ec52c83b7077a0eec3e3939d26c229bc37e86530cf228cc2bf8461009a13f2334c321071626da1dcc5bb024e19a44fc83751286063c4b88a47077257f44d443b9818616bc1dc83bb140d248e2db85f7031921ce1058209214d19a62dd8127274625222f3c7970cd248aa2ddc7bb0bce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29d61c6839729b529760548a5c892315a4273849094df481c01d84388e1f0e943874a6b89ca14ca534c37f047d299e1bf813b027e06140c185f721d2178c054956494cb137c9e389070b6e0dfc959899f027e06140c185f70bc61e44054809b25724e1a531c751140218ac3c14a4d93de592c5264a61a77e26c22c9c4df0ef20edc1ef859294bf178c9534a5b827e04ec2f18a5a94bb02bc2fb4a5b82760dfc2fb8123015205d42b5809a94b3081c2e44a57a39a17f48d24a498b6e033c524873094ab02bc529c03b106d29460918023015220da527c9ef149b4d2c0914a4b8032292627390a6948f02bc0db823c8b930dfc2e44a39815228e2522c6810e69290e2a785451b6d290614e8892947b01ac8354a1593b21902505c207047127e625684b51a6527a625684b51b2925de5c99513171d25c6385870316b925a64b48bbb0faa2ee24b4c7cf0f962eda4afc7bb0f8a2ee247ac7bb0f822cba464c7bb0f822eea459c5e306c51fc63dd87c5165911763e487bb15e5093e038802282071904134409192ee0eac3f883c90b3a4e7447a94fb032a11741bb879b2be602448eb8333049e52240818a14849f0f243f883ab06ee02448eb8333073a57cc4bb859d273a23d40ca845d0f3620dc15f8363020707f44af85a30a9e2eb46638c171166344a048c45d07560f241bb87f1012257cc0a389770b3a4e24333939d11ea53ec0ca879b062a25c44b489f907220c7c096810329121314a758a151faa03043b0824f211d040e2ce83770f3620dc087906727660afc46483b10666040c1b182112932002404c81230a0615ec2cf833d01c603a47b748c99f12419484285510a9623224bbc3ab0792548c2ce938913d220dc9f0897693d31fc41d583c9273a167447a93b312ef0ddcafe8976939717ac43bc6a50dc902461d583c90fe24e742ce938910ee0ddc4f491d7139653ec47a9489032a1e6caf98a15012202dc01c8a0a9477076c0fa4a0b86ee57f433381f503b60ef420649e988ba0f241d587f129f6167447a887729124e249ce8195062a13144f48a0b13f128ce7e48fd3029e3bd2505c3770f3657cc50a8a0a93f327e46f14a1587620ccc96b4a0b86ee57cc3b0912693d30f2443b83ab0b3a4e24a9193e112ed21de1d5883707921fc49ce819514160ddc4f491d7058e0e742ce88f5271211743cd95f3057e0d8c0fe895f07560f241bb95f30ca653ec18a88770f8205946638c171a26368c148836b0732028c9804a0b87560f241bb95fd13d127be0098007024527a61d583c906ee1fc441b95f3032a4e742ce88f5276625dc22e814707920eaca7d831513d203647e9890b13f21e1c800497786ee57cc19c8c8092bf378c6618ba911fe343a43bc7c117591fc61e4819507560c5405087f103a615143e28dd08fe31f043e28de68207006408192b489fb028c9a2445d831e0f22206cdd329fe378a1e4c3ab0792109c1d587f10792493c18a840d08ba064427e827f10ed13f627e887712be1f0c2af8da292bf1f0c6df48778f86305a27ec7c31759117620683ab0fe20f249ce924f062a4d0c2f5845d12ee1a940ed95c512be1e3c318445d87564e8c0c89343273a1bf49b08653249e0c541c6845d09fa21dc1908669289a363c6d9887d1187028c08a934490ef32b4659855f8146287a27ec38d10ee29045e7445d97162e5459e8b57173e028c22084a70642161422f935d289910361d587f107924d84329924f062a34dc5f480a31a861104253819116ee16bc06195b710b620744108079113a1fb422e8495078e0fac20689ee8793157c18a83ab0fe20f2427e8a33175636f41c58a15103621ec4618de7064e5134a1a8c1491874d0ca1a8cc50cd230522afc7c709fb35641e487f107560c5451d83831ab24e749d181910f5e50d437e8d4d16ee194c50585b10732350c25780c32a36525c34a9441013a2074410883711721fb4475810f0936126436c85570abe0bb617684fc879328f41e48a430f86379a1e4ca3d07561fc418a8a431b7a4d0c66283671b42129c220858f273a4e8c0c893610dfa37444718bab0ca616141c594970b5e030c40e88211036217c44e87ed10f64d3c22c8495013a028c1e483eb106e30546c0810f0ffa06741908d1108720ebc3aa84051272230a521c7c71479290640d83670642520a51fc38127b128f618a8d591a6e28cc5bb8d430fd3030c2d795b70d2a1fa251dc7bf1ab528ce0c887f194660eac2138a3b1aae28cc1d583151b3e36ec51e811d1986544c60980a304fe0e341b393a326c2373c3298585269e22943f895ec947b1f0c6f14a3b8f920eac3e08d5b2746515251cc0af004506a60d481ab102128dea448836946b0e0ca9193d9024516ae27185aa946728cc6ab87c71bc128ce3e487c51ab12866a2f8cda94230e849b94a0b9422282a4bbc977143128c68a08d10945f58844164a2d913a5242515c6550dbd28665e2827917d1284613f82831ab1282e5f482851829230e4618c47050a31ea461c27904fa3562408c7e511851c5e1b781ff0e2d158e2b1881093d327a49f949f998fa305c5d6819f1b45093e63e873f049d25266d1873f19ed0eae18a81c114220eac4a489f91bd2132c0ca8d5d04fe28aa4fcc285050609f46ae8c1918fe1efcb168dea92930c5450883ab13f2282c6ae8a191bd20e344a48baf0f86) (ReplayFast.packedGroup 6 0x2bc52a808700d601a43e7901b1ffe404c7fb86c110a9188e2a68974815f16e426b8035073e12e465280af13a202740b587cb26c247d431193708f9725a43e58c811ec23cf44a186c1190d32960c7811698a3314429a4a5b94b631b40618b4c8f9f1f144fe45a18b42461a1cfcca5022e03641b9839f2be620c41da964b006a1f3c26a92472a02556c35747cf86e657cc66347cb8f9e1f543e5807f1b151f3e03f8d890f9e3632052c7c10149329608b83732be6329247dd5e511f532963498035022e063c65680db116e331c4648ca5134a189c5a34cad822e063c349803506e616e406d88b714fe32b405492bd1966232466184cf0db6252c6638c39991a329426f8597187215ea663d19d0c4a4afa61cc59707ee14a429c8c3899871b9c5a382352a9932ce1999460995b1a4c4e886db1192252c11f835d06b22a1c3138625194b169429a81250a9e3284061817b10421fb4b0c87bb1b6132863dd8dcc9937153c2a28d9c829b15342a7814c9927082ca6e45838b0616043e08db0991b1f043dd85451bbd32064cd80c11019250e3e587d51911124629a852f253e137c24841e183c2250c1b14c7d873a081c1b982a323420efca0c965a98f3081c0ec89d9147258dc2ee4c678fee07640564c5980da471a4a1c29f03c6250a383c707174d188e26f862293d31f044f44c57a012440c0718f4498a706dcaaa4c5189ca1d7a618c4df186630c40434c3982ea26ac51c9645271530d68fa90e50f6130ce01f803b0a1930c6033806b2371306694785348ff71fec2984c178ad2159c27b90ad0a61304e48281f4980706e40fa4be9952a56dc52144b9896a12e43e08d6c951b03045464bdd8032002cb25892292eb16e44ba87bb1b1512f625684bd17b31eec6e54bcf8f3a1a0c4a54bc5886610ec5d7c03f29692eb60378ba980ca07e25cfd36302c2057c7834b958b9e40ca5c5c1591e291af688d86b722ca1af48b546b78d6e1b248b34a8d818631ba517c57b12ef191c3434905911249d429a4685a39a14ba1b2c0651f2900d608b8035151a46b201ac11706e657f408b8a07006a0cd41b24035822e00d40c780d9120a255c50386b106e62e2c1da86850f2e48b41ac835b070a127c39d872b047e1b7c04e817302d628bc34992bd276e137c2bd83c70b3e14ac4bb8a690f7630f445a8c2e92ef25dc4cd80c11042202c079815d02ae3f124bbc7bb0f6a25dc5ce8911113a228a5a3c6e5139e1aba482c117120a045c01a818f06e616e45c591d7076a03641ac865f099e2e544838b47010e01ac03386e70e5614d25cac5b9022e00d41b98b8b076a0d6432f84cf23ae1b9c53f86e5139e1cac357926b0f252e2e19c8116968f165c26f84cf13a205ac286923d230929f62a2854d0f7635fa534c7bb169d221e916888693631eec62d49838f7631da01ac117006a241619a8983120900d601a81172c5a036c4d883730432182e19c91ad0f3220b430583b6806b045c1b995fd022e29f42dc84d3031e00d406d80d914d20ce48d68799010a020c3a9874f145e1de42e481190f8a27f4804815f1f9929a64e88a6902d6299e0ae904101c63f322e4c20b0046112c5304035831e0dccafe80db01b216e401a807f14d20dcc10c8339076a0d642e4923f010e01a45a391032012299c89c4b478f8a27f414590211fed29a679e8efd14ce3d8201ac0db12ea00d44fe901a94cf1b044fe4a2f86e608648d68a2f0f3129961db87968c0f08fc3038238864715dc191836294c3008c51c809a947f0edc82a9500815f02bc9e689d0822f28fca89811694b703140608b9a822f045c2dc89fa949b313c3e58c4c822f28fca898a4d147e298408b4a4d822e16e452d8a4c94c319f4a934a5b832e29943a98a60949b16e40cb8117147e24bc53880b50cfa16dcb0b9439149a296c0c64117822e50ca46bd1a705710f0e3dd8d3e822f28fc08b837f0b6e28fc5bb84df0b2e241c5a38a650e56299c1db8a0104164efc46b8a6902d60f0c286842b0db92dde3e487bb16bb15146aa4b578f76328a53fc6770ba2173c4ec8a7e968f165c26f86770e46143c285816b07b2216411e4a0d885210747a64117941a045c19b8364967b1f2459e4a3f8f922cec3e48b47147e2cf25a3c7c90f8a15146a84b3d8f761f146b34b3b8f821f146b24b1396762c4c5b94b3b818603145a24b31886600fc21d4b2387ea18c2590c93f161d2c7e315843a963b137c297807525652c4e0608c4296131d442c9c7530b252c061c0856909ca1eb452288bc959309e46394a8395922a0c58c4af78f8a2c5a52fc545174502b652f80ad00452bd655c8e6d15cd2bae193934095b301b48e24acb9f7e3d8c06e901c957b22240fb4a9d8cde45dc3d54a918c9659324e9ca9d13a62a44670497192e22e92052c4bd01492ade1428279190d2a764e98a9c955f06d48be4aab98de030c5a74a9d864e0c846494a91864a3232547ca8f194235a43858d52951f4a6c651870319352a362ce87530ff928361958a0c9513139c9cd4a8786fe0d8ca8082070d5d2a162a28b1a89ef15a427b4a83965e1c2c5684a818a8a153c58c49d3863e274a341c6830ce2090252fca5f004529862db859b09be2994530859294ff1abc36f47598eb61d649314449889214e253ec4bd095a12d46c94a798f220b1c3cb42bd80060af253bc44b076d)) (q (ReplayFast.packedGroup 6 0x322225fc19f022e12fc0c78a68897f1eec0cf8623187a2b1401a8bcd0146168c2c09545104215344d88c6f018612fa311c11712c60d360cf834d0f82318a1a6c19f022e08c43e0803506ee2b0c5e5818f273a2d3437e834d185a231c2a28c74869b0e640b280a3096a0dacaf98c3b2a8a0a4418b881d1042208c1a6885f10164d5c50d82b4873f1f041cf42db99aa22d4690419f822e1eec3e287c1033e0b6c6d78dad0c17074c2a28d9a85b7067c08b893d0c16074c58082db0c46063c2a28b888c4700d42a2862285b7045c49e82db0c1700d40cf87c1022e2c145ff8b030f82182a581c18f1721182e13a860a927b067c3dd893d1726063c08b493d8f76067c01a8c01160e09d40d08d968c4705945fd8cf51956551449f881c8c1706846ca419f822e063c08b860b0c4600d449e81d30f8a297c2a28af7033e303249ec7c10f8a135c610819f176d188e01a87c50f761fc4611819f031e257a305c117127a188c9b0866712f6182a311c035127a045c19c897b0c1646b43cc85d1105a4ecc58194710c452c0e44390690b2e4eda580c72123b250b419a85e90ea61e4a311c7bb0c46151460889b31b7124f608b818f0f821eec49e811695831cec3ad88b515bd24fe1cb929c927b24f445b8ac1127e2d0c4d98b9a927f067c49f8c0695832c84551493d8b46373449e8bba9567063c5c9454f8a9e15146074a858a9a153c5fb464f8c9e1132530c739010d1fee3fd852e8c9f193c1b14975809230d23e7c5e314c11ade26f8b008b431f3c4ba44a389461682164c6cf0d6d0af616482bc813f1e8404f49678726259a472cb3d24490bf617e88e494ff00d40484a57885a4c324fcc2071f85177e1d085de92cf04cc4b349af874a26ba028c41d00a120ae1c4838b1695045e3e4811713f220aa51fc7bb1a6125a61dc896891671d5c51f47db8fb21f6c64347d58faa313208bc7c91166045c3dd8d4a822f22cc1e18117116611743dd8c4f13662fc252ac7bb189d283e3dd8d5489270e5c35087b509261cec99148b3870622cc10a93d912d3151469a48b3822e25a445983b9141e15146a04a0f941e15146224a0f8a8a51d44d98be6916722cc5078a538f823132507c11727fa153c4d98bee92d3045c2dc80db09a6283c4b48c4b15721a544ba911e92d31a8488f8969154d283e3e28d4693d31f1464f47d58faa312a47ec11511f925f63e28d3a92eb25a46258283177925a613e827517d9250e5de80a31881241e34b8d4691ef34ec1418be291671f046a4482b95ca128c5734725a3b21c9412047cf850a2acc13f8bc8838b1ce49b64043838a011c02188368e7300e4529415183e6432c0fc403582a21f3c08b80350e7105460a8962d022d1f3e08b81512c5a00d426b41e1840e07823e5c7bb15fd18c6a3888f482a3045c0a8863111ee00d447a8117006a05443e5863111ee46b439d87bb158a2a94aa48b108f9700d408b81510c6225f447b88f48e7322dc47a4631806a054408b88b70c471eec54245839586031c58744d78f821f14595446d807e0fa220bc3f5015908be82a88b282a3045c01a818f02a250d43f84151845e05443e28b0d127e2c0a119ca3902d64e2a117c7c5154105463e28ac0815b1d4c31840a590b2516411d4035815a0294497811706e6029439c83332be6081c1ce80ad006a329445b80b30fee0efc349920d1062053453f86410f3a0d8c82a822f02a21b6c1e080710a6905460a8843a845f081cabf81ef2432282a0a8c0b907d627a446485a5045e283c24d40b3a886081c0f481d91416517451c96370ca902b60568117014a1ce41ce8207006a0dccaf980b30666054420b8a71016a522c5058003046647b463e441786e6081c1ce83230b6e060c39896370a664674ac883be82a30dcc10380b323460e7493887f718ce18a40f4963719260902056c5b909a6045c05280ad02a2063c1ce820706e6483420b92df06c6224c001894b0d0e282c30294cc882f1ce419983732be631f20a8c11706e602941ce820702a255fc629808682a3029408b80ad073a295c1b995f30e720ccc1038ca5241a31f41b18893082e05444ba40ad86e61ce493887f70c5207a464986a6814b0294538846d194a0364a1a8035191a241c1e98119015a0fdc041843888db029401a943502990e7e3e28c8682f737243508c86815f1f145db40a5822e0dcc98b811706e657cc652839f006a02bc05288b70dbe1b9453f866b01b2323426f859702f6020c217862282f7127c464822f09ae05ec29a873b2a9208c62a787bb191508be2a78ca082f70dcc64684390b2e0f1c0bd89ab02ea11b4b22823082f723242c181250b4a194c1b991c5002201cc22681f503f2000c11783b106c6153c9bd8ca11872030c0bd881d113a4b643508c6289af0dcc44483f507ee07d40fc8241036e08bc11a83b12c6e135c1198a6120aa08b2311c431276e142c8e28c18814b329406c80af022e0dccaf985b9194a0e7c01a83a909a60292118c231046a0d8c1d881fa814b029410987cf20363ffc360828b0c464d842ce866f1286404c42a8ff7087620ac3e5494387ea0b543e5c7b32039188e4b485a5245e20842a787ed190e36b41778dc88973133c37240af8b7202bc26784b889af47140ba8597191912e61cf86e4815f329431180d90b72135c01a8117073e12e465283a90426) (q (ReplayFast.packedGroup 6 0x1f5450c87db015d1fee2ea917a8fb7286400e94fb11911f6644487fa8fa7031c0608b1086e3023c011424984922954168824914a653ec61342498f761f543e982490fb231fc124833506e214ec4c1927b06ae57ea3ecd4710a8a31da3eaca1928651f4e3e9839f05a253ec11847d38fa61f6c3ea47d385a254cc52687d90fa530ae5898ab8984f1f146154a558f7630ba529c7c9184e0b44529883514a9321e2ed953c8df31be41514c81887e47f2472c7c511c91ec63dd87b098fb1f143dd8cd298eb53ec1684c6f83e627348e94a198f9207040c78a1897ab1eec5ea4a1993d20b442138b56920f1a844834215842a2862633c74b19bd2d7659e859918cd092e90d87968383063c16881c106fa1664a858c67049507063e481c10f7616e44fd947116b9183e39e874b15bd092e12582d0837b06f4307472786fa50d441a950b0945070e39381c298cf543c59e47d38fa6322a531c42705a1092ea85862282971c9c090814a8493543c2cc82d0848f0594096824702f2092c124937688a30e2c22848d1872a47ca409c2912a8a303c40e469f85220e3c409469b8d361a7c4684a0d98ce28345314c678832108c2128f4e98bf3d742098f5498a701241f24c3ba97252d261cc075028930d661a815f02c23c3a61ad04502ba3d1a00ac015204a055c78347aba77a34aa394c6250481103661a840c8d031a0439487aa986b150ca7345dd8c961772616c5ff23c130669d9850c981f0dac42f93810fe53006aa2953703392fa61cc881b121a46d4a0180b9024a4e84a94898c926316c44984bd9872e4e4a5e5d375252d2f263ff826a961b0c848c88968931b0e845864043870616749b780428703217c3f981fd0701199626292d687030e0433244f78a6a13dc46688bc90a70bbc429898c977b4234adb40ad8dbe19540ed80ac9677162c287488b911651ea59bc6770dcd2c8e0fa8b21a2564d3238dc71b0bd1284e50982d692370a4448d4ad18882031425385a727052a9e13981a0952f52b419d4a85ac6e26ba531d14d083e3d72520c3810d022762509c9550bfd283e9068a5093ef081c1d08a4093831acc4e0494783da484a2ffc627239a09aa1dec36d128d0de61bc83bc836317fc0d849f1a91252540a2497d8a76366a4b4c32106ce0eba069c3690712034a472c7c119a1228e3e28bd8877304cc0978b6086571a8493642d1803a14fc04842bd8ca60ae2054c3a306fe081c05441c386f20e8c1958297263a0b44167950103860af42fc83b8838316e429f81c09117208c48b888a8f631f0466a472184f609e459645a18b422a9a332c23b2aa61ec232ec28317dd182e099812f152d0f0e1c18fc3079a083c3c143bd836a282a1dcca130cc905f619881d7139a19747e1817d2b9d078652c865d13f102a60548a1d0cee195432095508153081c1d1837f232e252c05481e106c6099c06889f68617447441b4259997e074c6684139847e08f41ae8209036e04e41854215a8be1cf467041178e7a2daa00ec7c9003a045c10a897d12d20f0a08bc117003a09643dd87c50c1636ba12cc117003a1f043e28dac822f045c4bc87c1003a1eec6d8811726c219cc333939d006a326c3968043077900762dc825907722a14472879b006a16dc08b83a511464e749b0859d07061c74390871305be1d944a094ef003a0a8a451c3b9150a188a25cc52d0f2111769e184b88773117454281170f92228c1dc85eb27865392451c11704b22a1422e87c926c20e0c3338b370f06298c1e68141106111763e48117150a1eec6a585a308ba00d456880a30b7227ec12c85b70a9a15146988a0f09be165c9e38ce307264f0c451889b121a04a436f93c926621a3a094c6930d4604a2451c8a3275e0f1c32989f10a152b463e487bb17e104a63da8779025127c64f886de952b1cec8d64a85831e096200ec1410039258618f836b05220454af7473595222c8422644ef89de4b622a7c4e527dd09662dc819704b2045c2a780af2bfe257a2a7c117073a096401a896111924e749b086670ce60ddc8eb833300860ef454a44b586e20ccc8eb42598b7209640cb43cd8d4a55f212cc25912f2045a12cc259022e0e7401a819f06ee475c1999361273a0b7c98883cb0e324b7c1e6920d248d128e3e087c51841096608b897904b10ef61ce83cb16761a940fa826b04d20b6e03292a9041a14e441b4259877a045c16d84a301464e749b086670ce616741bb91d70f360e7425a8165006a1f041cc897b0666010c2a78735034a07f42a28d0d198209645f4454f87962cec35281f504d601e405c885a89474d843338673273a0e7401a854f118e0f2c59d80430d4a07d4542826904d6020cac742db822e0ef41ba91d712f616943dd87c11a4248bc41087ed06660b6c3d984a31b992b063dd87c118490ef62dc8197077a135c08b95ff0fe10ef608b897907792a063dd8ad2877b23d49b087c10cce16945409485118e0ef459d8ad10d4a2b0459144a38186128a5c4c1d703ed2d461d0925a9677076c1de4b21841e09a2586c1d71607438c7e14a1b8006078249ec31b16a1188e2dc94f3167502be3e080ae897f0a442ae95a0869b1c1481b419f8f821eec3e28df2822f067c08b834d097e1eec63281d30a8a317a25fc34d033e045c25f862303a61f142a28c728c470d3425f81171d3217aa2c0c7bb0f8a) (ReplayFast.packedGroup 6 0x34b22f3d6150bcb179c3db85e4920f19dc0f148f5840e593c8cb48ef904616c4a6048e596fe1ee45bd48c993723572426c79d0f3e09023fec58f0ff920361a790c69003288417747fb888220044ea47f1a2aa1e5a3e9c01d1b56371c4d98c848f0b00743de8b288ef709fc2af476f803a58ea383c01d12dd1c0e3838b550e062d7a383c7050e0d197632e9143227a1dec8ba465d8dfa1dbc8a18785227d16f62de865d1ac91f2e00e8beb1ac634e4a5e8c488f933cdc88180eb1f411f160728ff884e709cc3e0c01d21dd1a7600e869c81a74fe406947bb803a1f0c6c247b198ae039c0778ef684e700745768ab104e62afa3d7c37f0bc628e411c4721803a44da359c01d157e2a7caa48b0a8cb725c45dd46598e422b12311c59d0143007405045e78bce1ef43dc8d648bcf37cc3e38d688bcb1efc3e18d668b7b0a1413f8c208b735244a3495c68b4b162440e882112061fb415c95d92c31135e00e84d68ac716749ce9361275611bc2b140a18c6e0282166c01d0599168e00e9608823b007408e4599803a2bb408e8c9c8b0354c432d865917f5158e91d85e88a9b09d45f14545803a533a1c4c27907125284a76453f8b0a4d3a26bc7c7164912f600e80a0826f04dc3a58fde89474174a51447f86d6280a224c7572a110b4e8ef82d287b71cc41334281920e0a021cfc1430e4d0e6e2db83db25650b46067947285370a6c4c8955e83c7081c1d08a1d0c82081c1d08a1d234a078c50d865504750a066258695188509661bf8a39232d00d65528035169d095e54687d2849309fc1428b40829b053458b827f181905361428281155902be5558035818a03045ce401d8f92007401a80af0c460b4201ac2d1084e02bc00e8035155d02be01a87c504920ce43b4814d015e007416882590f5e0242124c0af003a23920a6c0af003a31f2057cc75006a02bc0c7814c815f0074057884d17a902be00e87b1015e25e412440af8426007405787b104ea07fc4cd8395018230bc4108693109e094c0cfc1c7067231bc36f414d803a2d72057ca81003b02bc00e85b914de2cf41c193d90a8a02bc00e87c913d102be057819f03a6053416894350a8a14fa0a6c19f015e074c00e818f029a1f1452f414d8f8a1514057819f06ee57f419c936105a219b40a6939d0c06074c00e844910324dd41cd414d833e02bc0e985450299067e00e819f109a47720cfc01d0fe212f400e80af0672063c4af83752bfa16041ca87f104ea266c410884f018207fc12981c704261694168859b1086179403c809d02ea07dc9d9891e815f0074057801d073e067c1bb82d10b321eb437e943509460dac26b816523ae57cc18987c10522095c1c8881d10be0ad40878837013a1f143f99357132a50321cfc01d073e11fc057c18f015d11fe00e819f09ae0b44a1a84a304ea1f140d0940c873703041cb836b04ea07fc23f828f05220a2c129839b0bf256a229fc01d0f8a3032224c01d0f8a31ca0a6caf7003b298c00e814d16ed05465d6815084630dfc8cb414d846225e40a6433581862034a8a414d991a0076224823106ea57f429f83ab031e007426f85a3119225ec19a88b50e76053426483d30b56249c21e956b045912b6adb8d768463298c1188b7708930b4414c854d0d650a66264829907a616ac219806b016248c422493c084630b44a7d8375109a12b411895f32bf60ce40c783850ac6179c2a689b08ac729a41d5943f103e21ac3dd8967187912b61ba94fb0f9657cc0c787fb067212b45ef83170ac60eac2f387bb0a9a2fe22b1c3390a2204cc0a380d91faa03140608b38895b0dd43e594fb2be61fecafd8385031e0dac3dd88ef0b7a2e7414884ad0d42158a477c1ff04ea0dac23f81a10522341a3fdc18f1582232419a8165072a266c14888ee8f970b4421382d10b3623d42a685450a7e1f2c62883ab0992557c1e993a90e2a1fec3bc4c518f762c6a3e9c7d3158930be4cd80c1072a2f2a614d01d0a26404a53fc0670289213629f8a7e8ac703140ff82750ac621323e0c7c50f812f7e3dd8bde84b314ec12c47c18f823472613c35129892d763dd8b5e96af0f64a4d4aaf8f922d5a4f4c7c51aa1188e31189e894fb1f0c64f462396ba188a208c5af082113fe19984fe944b53f4512440d9ba61032537c6232b0129561bb91d68a9f1d3c2a746f9849230a2085c10b0df1294e1bf8a7102ea165c9638238892716b42494a4d84c631e2521ca6f024502ce1bf80b2834b1e740d241b1806606c23d7c3772bea1ebc51fc66d14c9286628b907a93cf1e7c2238520938318ac99e49bfa0f614548894983a13e14548ae48bb8b9e535a451c63b0ca1223e0588174906b0a5ca2944b5917604320e0c8351aa100d60e082a5006a16e425a81968d671f2451f46a98c8209b41e6863a8a7b270435986a90a791a261038aaf0cd61a2241ac6951a81175626488770baa48aa107c20f04d91f6ea78888e8fab0ca4ae7472798a214c2318c20d254d174e2e985cf0ecd16f63dd8b6c806b14fc04880350fb50cd63e087bb1a4100d63ea82490e4e092400e94fb066a18c400e94fb006a51c42de8ac1137e179219ac01d29f6323419a801d29f632342f38a7c8e5b09d494b4727806a1c9c3f891dd13ce228a393c01d106a1cb439384d704ea068452147db94321f6c3dd801d106a51c42a28ba68fb7)))) (q (q (ReplayFast.packedGroup 6 0x15f62cb8c0b17c62bb408e8ba90e1604542be8cc918920a441b68317056a166c5ef82e90cc22ce41bf885d114e194c0b99197135133264fd8cc917e615a49e391e89993165c663c53b181526a65cb8a6e8e4316b4567445b8882129c22d45dd96aa31e45558be30e422be406286a11351026e10693b10136099c8cf91a10bb917fe2ff9366998b450468e4b65825e04cc5b24cc3898642f23b2c84d0ec933063db8b7696070e845814a85874a0dfc52c8a850ca932fe51089b30df132de65b815d02a63b9265bcf7f02ae3b8a4b2ccb712c932d655087c7196932c65508cb10f8e2bc265ec7b71a7d006e00d902502b240f265bc3cf0092548265ac7b915e532ce3df87c71a5d179e48385e71a6132c63df8aa095d709f41428c44925b4c1c4964adf95d62bc418d8ade948b1eb445e81a5148932be1e890e9237132b618d832118c10e5e1c6839714dd21961bf8864993b32745ed4caba5724ad2476c8ed13a1329e5ef82791501329637e8b0c9943186c13a899093cb2afc576827b04e6544c550467f8cfe279264fc707167132763de89ea98bf04745d44bb9a112055c7a24b8f8f7a372a596cb2d084a108c2078f56965b317c214841522ad298e531897c96571f1c6c44999933244d2592c5130a2a429258bc7bd1771271630489c495bb1a546364a638d2e1a5462e497d92fa34ec0ca8a6292fb2b746d087bd0f8636bc6d693a312f92b7658b87c31b5a4e8c56e4b17962e1f0c6d64b1795ba298c6cd934305d60454531934305d64e7437e8191171e30044cd8cfa95bb1ef46d7471f89be1c7c4659449079d2a865928add03222a8256ecb2515ba3282577c4df09ce048a56ecadd0f7a2cb256ecc9f194e2cac1c18ca5062a3274577939d0dfa4e8c58b81151802266c56e4ca7993e1f0c5774ca5993e2bbc29d8b1727b21f0c5954ca1832a2bba4c5c58f131532761758c9f193a2bba64fc1951649327659287bd0f862cb49a18b2a99371ef459c4c15866e1e5a594cb29182a06545f64c15982a326c29d8c0c99374e8c3de8c2298231a6c3da4835865220d22c0c5811821324e0c78bb29923173ca9c4bcb872a03045e594ec991f1ee43df8aab2a462aba646cc8d02c2057c7824c8d9e2e057481347038e06196a5b4c12f02662da2642c4cb0dcd135e25e84d68207040c5034c838e7e2ff2081c8b50e7646b46418291025a0e4418b922f103e21ac17281c7103a16741ba84bd014222f43d6867311fe0e440b2829117fa2c2c38c836b127e1fcc53481fd073a040a641c291025a0e4418b922f103e21ac17281c7022a0cf403c859d0142010c0fa4a07831e2a7c56d8acd140e2abc63fc5b1152a22d2503c18f11fe2a7a174c31705221c2c174401d816a281c08e867d18fe29c44978197149e48ac00e4a4f874656545ee8a4e98ff281c33e94e1032e26d400e4b9785de2b3a5adcaf7062e28823f0c27d10851eae9c88ace8b331eac19383250b311eae5ea832116ee0474557832715d91b0e30286e685930b2435e86c30daa45ba16ec7e105b90bae5cb82eb03222d6a00ec01d0f551d1600e8744930b00744c24041803a01024e3c01d138d31f600e93ec921700744854455803a115253dc01d14f52b6e00e8ada957f007455f4bc7803a2f1a5a4c01d169131e600e8c84964b00745924a73803a29ca63bc01d1be131d600e8daa95db00745764c71803a3642634c01d1b51154e00e8552986f007461b4c61803a323a62ac01d19f1314600e8cec9893007466e4c3d803a3462617c01d1a35307e00e8d78962b007458a4c1d803a36625d0c01d1741306e00e8d08981700746a74c05803a31c25fec01d1bad2fee00e8dd897e700746ab4beb803a37924b6c01d12d92e0600e8b80971b00745c64b67803a2d9a5acc01d16b12de600e8b78976700745d94a9f803a2a7a4fac01d13e92f8e00e8d6297bf007469c4bdb803a34aa5eac01d1ac12f4600e8bd097a700746574acd803a2b325dac01d19792ea600e8c9c972f00746654b77803a33325afc01d199d2ac600e8ab096bb00745ed4b55803a307a59fc01d167d2d0600e8c04967b00745fe4b39803a2faa594c01d18352c9e00e8c0a9617007460e4af9803a371a57bc01d1a012b3e00e8d44958300745854aaf803a2c9a555c01d16512a0600e8c6094fb00746344a6f803a3122534c01d1905298e00e8da694bf00745cb4a21803a32d250dc01d1b89280e00e8bb493d700746c349e9803a35c24eac01d1ad526e600e8d849363007457c4991803a315230dc01d17e50bae00e82eb19a2332c0ca8a7c85d7007456785b1199616444c885110b66170c0ca849f193e26c4648812d06365514410881f10361fb4435887b2b962f4c1bf8cb7018626e420384c71962249417796190c3627549f1889926b60a343d982ea93ab0cd4376809d021e54924dcc01d159e332c2c88991032a327c4d88c910636551440d887b2b962f4c2d985c3194e134403f89eb14e126c64c8899b8eae26561988796932333144c88c9f0f7a334c1c193d90a7632fa4c8c01d032a332a4b8c33728c125be03294b083c3078414f963906fe23d214fc1e12c720e84a2181e30c82213414f8a86920f1f0c3de8d8c8bcf1edc69741e38cee594a0f0c9f9011e0dfc0f0890713b2078a0f0c5e703c20cc44fc81d7175248624afcd8b0f7a) (q (ReplayFast.packedGroup 6 0x1cfc0ff8989159d03c66668187023a1a74666838d02ce03c40ce42a39616286c1128c6881e30a44078809d106e043c15140f192d2220440580f102ba0a8e4a88b0c83a340ec646419d8f8630f20b3c38d12d221f4190842726c24e749d186530dfa059c5ae8c551186306a0b3d39d0dfa4d8432993a3084e17ac1c689691102202c43e885f108221ec433811d033a043c08a8837164e307404e87df12ce4e640b383c9278630120c3c11d17a2318418d95cb1102202c0c385eb084e4e8c5e98bb511c6028c3ef853b01ea26141e4849f275102f601281310206333431187c1084e02f413f87c3161617ac9d186a5164e1b9429d84cf27860f2205ec11d084e4e749b08b790f820e9433383830b3a1e6c02181d1079216dc05e8a4b14924ae439c836304ba07d20e8c53b18164e8c1e5833b03b607ca0d6c6a508b9015e0128ccd2a26015a0c3c11d0b45015e012813100ad06165ad80bf018a11520b3cc1f17b62614628838d0d3a04fe148813e813302641b140bf959e03145374057832e333402b83c901721e6c2ce811d017e1f0407380e301be0f342f585990a8a1d8419d8fab22763d2439c921d02ce04cc84781872caa555a0b3cc4904fe2d7205fc11d017e31246308b5d071a25a43e1887d187a21042f5842726c20f3462a865310fe30da05fc3c902661d2c05f413f822a2c3205fc0bf0b321d8419d910c817f010c1c193d90bd6109c9ce83cd017e420c3c7882c817f05240d6927d106d015e66680b9017a16dc08e8043017e06341ab8057000e1ce46094057823a010c1398ccd00ae00442ce879b26c2109c3339495089a20dc094caef0af5015e1c1859d0a221e6c666805727b217ac213854f0b9e17643a98a4b024613dc4828535002a105c0e240578b320cec0f990b503f641dc44491cb010e015c8808611080e0b7488240bf808609cc2888ccd030a04fc09d80bf0bee04a42cc833b03e642d40fd88892396021c8808611080e441402d82dc82530e0c3cd93d9273a048c95c94bf106d02fe02183830f36002439c81fb067617ac9ce85d9195502f61d283cd2b4604ec08e85eb00860cec05e89230e7207ea05ec3830b3a1e6c1068363034a0a8a012c131020633346178a7b17c6280c1c3831b15560b345af8367052211fc5f58af9076209141d28129017202fc05e95a3024a04fc09d825916aa09fcae5888310f621f43a4886705ca071c0e88267107607f410687f31246059c01287e484b3081c8e08a3906fe09641338a0b0db607ac4e8412997c60c6c55582cd16be0d9c57c85ad13f60a441c383db16aa09fcae5887b1102243440586e313d64f0c2ac86e50d2604a43da8bfb0e76045465287908ab3127c26480f5014631d21edc3a5040e510c1ed8693150a1b7a1edc9fb0b6e2aac1ed892f099e156459b89cf076d15664f583a528862be42d68aab18ea133cb0c86e7166e1b944578655109a2a1c4078a590de61bec47887310e1e027491f89d087b7081c1d28af90b5a255c63a96190fda245452c87b50e761e5c4cf80b307b50ec657c85ad17c62aac1668b5f06ce30bc18d838718f2177413c80c50d420ebc43d8881114e202cb0c86e3076111fe148831b199a1d2c93689190d2609e413f8c7916aa0e9436f9443040e2a12098c1030262063c50143b193d6255c63a4131820604c408e818f153d04c666688b702610dde45382ee8263040c128813105b7063c5b34251831e2cfa098c1030456333450394fb02d204c2115c18f16b105a6051818f171904c6081818f06d60c5c6668a0729f60ddc3cd9361273a010c32986670456522495c813116923fbc0ff827513fe0d8c41f83b11d0e43aa098d3610ca653ec5c6836b05220ddc3cd839d06c607f41068393016e009439c8131107e211c43788790ab24d3c52f4131a6c2199c329896d06d60ddc11495fd19261cfc098885d12c22e8451d878282630e4c18b8291121a219c43789e305ce15740b3816902621ed43f1874084574e7437e93610ca60dac18b829106ee1e6c41b810f057e0ad442e886310ce21144ff8b49073a57f41b18c9303fa0e4c2a8873f045621bc4f182e7035604c49a48e228207333497d82510b6253ec0b2810305b6244c23f922f103a22dc40c8ab1157e24fc5664819916e53ec63f8bd3197e2f4223fcadb18aa30dc6308819103a2104a89936116ba194c23f491385b616c44898adb159a271c45a491382060b6c2d894fb02ca244c917881d14aa29a45bb893f116e2c2a52ac8ff0e7e1be4aa48a209227315461b881910421fb41778af685b7040c0bb88c7023a2c5429d83151602271c359410394aa0ccc52a8339116e010c50393610cce194c1ce85b129f60ddc08189130f061a941e681db04d20b6c0fa4103987a040c5bb4913922631545ae8c1b014616145de8af6922716c491788ff103a2f4c5e88bb5113a028c2c2934f144121b606080c314f909466178aab023a2d7c47f8c7712f230bc0968391155604745af8291062e551440f886b05ca16c445a873b11fe31dc3cb85b118f230bc0968391067231dc39f89e310da21ac4118913030209443da4c018b6222d439d91891801168e2d18ba8999f207440f886b05ca43743f94a6d8722059443781fd14d9333625e8aa099970d749444cc98f6e2c2a5cbc7b7143526a608a8291062e0ad442e88a7172d) (ReplayFast.packedGroup 6 0x3fe20f8c1f108a9083e0c88b6e83e30654034819116de2b8c69187e91a49068691d8bb0815b466c05640698f7a083c48381f1103621ec10784f1170e2bfc0348bf904fe0e34a268313053e316c0d08d76853f07c4410880b041e13c45c387c71b16137457f806917f209fc6bb80c3044a35bc2658c850dca19d4916864083e3083c27884ad170d01a610783a903e21ef42f38ca9036a0cdca7a81fb00d2551c04341f186ce11ec107838d09e21ef45c38321053e316c13c81f0853f13c410787bd170e16c41d487c712be11ec4978d6f1aee541c06188210fda58643d988b5053e064a279c4cb144d11ee10787bd15fd083e26e820f09e21f1c26e83a9084e50d457d8bf517061f0c0f3847b0cd235ca278c19109b9083e10787c303cd13761d48c9d088e08443dd42a78efe1e1c3ba91748447088c3b5877d20b5088e82c877320bd049e09381950445049e111812703ce1f0c3df85e717c2493c6964223824e079c30d84dd1362165405041278b62079c111881d024e26c43e194a517b62644aed82dc824f088c40e812709e1088e22781e70f6e13cc10984f7130a26c43e180a317b60c9447f81930a5620dca4a8177130a0dac4d8884104260e640b2832d2bb626446509277018207fc6af8223054e3f2a295c1e7089e13dc4c287c317b623fc0c983251362028c0b584cf1b860cb47d444f7832a079c3db84f3118e1f0c109804310823254571836b11fe028c0c98cb3273a4d8469687190ca617a44ff8c3f079a515c53093b489e727ac278c1950bcd12b62568afe89bb1edc4f5412787061e6ca0181250b2e0f14aa28091032616cc26f87eb0eb6049a0f3c4dd03ce34ba26ec1951371079e4dc81e703222e120f3cb2b120e109c0f38afc841f1f1c108820e8947348c69494df1a4911ee9a1821105d61f1c64a43dd8ad24ac21d3c2d70bb617641ff80110026200a108c7a10d620f74012924f2686109c9b0939d008617ac0c893a3032a199c3898211079a076c4e584cd164508461c1879b074e11ec41b8def0422128a23dd4890cc911767bb85151edd0f769b086730cce0ece2fc8994876330eca4d439b86621e62199c331028d083e1d493a31af614ec1e484d10fe9079e6b689b907522cac2f3924f17ee028c13f8a1f1ae9064e0c98cd7032a31420d2c4410821064e0d2819316c506960c88c508327064c3e181a519e1064e10781e70325083e3e38cee83cf3144265924f19ca339c56b877b17ad069662887c70f7a33bc6798a250fea33a429d8cea83271ef4679409b83da064c17c807308ba472c0d2843b087a14a4291809b0ada15e41b0879f109a18141ea83dd1296079c8e28143291247920f3c13b135e1b9c353417389f206c204dc09b03da069421d81930a5222c40f681a50876064c0f382f900e6050c90691c5013614a422e81e9239605cc00c85912a4a53bc1a7820e82e705cca44817129de11bca2e41e78322026e17c81ed034a10ec0c985230a5210f4039845d2396026c1eb847b03ce04ec2fb87310c61079e17c8073238a166c0ba83b3032d026e0f681a50876064c17c807308ba472c19981e7031e10ec291852d0a5210f40c183b113a22bb404d839b11c61e12107c44d0c96083a04dc09b0d620f6a1d8c40102e64cfc2fb433385f201cc8e38143241a065c1d993e706660d8c5038207291227420d2c1ed034a0ec223fc3e52ac20f8a1d8d1cd07610f6e3de802487630be40398193038e049418983db07621cec295801f170231442d894af245d0f6e17c818f03220f6a22ec1ed03260be403981c728ee18bc3168629165a0ec42db852f08ba15a42e189b088bb15a42db85c30dca12f21edcbdb0f7a1f1c01243b1824a0c4c0a181090a5e167c2d98b8118a20e64917881f10d60b94148898485931af416486d10d96448a0d2d1cd1659064e99683b103da10ec0d286b1088e0f6c0d283b103da10ec2da81930f8e1ee44658d3088ab1ac4223c4bd136106960f6843b07620be422a8025088e0ce40d2445585f206440a34447a36200921edc2f9028d0ec60f68b2c85271ab430484630a0a111c1f2412b82560a4c08884dd0fb906b63b481ac870f557412042dd8f6e1efc01242cd818e2b0212ed5f3004903fe03883fc811b01f412e865a80fb0b345478319151e0b74190838b06ce059438587010e1a045454585b1070e34841489545025a1bb445a881d103e13c427980ff00f601f43a487f310e202343218810870f0b743858a8f0762322c190838b070e206c43d944d053e30921d8c38b04f225a443d881b070f525c6e643198f7a377a16ed3d5151e0b360ca874484bb064c3a241ad8f6e29a20d2c7bd17b50676a478024830f04743de8aec82cf320c60d413f967204c63e18b0a820721b45a480c514bd03c659f8275169102f605e827516ba2f4418c8b0a817b30dc53483190df1015e4068266804b3334098802500ae4ffc0788aed2a464e74a89869d0dfa02f2078d3ff274603c458a853b079103c62f58427035a279205ecaed15b60e1c9ff952327462b3409f8b1480af0094098810300ae02f42ce80a1199a03c462f8b3918920dac0b385eb084e4e749d18bdf0dfa302c29d89a90a920f2453793c317b5059e152804318920c5c5bc8b390706167419d8bd50e7e059c53783a51ff244340f9825d034a56420b3cc4917aa))) (q (ReplayFast.packedGroup 6 0x36c2295c7c30f7a322a294c7c30f7a373227fd2ab07d913be3de8de883a70f240e983aa8527162c2d987eb09be5484315850d23c2001c14942579ffa3f4a01ac2570069126e26883ec8833106403144978936156c24b43818a92018a1bec5e51aca0e0427f8c212a8a207444e88250b620df4666858f02ca231c45e94351bb6194c6d6853b0b0a379c2d985c3093e3724277943c89ff551440d887b06360e44a268aa087032a8417583911aca551440d887b12d20c6c48d8de7199a16cc2d888b50e7620741b382910b1e1e6c16c816502ee16f4a1a86b7070214bc299866f00ea292c0a144f787924e241d544f18e9e29aa270c5150a26420a26ed0790a2e446226bc20706e60e741b144c1a12a145c8b044b18c9e15ea23bc439031a131c83341d18ec2183c7ef407f80fe018a0d1c9a700c5012e306804b239a0744215806924de068a21ec5230a5222420d1c5c300ef18bc03b81a2859b1ec462b87c51e6d07468e6842b03d218bc25882cd03a210f481d87b102d62e7a21ec1d1059a02748e6842b03d218bc2588bb908ee10f479b447781de055c83b41d1859a4734215862f096207440af816102d611da210c0e71de507460e882cda39a10ac0f4862f096201dc4e8819d23761374166842101da03bc31784b1239a10ac0f4819d09ae043c26089d089bb20f4418419d833a1f2226bcb9f09ae06760ce898689af135c07780e91f05135e0af8f0b01da3b8a260c159098107460f4862f096205ac0ac81d0887b473421581e90c5e12c43d88ee902d640ec21e44c18c5e12c403b84c11dc63b940c191c5107a4a1a260c16b20763c12256cbff04fe34f2251cbdf04fe2cf223dc27f28cd11de7838f0b01ce3bc222ac4df261615ea229ca5b0b062a8a223cfcb02a63f52222c43d02b23232221c69715b910f6646815302ae3c2221bc71909c110860b08b8a859b058416644118822054c0ae8f1c882340ac0ab8f0a87db283421e806285c31f1c5be42cd82b23c7215ec1591e450a7e8fa89c507c909de0018859254211948fe4081805a17cc21092e3010109be996933d04cd09761f6806284b705f43e941ad835a31e2127c6b104b908664f68cc0841f150c29d8d5283e3183c18a41e785ba06ae61e831716ed06a60d48b2f0f862bca0d4c7b70f7a2bc20cec0ef01d23ea20c9c6b10339063621d8b2d00c5062e36183e682f301d41fe40cf8f421ac401281790282075c0674179906e08443d086b1004a103408f81190e620f0a067c179019e03443d086b1004a0e8c056879b0b3a109c02188370e6a062c2bd810500461ce40fa41798f421ac401283a3031a159c1c181d717922c0a0a8c509273904ae21b84c100c5049e29e8062818312f403440ad823a01a6056806927fd02b60348aed0f8e3334108878480d325ec0568aab00d20b743de8aaf15da063c22986b305ba2abc03480ad15561ef4576818f153e2b6caa2837b2bf60d6427f8ab106de20741c9816508a62afc0ff87f31042213c3d982e1059a096a056c7a1004a323c034c06915da1e140348aed27fe084426b4097812e093a034c97b140d018e0318195136212f403180ad29f627ac03491b080f7166c13793b3274d01a60568063031e01a44c2837500f6542c4f5836d170225e4060899080f7111c034c19500c701a45ed8191024e02440348d250b5a2f6c57180ad16de05e41cc881f104621ac48b80630e761ed429d86930d2a349c69684cb084e179ca27856f287632544b381930cc61b72031c06915c634940bc8823122e2dbc1cc8127012216b40a887b50a2601a4093809116de0e645718d2502f2208c48b85ad02a21ed439e81e71116064c3a18747103e20843f6884f103a2f6c09780c313ba02b42cd849b093a127c257843f088a110c696853b289e0f7469389d728762f8464a872d025630fc49c8f6d055623a48c58fe9035206ac03d856100c505460348b6f17b62b8c0938091025e349406180ad0d2a1ecc69684cb02a2122c0f88fdf12aa425a0f8cf6d11d240620a8d01d11d2427a093c069015a049c5f094351a621ee40a8412780d202b4093815182a234b20bcc0692b6e2dba0a8c06913be2f6a093c21300d22f6c2d98d250b5a2b8c056859b095e1a5414187b9196634c41c187f52686064445e873300862dbc23b87532b6e030c13b8399104230fca2087ed00f2126c0ed83eb03ee0cc424840ad82a201a40bc8d23015a3494220806915c6129c61f86a10822083a056c17902a201a457181f11a5a348c2c88d250b5a129c220812717c2493c1bf8191040e34c45b780a50b120594adb80c3103a2084412890310e21fb426c9619092a1a4c1f585e7015a16cc2518d272876142c64a86fd0b4902b60a881f100d234b40c88b6f02ca348c9278d310b120dfc10380a51a4a16b42c880ad0946349ca1d850d0a1632540b586fd057a465a093c06902f23494571815103e234b46918591014608645b795b7103a2274a488d3104220e0c45e81270ca614fc6934219832205420bcc19502a301a45ed815113220e741ba81790f6e57ec0f3417980d22f6c1ba81f104b905464d8806917b60dd40f88ccd13aa054430d825d134227a20a8c06917b6063c5c0898506ea22dc4f5836d236203064d880c1130a0e540348bdb0432064c148812d062e05e4123881f10d60b940e3833902a2) (q (ReplayFast.packedGroup 6 0x2563808017085a42e485e861700be032404a903502a6418c053889711c243d437a409580b6005c85e80950f021ddc86192ed2189025602d8017007e1c04216899d012a0a5c033942b238a49f42db85f7031e165c1ec850708aa29dc19d429780b61c0400b842d217242f430b800f00be03248318a9b112e2384048853511aa4bb4861409580b61c0400b842d217242f430b805f01920b1c86185f1012a418c54d889711c21b44203409580b60b1c8618701002e10b485c90bd0c2e003c02f809b215201841f9889711c2235202dc701002e10b485c90bd0c2e00fc00790b502b21e340af9063206a029c03388951182154c276927d00b647140c880ac80b742d402d815f206a05648318101002e1c0485e878d001e10b485c8617014e2254460855309da05bc0b68067007e49f40b5889711c22314011805f01920b6414b82cf20ce113c9a880410c8a118c862861f0b8e442a02dc15f206a05648318101002e1c0421690b902da00fc0338023133a018402d90a91fc6060c04a83012389005e87a8016814f003c02f80c90e020fbc1f9848d091601847f190c1215209948f740178e02017c85b80171f2e10cc85e80a70c32185485490c503da486c38790b4814f42f4964816b2069005e85b805f01921c0485e9205115a236c37a400f8a6e017c00b90b50c26418c04d90a90a22029c379800f2172187407f90c08a6f184c8318701002e42d402f8511014e10b485c86cb0a6d003e2a1805f0a22029c06490b7001e3e5c37990b901fe1bec85e46f380be1c041f58432801f150c309906300be1444053800f206a4b2485e46138e02145485c842d2626017c28889da802f017c28880a701921c0437990b9085a03fc85e90b7218217a43c6815f0c26005c81a8f97001e418c4f093128de7017c28886f3014d017e380842f21721cb485a815f206a017c28985150e524314949906280bf1c0485e872d216a1e3421890b7085e42e430b92390e0242f421790b90c2e236492183f300be018402d906321523f8c8f781d710611cb639990350e0210bc85c872d0e5243d4380842f217207b48548061217a185c1f9889711c210c491c90b68e53144428a87288e671c0485e842f2172185c21890b7110a22b446d90f524711cb6380842f21721b2c16c90bd0c2e07b48548061246e0fca394d42b20c51b2e28985150d964312380c7012172104c85e470f82b2418a386c5b323f91c0603590bd083a4c6c85b46fb8bd2005a37ac6d1083d1bce28a920f20c51b8e1ee882e8d970bec83144c3a17642a2020c4c32182122c02046bd8c320b8c3b686eb0e9a23e49ad805c8d67129c2528aa08d3b001c1f346978f722db233ad0a30d7e4262334cbb30f6e280a333c94d0a2a2662332c4ab154113be46487c709dd198e0f6818c8cc30654034465b83fe23449ba8bd88a371e643cb864b0dc9123e395879688c30a543cc89f30c8a192c3cb445985ba2eca1ddc3bb16ea06545d043bb8f862e943e38ba304221ef45d340c78d422b3a00fc0690b660c5400f83bb15d2031c14c85408463131c918401f803e1184063c6631961007e57280690b660c5457385b51532123c1dd8ae90cb6198c1088af30cca2b1c1b68231093e12841e2881d1206007c37e80c70f49007e3328ac700d216cc18a83bb15d216d454c83c5103e21ac4b38ad50ae6159c2b7850b16761e643c883d9003e05b42fc928b0c921b72118c48f0cc608445798665158e2b941dd8ae90cb601a457384410b660c542da8a990a362ae4097823108b22602118c6530cc208c4554466587762ba42b7943a88b3240c44e85670ade116415c83c70dfa142a331ccb507764e8c574465b8b124e8c579446188c2123e57880690b66150c18a4461813a01a45738ae5088216cc18a85b5153215bc1dd821115d22bcc2c4865b099a05ac1e2848f103a0f1c44e8461018f194c06386dc8cb701a42d985198a820c521ddc4ed00d216cc18a853b15d1031e03485b3062a1a4c2da8a990732167c1dd80c70e761ed448b882307890eee03485b5153216cc18a8ae715e21cf4aa48ab90d461a941dd81a8818f01a42da8a9915ce0844579849d1572031caa4449d8d461a943bc8790818f01a42da8a9902ca16cc18a8ae70b3e1a4c55c8af5018e208441287ed093a2b9496283d30a81127622089bd0a32127200fc069003e16cc18a869303222a644458ad50b3e0e641e28823122e1ed439e8af10c9f1cec4ca401f803e01a2325c6ef0e51118e31284628c8740ac28a904e8c673ecc28a8f8c8c63145c7c5462f9f0e14547d142938b660a4c8dc462da222102488a461b8826443a203c4070c6517ae20392cc8b8b101c9224553880e154a1f9c40707e50fc620383f087df101c1f7441f880e1712031c41f00c5107620e8062896712cc03144ab8956018a254c4a900c5128625080628aa3154403144bb8976018a212c42500c515062a08062882b105403144138826018a207c40f00c510262048062885310a403144238846018a260cb25098109be8ef826e8bd3494466145e786c221ca2eec275179511261d084488b2b132445d45838b6632ba2b6c33728f110de2ca84368ac3262c056438f8722204a123c38f048d04e61d181388abb0d9c586455b86fe29322acc36d11ad153e2d88be88a93213437a453f8f6e352229ec7c30f7a) (ReplayFast.packedGroup 6 0x1bf438587090dfe302c2d683230756461408f811909be02b45d486df0f221cec45a8b790e561d4c3a78273279218ec4d7432385220c5c936832b12ce1a6c4348857113a5244143425f899a02b42668c4917520a44358802506da1324034831717be2b3c2208589001a127c36f86530ab21e940d389011212229c45082ef2922117c5378b39013a0dfc5054259878e027422d423d899a064a0b7caf714422d6c09fc29106da091a006c00d0d2613242668069093e04fc0b7897b05ba08720bfc0f12c2a11620b7c49f099a13240348693027e08f408180d9001a1b6c3588963004a0ce40568375076a05bc5ac8a5f171a2d9c078836d0b5a586418b90fd115240340d3885f0f4659020b7c3850d2601a42d8817f10421fb412c816f04ea2a04b0c8a7c84b30ce4034880d013a05ac42d807903f218a48e58073088908f609f800d0d261334264849f12f20e741ba83b500d2087419682dc82df2d040b78b3c843b2ecc6348a1b02df11040df413f831e003636d869309921334034849f001a04fc0b78bdf159e110410e817d26c227ea10ecb79037f16b4061916d2b6d05be034827f26c20784383413f899a01a409f82790f7a31e43e1821114d104fe26680690992003465384cd14de2b3c36d869300d20e5c17785ad0fda24543da873b26c226544fd400d899a1ac4012800d0f7a3122006c6b1099a132403486db098614dc012813f001a065c139894b194e09cc034837f05220c5c3d086930f7a15f40ba926d013a0eac2b085b7022a4e6c26f8c0a801b13340cb83a5027e133426486b1004a130c034853705220c5c3d086db0d2608740048a4709460e4c93683ab0b6e00340e388292b46049411e400d899a13243518009089a021400386a509861ac401287a1139a07d419d81bf001a0edc3c8816f2cb9087614883170d26087493683c8843b01a41d28291062e1ac4012821d1246568c0088019041a049412c82670946071c1c9823d85ca21a444e87bd159e524459c421d8b6e1e8454888310e6221440b7c7bd0af904fe26684c90d620094261853705220c5c3d086db0d2608f4351813f074a05ac0b7816d232e49b41d585b704be0c8c524821d19350c8e57785b7074a248c00c897f041a37bc2bc8363230214bc95c842b0a15097e8cb80090076011c22681f504be0c8c3de857b043a2ce209fc10f052201a418b86b1004a0db43d0813f06fe51740d382b110ba206caa2876f16f104fe18b813f16f22ce40b2838e827f09fc09f8c01167d08f6358802500d2329c139810f0a6e0a4418b836d0d260dfc0b5823d047e069c0fe82b110ba229c3de8acf017e29bc25f96188ac31ef42c4836d159e29bc177880111521e8c7de45378d62123401244c3899a02b2246c7bd1751122e084956a88f30e84103957e88c716cca6c44558842039c227c9830a2e144c84944218842145c2898fd6887b2c7c99e818c8843406428a8fde87e705ac22243ef896612ac638430588423c72180d0130a2a3f62167cf69083a3d4a02bc763040e015a14bcefb08123be213ecd4901862df20eac1d5201e107480a41d58812104c80841ad9eea10747bd40a7814e3ed42048fae814f104c20e8fac812f4f840fa40958e361582040cac91aa1018637b875c80bf104c204915280b7016c13f82791785016e5f382751889015655b8c4d04fa3592029c58b09be46e404b857a80a31ee44be4041835a29a2016c73d198900a64e88068802f43d4007c00f1e52005c0ab9062802f42f401680290082236447086ab002e0142020c02d0052003c794842900820f4c4ce910b083e17c42f790c3217e5344238843d08d611e40648f2b25a617a2014c00f1e5210a430b8619217242a4215809b03f5005e0078f290052009c00b903480a31fe40168041001e3ca4214805121520f4c0078f2902ba058481a90b50202481c04d84c7015901460078f2908520f4c029815d24c24aeca049035048a0b64080920702d6047426388ec805b0104227800f1e5210a485b805b005a17cc91c91ab0b8901060078f290852010485b8439005a01d402d923900a24b2446d88d9218640d445686ab0d7613b402a90a900a64aec04082d9238a05ac0c18f9701ba3f8a02ac00f1e52015403a899d05f24dfc163920111120afc2db83a51bde148c0b6816f0961016e0078f29085210e430a921b218901060078f290082419c0ae90348083003c79490c30be2010402ac1612169010602090b900ea003c79484290856026c85480530c32442c46c86ab2576057416c9035238a060c0b589d1032201a2020c00f1e5210a402a861702ba058481a90b52216236447086ab24861fe485783f107e6431428886cb10620c147f190a924c20314a048027002f05ac7cb400f8e02017c0078017085a42f485c861700b6025416c804121ea029c831809b05f642a4862806107e6225446088c50aa6187c27686eb175e430a053d0f500821c0400b842d217242f430b800f00be032454d8153112a225c81a88c111c2419c2a990c309da17c423684070c0a1b1c85f4041812a016c85e844f014e0bec02087772189029e3808017012a0b6402d842d217242f430b805f0192418c54d889926b607b42614041812a0b6402d8701002e10b485c90bd0c2e003c02f80c9013642a403083f30082226444b935b11c2075420f824525e5))))) (q (q (q (ReplayFast.packedGroup 6 0x3d92098c0630852454204cc0990af503f605f9150805b00b451840fb8ba20f7c22640d380021b9a068c0010dc902fe20e840922bd02ee2f0905d2a01025e19281aa811f12ac24b408d8c5a107430d404d869e4c2200dc001099d00363de8af880031334264800d0002006c02689fb00d202b4047859926c2194c046838d012e04c4a26887b03fe034c42580a3272231c204bc7c314d1023635887a1011a0092047c069093e1ac459c8bdf159e2f545d480a308820d340128be300de02360eb9361006e1d8a037cacf17be2ce44d98a6e809b13340568211099a132403480010036003424f804d16722f7c56787cb17522f8c2dc80a3292211040d390371136229437e82ad0552219c4078849044a03e44c780b900f207f41a1879103ea3f0c39d81c705ce3122026c4c9099a01a400090cf0f7a0844358802516aa096c50140378086065c0fa92a9019d006e4bd8001001a133403484c9009a063c06c8103006e0ce400d40379ff200dc77a808302be05647e491c51fa50136000800d099a132402640598186286a026c39d031e0dd4afd801b88b201a416e8b0b1436157c6344001801a133403484c9093e1ac4000837300360e7445b868913da0784012825f031e1a4c36d86a3235e252c4ec945d0c72475c2ad816b09ae07bc10e87f718b2591437b8f4120fe053c111401b8002063c000897b0002133400684c900d2130c45b810301b20dcc24f801b2bf60ce41c28ff916b616b401b944104560c5c5b340379ff201e40aa815b03f23f4c9be8fc880371ac40128459008216c4a528821172e1fb416e82ef18d100061bf80010036023452c8207074a1cc4a2196371456195450a401b80020dfc26686b1003600943d081972c9644b401b8065030e008c2f1808f0472000c0f789fb0f2e06241174037800244b4b2584cd001a0dfc358801b004a1e8403484c913f6016401b8c4917be2b3c4fa8a6f0e42025ca5681f50062162422082ef296607240e58ba9034e22a43f6833f068e0d2c101820510be21d415982b101fa013408987e680b31334358801b07b500de03794370046178c0478239000b07a43cb4001899a1ac400d8025001a01a42648001000a00dc02c81f5038e1ef404bcbdf159e214c537405980360dfc00084cd001a132403480050d6200940c38037032e29d40db8059012e1b6c3de8acf017e29bc3509004812f01a436f8693101a08fc0fe820912460f243de8bdf159e2b44537405980621e84034816b0f7a312456780bf14de2ea41488a33065629741d54037899a081c01b935904cd00de26693590165001603486b1004a061c01881f903f600140f293e10dbe1a8c2ad4031995a312418b8ba8800b01a43de8c49017e2ea418b8ff880031334358801b004a1e844fd86b1099a01a4006801b004a061c218842f0002020c042837f0f421da491687970f3200140dc81eb110e13b42cb8017032e00dc36f93e1091e05d41e4942b0c5e016420f88db115a00c47fd818521fd00c62f980310bd501668828185200100de32592c10b9204ec50040178ec618e2002c82d079a264a000c083010a084c0f681ef0676005c3d78769033203ec00090f32002445488880590c0200dc41380050d5602ec14640018bea107c46d88d923e21aac921860124823fec88790f10002185c1f880c50519006e1bf84c9099a023404b80d10682135400d80ad042223ec31b401b811a034426480970682133400d833113f5006e04680d10db6003426683a313f604e43cb85f92a020bfc0b5801a81a3133436f866b0cee19ec1054097ac72081c0f089f90db627dc06883c0811b13340cb400d899a003404686df012e19ac33b867b2c2a082e1d989fa82ff09cc59c817d0261025e046800d0992133404b897b032d025e36f897b04e6075c9d0817d13f602b406792a9012d05be6648b54827308fc10583310bf204e2046c4cd0d6200943de808c82d3138c287408d899a1ac4012800d00d2132424f823d011a05a457b8c55088205bc61b825f29262d720b7c4cd02d22bdc11e818f16ce16bc03480c3015a31842648c55011a1ac401285a5294905a611e818f099a02b43588025001a01a4264816914422f4c5ac80c30b5e545440e8821113a1fb4a48961917a2097c35086f882d3023411e818f099a1ac4012800d099201a424f836d05220c5c0b7817f06460e741c78b8d04a211040b49036871f059409695150722333a191c0f12a2a091c40e8a81145a2f1a0bfc23d099a0c5c14886b1004a0db42668069031e003412f810301b21ac401286df0cee19ac0bf833914ca242c0a38fd482ff1e84020824702fd097e1ba839d077e02cc8eb416f8992133418b82910d6200941b6808d047a063c056800d18e2297c0b78a7d0b120e7453689012bae0ae2046c23d06ea063c26680ad0d62009412f808d1442297c0b78a7d0e0a0e74143d5fb1435097e37e84cd0d6200946308705123e30f2046c6fd047a023426680ad0d6200943db891f16ed023637e823d031e133435880250f421c1404683ab04be247c5d9425f862e246a046c4cd0d62009437f87090e0a1bf411e818f015a1e842648069093e247c04689ab021e2ecc0b28a73062e0a442d68393043a1a8434d922f10ae20746078286847b133405686b1004a1e8400684c900d22f7c56789f5189215f45d4823d04be) (ReplayFast.packedGroup 6 0x5f6060818f0142165c26f850f0e2a1c8c28685b70422006c08f824f074a190435486e1063a50c432391e4823f165c26f85b706fe179c0ba823b14ba1cac95940e990c2205c060818f014208441d584df0b6e0db42cb8769056a0ac437e87090dfe06648c2850b023e07340be80e9036d093e3de87ca836f16b42768163024a154c95988bf0e7630420bec01b00fe0fbc6188c531c0a06342e781b702f907362cb829900fe058c0928b090ea2279c50041b594060034617419d82661a5c5b440fd859a06745d6921881df01c48f34029805203bc03c818f065a20cc0fc4029832a01fc0608001005103be0ca80fd01d3006c0148831033605ac077944b01d2055c7c640ef81d603bcab1419b80f21044077801481fb0654060818f01fa48340ca811d00f20dd40cd807f0b3606341f6807107a6481c44740fd832a00a407e819b899201fa07ec195097900a603c802902d6299c07280ef02ba3f2200dc01b09a5035e1ba87a1032a093c06040ad81ae41a40258f1f00023c7405693791dca3c540fc80ed05860b1419b8f051e4a13e43c08b18815b035c8348f1f00963c4c30c819b0c1a0f4c463868f015a048422240ad8c7e13b4152832905860b1419b80ad1e4a54843c085f10e2211d43758f2681af183400080d71e4a034c0e6867d258e1b9438a88cc81af3c540da8f1f00963c4c00086b10f02107c07e88dd11be3bcc92a88c100e2097c37080ff0a22154c27684f9258e3c146f7892f01ad097e109804b1e26000478e86b10cfa08d49638ee509da03b412f41cd9e2a06d40258f131e3e000478e86b101a619f411a866b0cf64b1c77281cd190e03b479380690eee1fac07e933d1de5097e1448553049a144407f8f2284b741ec368907c84a30cc409c42479a82302ca1a824703220eea123cae91a6a302c92787e91aa108be1178191181508be57484bb05060eec2d883990446030c6a0422380fe510210cc65904f20a1464441d38f8e34fa0e1c0c908461064868417f8a7a32f469e417b888605ea03eca8300fa1c0a0bec8f307ca03ec283413f827e19843e18ae4827f1984582813f160e084455087c715c905063e38aa0827f1ef43308ae48273273c28d411b956a19843e18aa8819f065402c4097958624c4587405992f602b400d85b100d2059435880250732025c40e80590cbe07f41ac80cf077a27b401b40cf8d620864012405980d216c41cc8097103a000403f80ad0036127c02c8b4117a22d7419a83170dda027408783752975025ea4b922f15ed0166358802506de0004034807f073202b42d88165093e0dd402c87f3012e51040618af70522288204bc6b1004a09d404b839d2bf633041488036812f30dc14886f880b301a4358802506ea217c000807f015a05dc24f80cf042e0164afe810310b5016610b8cc1012e4d5c382805910b5033e000806900fe0e6435880250b6205dc24f94410186040c1ce87b7050d031e1488317048d02be0578a5a817b0c6c1938d048153121c4db406f808202f413a8bd1027e2d7201bc2dd187900360c7800d006e2f5403480ad16ee0e3425e806f14d209e44b4887b114e286c0348bd50f7a0bbc63b842718f901be006803717aa01a41c68599097a033c0548b0b04fe5134440880b13f6109c1e180b9054500de3e1800d13f601a425e842700de109c067811b01520f0c0eb8036801b063c0be800c803b4c1c20d400d818208440068c9f00d20e5c00e80ad0282513443d884b04e608443de817f18f100760068b39018208445f18069066205f43e08a6f003a1fbc5ef401d818205f41cb817d14de033c4da8bf30b52265439d8251109e245406387b4801b01a4060800d0cfa0dfc05a81e30271003600e80cf03860304108801b0662074c00681412205003611784a70019077653e84a71501074e06082790f7a097a0a0c3210445007606080a914de0e5c1088be3003a2f7c2c480cf03862ea44da81d30b522b3c00d82ef0d4222a43f68903122a1ed439d83310dce1e4c32986fd0571033e060818f014302b405080cf16be08442d140cf815a1234050c0ad032e096c1d180a1019e08442be833102fa0a341e481412b2a1d5c9878bdd149e44b461381dd06e205d2146c0a1198d09460be8a6f00d2007459c827303fe1eaa067c0ad032e033c4fd8837081a16dc2b140cf82d6096c0568197081a293c06789fa80df188c03740cf8152033a050c251022a0c843de819704b602b403480a1042205f4198825f072e09e41468707207a05ac0f18886851b01a413c832106ce0ebc43d884b02ff07fc9c88af881430454190836700d227ec213859d070602843d693610dfa194c0bf838d0f860ebc5858c6909fa21f20bfc06904fe05fa12fc21102fa31e2128c7bd17f60844128425b8d6200943de8c0b0d6200941b681151892161c17486530dce00041c042518f862ff211fc5032545026604c84b0847b138426e422f8f7a31d2111c7bd16bd082e23d854c81fb18f493440bf817e03f42099148840b1e8c5974203855648fa057c0af0f9a2c4a0f2c52122a9015602a8af1158609ec55041cb8f2e14b422241c998a6141c0e3c5cf037303ec0dbc01123c106ae82782af22b506261b38450830f1f1c58b41858b9e2d5a0adc7bf05c1055609391f5027704ec20984291eb104ee7b2841522bd04c60988f51083a)) (q (ReplayFast.packedGroup 6 0x6440f78101255602ea080c00d03de01940128017005e064404183fd017703043cb922d2a5901960068a59004a005c1e4802f013e023c1bf8207032209ac1348065269a562406a91e706b6549411c8607232e37bc11881ef017616fc3728687172a178499e8767268e274c33340bb801a562403280d51bde4d348f382310b22141c2bd8503017610cc2668b95268e03064e980f0817701941e48a3d237627043088b950f2a197435889d316d6422c8428f891fa2422200bc00d005e027c2c885b3002e00ec5778531147a170a00bc00d06fe54940c885912b1229c42d9802f013e081c1358267257a0d5c1ad82330af61394006806b0106005c0f786e328ba1d8c2684017801a1b8c2689651002d027e006837f040e06440a3848b2ad616cc080920d2a4a09ac133835b2735023e006802f06fe06442c8879b0b76023c05d81110b66027c245956b00ce15ec080952524324af4135409f801a16ec088809f038a044a04fc00d0e72020c060952f085a0fd404f40c1801a16cc3cd85910181044e35b882e82230034012833b13a6493c0c883c9028e1d84081c0e90ec2051c081908f221a0ee41428b688207051c10a802d022e0a1483b40f18792051c3b0866681d3183c305908e813f00343cd85910b660fdc04f80c1953a292c52840bb805e0094047833b03f1027e00685b30f36164434084df086e4edc2bd8241089614e2047c08f0176071404f40bb801a1ff431393a303220fe452c8a0f2af9027e00685bb2746238c927849a811f16ec9d188e300b200340c8809f0ffa023cabe409f8e724e8c0328a0e811f00342c8819106fe009401785bb2746238c39c808f0ffa17643088769249e1e6c10987ff0f2e13440f780831416294490c809f0b66292a04fc3c9028e08f42608959084217d488588db11b247c4355860125aa43dc28b9072811f003497e87f5178a01be2a083c8805f00341038191074200bc2dd806f27461ff4471808f0e7244ac138862700b1023e006806f005e1ff42dd93a311c627dc1d0820714a2477c23c805880df003401789f70742081c449837f143a1644b1c8a5913f229040378a45001a27dc52c89f92c7216ec548924f0f36081c1d0802904de3e74186809f06fe0034032879b011e16fc977850500b1027e006924f06fe28e43d7883703de023c268847725dd023e006812b08760a7a037c00d06fe01b498f83c114a223342c14069830e239202cc439024d014e28b81531e2100de13480ff04cd00be017803706fe07848d180b5232e19c42fc87968083478c2018126806f0cc40174031801a164423384fa805f00940f0892f0bc900a600685b300a500960ca800c803701e419e400d80d202ec018800d00821162006c0590732525c40f886b10421fb440e889d10be030c2d7816501821ac401280410062003401b839d048a006c08e83a90052079c66080e9013e0db416e8c3d16160a44376812d116a0ef4a48838f0222044c08a82e5040231a43498167005e0a6c047405980b2047c57c4059972e01060068979006f00340c7803700b21e84020866880b30304358802505b2047c0da4041801a258c02c811d006e003411583170082063c06c810306723fe202cc00d006e0b6a020c037003600340c780f0806f006c08e80c10d6202ec01287a1006e01bc00d80c1001a016408e8339168e1b9c372862918dd00de06086b1017600940bb80d910da003402c811d1ffe00dc0208c3714fa077437c95150956207491589030ca60a645028c048083003400d83950b625294410884f00822d0454a95488083006c08e80c1001a07fc94b82530d26067a01bc0c10d6202ec01287a100820e5406086b1004a1e840b2801b023a00dc2d8816f19821c5ca52411f81ae003200dc01b017725ec006401b818202ec00683732bf60d6432f95fd0672006cade8b4681d303043588025023a33040f385110a8a11647a18036817702ec06086b1004a04740188cc106da079c3d08a71138624bc32f810f034e01040fe80370d3e059422c40bb806e0b7400680c10d62009408e803119820a4401481e704260ea45d98a1b18d20e642d8812d2a8a030c2538925103e0874ac1886b10aa0b92018c18f001b065c0608031001a064a050c429222902664f08796806303043588197001a009408e809918922b3c0188ba88133065c06086b1001a0f6a018c7bd018208440c78099023e006c44d829105b200c40508bdf29222ce40be8511017629bc17788ab0fda2454074417d81820eacac2926c823f026440a80c1031e02842cb82d90062084414c8541075616dc26f81cd1862043c8c28a710476066205dc3a506fe510c08f816b023202ec12781e311660e1a08fc59709be16dc2f3850d023e294c001823527361b8204cc867114e2434060818f0142165c16c80310422259c1d585b709be03a444f87bd036e2f7c2c482ef292229bc59c8207074a0dfc0be80030132093c286825914a5093e15f937b0f2105f61bf957102f906de060818f0142084443389670756137c2db859705b20a642558c31036e24bc168823b033207d40ec89208477137c001906923fa3064a9a41b789be229c48687d914de07d42498003190103a6060818f014208441d584df0b6e0e4c148836d0b2e0b6443080e9021e143c37e9641034e05f414c8c31033307ec0fa878f0d09) (q (ReplayFast.packedGroup 6 0x32080d525001903f6a27800c81e34e3400640e9a4de0032071c5b30019032e2c5800c818316d400640bb83220032059c4cb001902b6263800c813f170c00640938b820032047c5bf0019022e2c8800c80cb163c00640578b1a0032029c429083a3ce2025c78900190106446800c806f3aec2898ed480631e6c0d440278f3e1e6c8df401596fa1edc5bf4005801a00540ec81d703220014013803106fe00a4ac88037238a13940ed92e114b220bc02087af0246012c1e74041801a00540eb8005004e00c41bf80292b221e742f085b3125e16445254037801a1e742f085b3125e0dfc2c89525149628e2014c72b0e9e00a2018c00d004e16cc002892f002a07640eb8a5906fe064401895251472139c2978037001a076c32a894b2736473426686e0806f00341bf9525147216cc2c885e10f3a292a018c00d0b66471404f4027801a001400a81db03ae00941bf8191004e00c450581e903d6051c1e4934713a603a406080fd0002434a018c00d002a00140c881d7028e24bc0ed81d906fe081c51c803107e602cc1318295014a0102018c1d7028e076c0f5945d0caa13a4150816b021900a64ec8638804f003449781db03b2075c52c837f040e1d9c3ce86f7265a0d8c13186df052a194c0438154800b003400a81db03ae0dfc2c88005005200c43b385d30bc2009c2a48a0b00ee16fc0f5818c804f003400a81db03ae00a400287670bc2174c01387fd06fe02d401b81eb12e500de00681d9147206440eb814703b60dfc2c883f303d21e3ca2e804126f204640b44031801a064400a81d70052051c00281db03b200c451c816b019500c600685790aea00540ed80270ffa0dfc1038a0b232e181c0f586470d0e11ac01883ec80530034002801503b6009c3fe81d914b20dfc103874f0052014c01b8057232e181c341897680af003452c801503b2001401381db0ffa00a40298037087e1cec0eb802506fe081c0c8809d016a00bc24f809308de51740f4941906ae08cc8e2852d173e30d402c83c700d21b044be828b05d60adc45a88690aaa288a029c1db03b20dfc001884d1416252c302835f046614b402c4037801a16cc1bf85910af653bc5778a392a4900a600685b303b6076452c837f040e06442c881eb141651743d784e7239e11bca659418800b003400a81db004e1ff40ec81d714b20dfc0c88591005216cc01b800503da07ac3ca945d0f5e180c273884d145d00de00685b30b2229c45e791c515de08b42bd4005804e00a401784d1001a00540ec8591006e001451c805302324eda002c37f000a282a029c00d00b216cc00a81db0ffa07640eb837f0322164451c84e70a6647143c881cb03d2517423781a0806f00342d9801503ae0dfc0c8842b07a20194248402f8aca0032014c029002a075c01381db268d00a60068029002a009c0ed87fd06fe16440f681e91416517405a802f0cc60fb403b951700c900be0179379265a0162017c00d016a16442df95168053003400a81d7004e076c3fe81d914b20dfc10385750aee042c1b182610f9e138c274879703d251745d88790804f003400a81db03b2075c52c802506fe081c0c889d3067600bc01485750aee0d8c13087cf09ce04242748767004d00a60068191004a00540eb81db03b20dfc2c8802925c21eb42f24029801a0cec4e9837f0b2200a40a391c50b6654942f2879b12d500a6014800c805f003400a81d7004a0cec4e981db03b20dfc103819106ae0d7c08582fd005e47b49bd82550fd64cb4078402f801a0dfc0c8952514720a843af8029804e16cc299402782060f2200ac02f004a005419d8026802b0054013c01703f100560068769002e023c017802506fe064418980272a4a29c40148c0303ea08d401b84cd00a60f240a38015196a01a40978057236e04440458f191e3e3c4c1878ef28117038ca144057825e005402b80e3279e207c435812f02ba40b4814902f0d8a144c14582b705d5015e0808f1b05160bac2898f4280a70034001837f0b2216fca9280532ad210ac8c2878f07a1014e006819100b204441fb826b151228e201bc00d03ea08d40018c030b7e0dfc10380a500b2134450986390dbe13949cd402987da0034538837f2a4a081c0c88591014a019421d81f5046a1b9c1ee87890a1e0f240a380370f1e104400a8357005248cc0cd8a3900e2014c18240298c162a8436786d52141009e02b800d002e0fb40c6820706fe00940c8816b0472000c52c802f004e2b649068123139200a44e08790804f00341f6818d06fe465c10382390b221da40c88213048a274413594270d6213cc05292c70b861e2496983c90c1602b405d907d1fb63e3c144808b004e502c42b40bb883e236446e86ab24aa4984144907080af003402b84cd098e02ea088c96f243104067908f150d923c7a05dc00d002e07d40018c0314b2023c1bf81910b2205ac2df919711ea2e54343826b0c8e48342bd812315de140499e805880af00bc52c801706fe081c0b58239232e000ca08805900ae13440188aef1425015e00685bf02d6015c5098831142e027e577853280cb4de4963945c802f00340128017005e0dfc0c88065013e51740f780bb00d60ff204fc00d00ca005c017809f011e00941bf82070322040450580b502d65624133835726aa1d8c1ee810d1472020c0374101801a01940128017005e) (ReplayFast.packedGroup 6 0x61c3cb879100820fd413983ed032a026c30180d2832b46b48f4409b8002026c025819504220e941318737010a178406982670bee0824347427380021e4402581950c1211b4a5a840113a1098e39282c105764b7a130c00104c209cc1438263031905260a4814701d2030404f42878f2218240008187042210b401f804101d20eac04f80c1028e036413bc455047909ce000843304c7098c137c62701a106ce2fa81b323f2101a131c001168d09861308001005d098696080d084bf2e6c2538b9084b317841e5903906a21e0a127c7bd12362b4a120c11b2a2606a2114c7bd162508163de8bba8403129c0d440eb959603840758f0283fb1f0c00f40958ec218943ae86f7060d003604a800c83d7153c6824169893e022c0ef8025012216a424f808b038a05a46998ae70966079410880bb013e061c6a58b730ae616241e28399103a207c411890310d6245c0f5943b030a32644b3836d19b2193c3da86930dba194c3d286fd0f321e4428782f305ee17e40b6946e83d714ec6a041e58a8635220b4c091038a0e340b481e5294e207440d884110f61f0c5878d950f7a37343cd951307064d846038653014609fc1b4944d273208a44b480bd18da07f45a88cb883cb1f0c0eec0bb173505a60e28211017605a40e6c7bd173905a60e2821101224fdc24f818704220734a1d81eb093e0844259818502d224ec3de82511a0d0736108853b0f7a36e20e2c1c50392077406b81cd03ca36f43e18201274614ec6da41e5838a127c0aa41dd838a035c3e381cc83931acc0ee813e838b071435981c9004a2e3c0e641c9838a1acc25b8b110fa200940e641c592fa04fc25787b91b2d070e8ab8515213106c63dc8d4a835f2da4688812d1755053e0a784ee833b1ef455241698f7a32ea0a7c12f00d104ee2d08052826304bc0ce405d80fe06a2015c13b00560f1c098402b82d206bc76781b1038a473487d8057084a459423281c3005601747b684f70a2e428202ec62101c615ec29190a105c6017441c88c5029e251482b90e522e107160d7915082d306bc767915102bb2824071815d02fa002400391e109ea173c1f0850502d106c67b281af88523d4470484231ebe06bc7b590e51e1a071402b8465038600ac0d880e30af6148c0a98f20838b182428f83e50012001c50484f5038906be2118f5f1c1206bc01581c78a4e070c315915502ba4784003817c8387015c23281e4835f108c7af8e090dd606bc02b8465239a3ccc0d8851101c615ec29186bd1e4106c627b8f6d0a2e3c820d7c7811c122164796848909da06c47868a0901c605760e488f281e30ffc16b85cf0d39018e294853f1a95017e2a0806301e206bc8b0840f00be05748b441af88261074211914b22ba057601f93db010e019c29a83ab00ca13da078c0f11eb6104c7b440f1882a10a48b040638aa21504078807900fe10a40ae806302ae097c18a90a520b6454c049804921ca4f7c3d484b922ea081401540f18aa203c407181c304be3da416781c704ee11c42398f31239a00ac77785fb035e3cd48f886191251070e078838100d6295c10e9307010e4994004803d04c2098c0a9815f04b207b4137824f125a00ac13982410386055411086e70b0109064d286df04822a844be80a3181909ce24180b326be439c1358241154236d46068c73018a087c801424f81e2295c035926504c6054c1378523010e0024071824f0f3601942bd809f08ce13d2137d0a5083a4242127c06b24ca021c01e808b10ca093c9eb81951921096612c841d227d098e82d841d209909867e0841d1f6103c6955854107560f2407890d304be0b3ca0881f4838f038c70782cf04c2032c26f8b1d0af6071c49b426189120b3a12fc25f22d210a47b1425f884610947b44259a25e05640af909126a64132027d5cf2836013a05ec0bd1a920c7c66c404fab9e013c186425597ca1ef460442538f3615ea120c2550482094a12ac2550482448a12ac2410d8245ba129c6d30d7244a2127d1cd26ce07d2120c6b50d9a1b14892423b80ca0b520b0c161082a05740ab8429226641449bf9094814308ec20a80a084773cec2098f3e8473312c6358b4b18f6234c63942358f862e6a119c7bf1a9108c66218c4718821104250825d0b4e1252029c0532222018c79f41b7810e019c0db422b8456012c504422b87c2121c1f185cf2846063210ec0e3019630c2109c9fd15410806550897d094e37220ffc2410c82228a0e9c1d312f907ae3de8d9683cf15ac04f41e183ce108c0f041e783ce103c20c914683cf079c8a641d38f72074a0f4cd1d0f8e33820efc0e3013d00ce42b925523e223740f581df006641240f4904683d7434486681e98c2e18d20f3c40922ad0786209841d228906f63a983b70e4a06f20eec4af12f9073e2548664839b073409f897d095e34ca0e6c1cd1542129457341cd896e129c6a341cb81c6015c04f41c581c61412006d1b3001906de371800c836b118400641a1846200320cfc70d0019066e231800c80ef01dc006419988ee00320cbc293001906564ef800c83272cec0064191937600320c7c4f30019061e1ee800c82fb11fc006416f8b0600320b4c9650019059e467800c82ab1fd400641278e3e003208fc8cb001904763fe800c822f1fac00641138bae0032088c3d10019042e1e7800c8213073c0064103aad2)))) (q (q (ReplayFast.packedGroup 6 0x22c8f240078012002c01a80b30002023c049800700521b6c352805923c20b5c8e68089002201347cd81010af6525427280050b9607fa014c0070016002401a8001007a09aa003c00b000e002401a8001005200ec019803da39a016201dc34f0202486403880398012002c02c4033816609a48d28353223a0402014c0010bfa0162003c00b2256001c0048035000230b402c4009800201bc0598001005205f402280b3000200a40be912b0012022c432808f001600d40808113106e0d540ae8033271e0f8401585d1089a15ec01c8525196e0134050821f04aa0e040b083bb155a030c057403980160004059938f0056147c42c849f00be1e44153805d035205fc031807d1e5e11043d98eed037e08842a3403389be26ac0cb8111253e066c9464029811e022c00080b310b200d40b690e511e6314c32b84df0232173c014857b06b60d8401992b30a62473450b808904e100ce1b0835b001600d4000803300da01cc1334033a3c2050c08882fb171100a62e7857901f606e49858011041a46e40b792e506c5002e00080b300160654037400b80520004037803500022c842ff808d03aa0f340198087260e002c05380ed01be075c4fc811b0ec6087c05f40338002087407185ff079a02cc0ec80670ec609ac0268c170e4e14d4351804f0faa1ffc3ac8691015100a601a8001164217fc059821100b602940718033010e0764033876304d6013460b85350a621a8c01481bd21da2bbc0ba4033806a000459087690422016c2ff81d5014a26b4071919b012e091405986b1000e00e401e803b253e029c60b80df027e00741a783530d5209b42f686db017e087c22b803305110296000815280b7000405993db090e00fc0ca83e50dbe1c8c02d849c812f02cc000808d27b6121c0ca80cb0a8213da02dc7990662174a01ac0b300020364045805b018e00d40128a9306fe025c00e800700d607549ed80a507ca1b7c32685cf0d5d025e01a80010166025c03f80d9015f37dc77f8413083a3bec0ae8ef8806b009401a8097018e016c5499513015d00d604b8211006a009411440c7804a0004059805b019e2d145b880971626031c03f849f01ee0ddc40340cf819e03440d5c7c308a5034610887bd0069033e04b80b3018e016c000807f093e03dc40388a7019e1f0c5c882ef1699033e1088807114e1ef45c982ef169d031e02d8b73046a016c10881cc80b7033c1cc8097000201fc06c849f0b62016c0689513036a216c111809d036606ac8e681c31886352c03194f519320db4063899b19b1070e13c93fa836b544c58987bd1519034606c809700b616c406783990166000403f849f036a210c1118c2b178231743de80a3151a03e4108880b01a22204a2641b5836a2f9413c8bc0836b09fc13a8c42836700040c7c5410121016e00080b300fe127c1cc953b031e09fc13c805b177e544c3de8c6480b70004059807f093e033c1cc953b031e09fc13c949710421fb4061885b013a16c4220849507d6097404881ab00b620dc0d9405b84fe09e403f808b02da016c14b897503671ef45e6405b843a0e0402d41ab816600041bf8101204607520c7c0cf073202cca4b88210fda000403f849f0186216c04e953b104a16c40b2808b031e544c1bf8101011e06ac4988441189e08c424a89bd07d6136429885e726a6029414b41ab893e02cc067800100fe0e64a9d80c310b6063ca89949710421fb404e8c410d4255240bf81bf0346125c39d843f07560fac0888a7903c659743c8418f928624c41054097812e063c0128a98831f063c04bc0b3027e033c0ce849f0f86025c10880b3027e127c3de8ac512622c420cec49f157224c45734195843a121a0c7c19d0f860844551418587da08ac0c6417381c60eaa0a9c541075503f607e87368273176c4a784f081fb173c8f089ef14e103b6071839e81d3056c5bd40e7a3d2077a068c453064e2c4a025cb7d0bba3132007c00f00960cbc06987990c0606d2025c0d10002012c0c2800f00020942070c39911de0f12068c00f00020cc43cc87972c3e1d5406880c101fa0ec2068c3312c3e1e5c3aa8799000203442ca813881a300048f481df0761032607194c6813701dc8dd8075062101060458025003e027a007c025001e0004045809f003e08440c380bb03be0eac3de8ae1154a0c6c29d824f28762c6a007c001005e0104130809b0ba603a407e80c10ae2000404d89e107ae0f4c02b82110756034c06881390baa063c23e890f0dd20cdc8c5800f13a2038421680c90c66039c22e40c981be03b4180400f81a200044f0821107561da4358920d13823f94903800f02a614540b980ed038603240d590f9043606ca0b9cfb71f3205cc7c041538ed2054c0768f911f0a05cc7bf41538ed2190c06481732139003e3b4800f132e054c0b9908081c3274421689bf0c5e038412b40e980020984020809b13c2174c0c380e910ee52e4a1d83e881d30984020809b0ba6000410880d3139e0014347409b80021e4404d80e929720654a5a89cf0ef1065610883ab0002034c23e80d1029203fc227823d01da06542898630832b3e4c28a8fb882932744216827681d3000443b409b800221dca4d404184c200044188041028e030407e816701361e441e683b08137174c0a489e0808320c400081df0082486c59884330d8603a2020c00103be) (q (ReplayFast.packedGroup 6 0x19c3cb922d06061d542fc804d0e6e19b49b0404d94e203042b9837b02261f6c3b293790c9a16841648213010a3fe2024c0410066038c0608147055601240c680ad296a1e4417d879880930104019808f0869011e07180c113e100ce07180c10556080c019808f025500ce356803280830104022c0e300dd01069d180c101c6051c15583c90ade003c01f840514fe0cc409e91310032041c1ec87970e760c0c2fc8045008201a2022c1012a0202da020c57106a60dfc34686510d26038201fc08f031900ee190893c8067000c3cc4027804e2522015c08b11d20aac0a2928705f2099c00c8175040e02da00ec06122c600ac3ce939d150e247200bc20102fd00460128017017600741e480110066000c1f6800f082201240b5803b029e3c747c680dd0a763f64059843d0a121e4201dd39d146a1e3c90680470a2e3c747ec80dd1f1900ce001800f15421f1c0204011802e000c00e818d001e0714a10802f26c2509c0088aa10d7e1b4401981571ecd004600b80bb0006007400781c50afe508401783ed26c24de441b8a35241a4e743c79523008e0cc41f6936126f252740c694270792004429d83bb00660a2c175872f18cd00ce3688674802300440d7402f806e0f2200ec0bb01cd005e1988339002d00462578010802f007408f80c1273a1c4c3c793a32a4607b40aa83c90006003c00b9435005e182c0368011035e12bc022402f8792000c007831300760a2c1758b29005e1d2c019402f85222a8413f926d0a76070200bd3610c060f240e288e30762011440482df00da426c00b803b20ea093411c8a62803b061c001800f062600bc1d5801d067200fc0b380c100d250ec01d828b12360baa01fc003001e00de29d80b2803b000c00783ab017604c2001c33900de000c00e818d03c200fc0db401d8006000400e8339066e07b42a0838107920874029808d009a00da029c01d067215041e4821d0702000401f848707ce57d4059404d8a820f2410e83810002023402687c7045e005c5f3404d8a820f2410e83811aa2005c0a64037806e0204550403795d62aec13d8ae8803b0ce40018059000e11c49b08001003a000c02c8465006e1e3c2a0805f033e1e7c2c940298e6e13ac1294003815e038c001804d00a601ac0c3930724ca00a2029c003030a000c0e5404d81c6079c001c00109a2015c19880e30176000c26f804d022e2c740a1917312ba11cc2328028809b000c00084d10f1e164c085879f038d00761c080b28007000c05d80e30002134402b8331066e00740298837009a42b49b3947f0f2208b42e7965c809b00042688057003a000c0298175009a0d545388339017e071c09d405388e6102c029401d817600042688057066e0072001c0bb0002134402b8337000600764f78def02da478400e80d50ea630b405f4003867200042688057239a0cdc53885a1009a0404205846903ea000c03d85210f2101368e6834f06a60b4c02640bfa39a000419c80bf0276040c0fa40bf8f22000426880e302720cdca1a80fc817b0e0457440b383761f1c3dc8d54815f0ce4037408582be3f22011c0850106008a054c4c5046d029e3de87c31a4102960058d46814318943c79318812f14ec2a18319041d00d601a8d1d064e337a049c521237902263b480890fae08ca044c7c31a8d021e25d81cf1b9101f603a928680e7111c0af81591f8900de08883ab006e032c0c6800100b2023c03e807308ca134203ec18d00021e4401285e4806f00dc214813480e748ec304857b0a0a1732038c645005501b6097813316c206bc142860a80c7056c5db87c301d1017e1e4810907550176a8984270615016e05681ca80a31084027c54308a5011e56580eb1efa039477740459432448201ec025007305fc01c800f03a500ee12d86d70da6426201cc0390a8200bc1e440398002074c000803912fa1ee45594039807200ec2d88399027e00044be8d970d2a525c4118917152a1ed201dc00100a100e6000897d0f7e1ee46d84035863e1dc2019c9191e8602ec5bd403186420622015c6030c95009e39e874b19f900465b288048017002c3b48001011600940ef83c90f860792005c00b04220004045809f02e6002c0078540801b1444007800d01e20004007818d007e062a006c00f000213fc0f0400b801600946a4400b83ba05dc3de8dcd2a26301c587827f084e4d846ca81690ca6028c2408a5b00161ef46e69513180e028c13f838d0752201c41f887b01f2089ca268079034e0c4c5c480bc8017206caa281ea80130af47a3400789a2000605d8025006a00040058009000e00340088059239a284c04581f903ea038c19b8003008e04a2008c0090016016401a8001239a0042006c035000200e48e6800d00230044077826a802302cc000935f00223e6a006c0090016016400680350116009c047857a804f00048e6835b06c20224134400d804e001c004800b006a02cc00085690ade15dc0b5803113de01648e683a700e20fec3b1800d005606a40bf806300fe0e041dd80c3035a115c77c40318012002c02c800702d6002c01a80b300024d7c8f091cd020a1b7c616912b01aa048c10680312a264e749d982c703ed00c68c993d6804f00cc04780cb000e0024005803501660004285816b024215ec002879b0062009c0bf807f0056380422b8df48067000426f806e8053) (ReplayFast.packedGroup 6 0x51c3b08adf0c1e423a00ec0110032002c00980c3003e003406081aa80270064005801700220e64007800d01c60f2400e91b51046245c0978013003e008c00a8ac3154e0902011c0e30182051c0e840158b3e4e84a9480148027004400e91b51046245c41087ed0032002c0008399001e003407183c90182167c011888b0f6a586439d8027005600e410a89d7002a004a015c00b00021ef4053853d002a275c2958aa71849009e008801d236a208c48b859f0732038c1e4800d0032002c01187b50e7620843f69619111604bc0079513084e2ffc2568cfd0cb6005463140238002561200ec017001e402a00cc0170022003c00680e30792030400c81470ec2007409b81e9025e1e2c7ea401d801a004400e80c31961007604480268033006401380190022003465880c30111006600c80110732003400e8823122e28a4011817b0f860a02011c0110732006400e8823122e28a4349801727410076008839901c652341e44019802e003c00680e30792030439d873d003201dc186817918720a7418483a100aa05ec22990048033038c1e4873d0e7600441cc800d0b3e006409280230056060400e88210d261fb465885e5005a503c6b2961912fa50d42de80310bbe0baa016c0e307921cf439d8017002200343e38233095e1fa40d18d3d015a30a2015c0e307921cf4013c011001a030465880c304fa1f1ca07401d8f66005c071801d0791008e07183c90e7a005c00680c101b605ec229801d8a26405a00cc0e307921cf439d8017001e0034060939501b605ec22980190a3a405a00cc0c101b605ec2298fdc802f030406c801704ca003c00c801c802f005c00780e3018223a4186801d802202e48da88210fda0074005800d01c60f242cf80230e961ecc0f88215014e58640d180270cf2034a011c011017246d4411891700020e64ac28a28803b005c07180c111d202e4008800f001a0f248da8823122e00745b4802d006a423a00ec0110732003407187c7042a08cc34a8a28802f038c06088e901b2003c00687610032030406c80e30ec20e841328094802b075c1d080e301824e5418488e90d31004600881fd00221f0c00b800b0002038c1e480110e7a003c00680c10ace1e2c00a83832a26109c59a8b71094e26cc89d8b450ec21ffc00cc0e301824e8450888e91995005e00680c100c5004600680c100c600340608b7d040a003400780c116fa2a8c0479513084e2d0c12f8b9104fe028c8818fa502be05640b580472055003e071818f001a005c2f28019273a005c0478011001e003407183c9018215c44719379125620dc16392ed24fa048c9068149196100669ce8017011e0044007800d0c06038c06085710ade0fb4a4d8739010617649d58329058e0aec0a38113021a562405887cf0d15005e0478011001e005c9ce84270ce603241378bc4802f003c00680e3012e0f22009c04b17dd0046006808f26c21b9c2f2400f811e00443738045001e0044041808f01c603042b3856f2792004c202813d01c6030420285670dca005c41b817506fe49e200bc0c101c6051c17882f50ae605c4023802b0151004e022800f010615c400985ab01620682009c56f0ace4f240078011008a020c005808f1866003407183c90182004c37283fd002e10cc9ce871900e21424320805d00a1004e0078011008a023c00680e30792020c07186e507fa113c3b082f70c4a0062008c00d0bca231c19d80e3079200340078045011e03042b985710ade249c0088013038a07b49ce838303de020c00e8433089e142405082f7251620dc8c184c4803b159c2b78c3301c603348dd850d05be04643d74013838a038c06085670ade051c474840505ea019c17d91310a1e0ca42168feb0f4e30a40158012802300349b085e4801f023c1f6800f07a60112007c3ed001e003400881c5082205442f2401187da06141ec818d00ee0044007800d01c61b9407f8627168e1a8c32086e7131a2a5c12c868e80230034071876105ee023c0c683ed22aa18ac1e980110dca0066071875d0bc20074373401181c600340c6862b2632003400840138182013a007c0e30026003c1e98f6d007d004e00780c101c6051c17d82f105ea0aac00680130c1214241f2803f013600641948c868033038c060814705f2231c41b936127c24f42009c0e3018200342b78193250e01d40c6800100234e742f2400f81c603042b3856f0a1a01f402c400d81c603040068333001a023c008400d801e038c00692ab019a10bc04c400d801a003c1258799088a142404783ec801b003c00c800d01c6023c03b85730ae2159c0118093243627843c7801300d611144e481f680471e5c07180c10666023c020401981c6000c3f8400da73a038c1e4800d01c600ba007c08f01c6063c01980490dde003c5e284330c122cc40c680190ade00dc0b5937901564d8439b8083096a008a01bc03300921bbc0078bc5031a1e3c24280372a4650d4021867f128e07ca01bc0e30792003c006803680930064020c0110f2d00ce00c8032801f038c1e485410182038c1e48019011e4e8c2b8856f001e249c0e2844f029e00cc3c78433211214240af902a806700443cc4019811e010401980e301820aac2198049003252d2024c0e301820e6c0a3401981c603040248041006610cc1ea8a7f020e00640a3800f11d20cc407180c1080a))) (q (ReplayFast.packedGroup 6 0x1fb443d849512d211040258044801f1f1c02b400780121e6c00b80250792019400780b5002200d49ce80bb002a0384003849f2746548c5218059106e01e404e94952432266c1c6956b0a6a1e3c039801b011e00ec0618083101622044b480971665006e3e38017001202ec9d1952300ae01c400f801d022a300200ac01700120384003802507924e8ca91879b00ca0054337811d221202bc1db83f50059004600b8009004a0044022801b00a6009405280e1093e548c05d800500d6017c06881a4803700440228017004a00249d1806d0b0a0294070849f0f36019404480bb26c2003c035865300aa136449a4011801200840088695002e002405d80250792038400380110d260344014811d03b6105a008c01700120384003802507924e8ca9180111932350401980150cde047488483f50ea6299429a8313024a02ec5b98115006a0e642d8801b00b100ce05d8025002200a65f28017004a0f245b985b11a660224026800927463504a918c99273a1bf408a899b19b20c5c4d1922e8023005c00480e1000e00941e493a32a4600442738029023a0fd43a9802d8a6a290c01a883700b2019c51c40298022136400b800901c2127c01293a32a4602ec2d68029192e34d405c8b71011e028c1cc80dd01322074410855711721fb447584970db24e7437e811505d900a62d680ab08822d4c1dd8b350b0a0134044836b21c20d2c1a283492b5d0046004879b00ca0154007c01700124e8ca91936112a6256c9cf40098012003c03080bb0092009403485af005200dc03f80cf01d600b41cc8010805b013401987b917e100a60128069015600f2007c7c7001300940048019001e00dc03f80bb00d20e2c00880c5012600cc028400f804a002400c80290176003a014c08f008d003e0048017004a0f24034802d007a038c8da8821103e206c405881710f601bc1d6899b00e204b403e800f00f20204014816280fb024c0028050801f005c01283c9133651c419b8c150ada1e640fd82cb001d01be034838b00fa25a404e808900ae0de406d402d81c6002400b80250792031404580bb007201a405380bd000e46d4410881b101621ec03e809512d2027403c805702260cdc4cd879903320b2c55e4009804a029400480e3007a00b402f8931008f02ec034402d801200f40718017004a010405280bb00d2023c051881d10422274405809b00a600140168081013a0de2016c07912e1002600b80250792029401b8009008e02ec012804100a60dbc072807f0b5a01a40b2808f0732028c06f80a9103a085c3f9828f005a01bc1de80ed28e2021a023c0330013005c01b807f000600941e480a5008e017c068808d013e03640c183650011027e03f8f01043a021e1c0800080c300940d840198f7a006200bc025018e035c1e480bb002d002e077800a80b71f1c02240178f3603c400b805d00c216bc047838b013e50d402d80c9010e037a04fc05d002e02c441087ed1016023c2d78045013e035404280cb009f00fc06480d3009d03c6078806301de02ac3e38d3c81e350d402d80870192018c1cc80ef0b5e023c06f40ef8f8e08ca028c7bd00a103b665187b900ad03ae02f87b9189d03163de80c48167012c0498026806b4e8c471402986f6043c04e81008023004401a400d801a00a2000c0010165021e00080870069018e000806281d3000411c40e780020722072c001039d038e00081c481c3003408f4069800201a206fc223006903760df803481b7000447340d580020df203fc07f0069034e112803481a3000414040cf8fc200d2066c3890069032e000817a819300d400085bc818f00042f240c580020862061c001049200d2060c00125ed02feae88034817b000441540b9800223dc01a40b78002168205ac00d29dd02c6a838034815f003452540ab8fd200d2054c85b0069029e0008212814756dc01a40a180020b7a04fd6190069026ea4880348133510401a4097a89a00d204ac0f70069024e13f8034811f030c01a408d818a00d2044c0a3006902160008d1c810703e401a408181e600d203ec0f5006901de00086a680eb0004345407180020a2a037c00119bd01b60008d5080d700045bd406180022eda02fc001189501760008d6480af00041754055801a15ea029c00117d901460008c22809f0004610404d850600d2025c285006901262578034808f000406d4045800225f2021c001191101060008d668073003404f4033816a00ca01ac039004a00d405d8a98806b00040068039004a32c465a9523023e1e6c0328035027e2a840b283990b624e8c9ce936115d21c4c2c28ae7033a110434a800505be25042bd84d90ff650f443880b9104a2444aa287b515aa1cec121403fa31a001201ac035007300040a04035801a00d40c88518806b016c01a80250072000cb0f4039800232c201ac025006e02f4000800d004a00d456a8ae715421a5465a9523024e2b1c18a82911ce100de0068190806b00040128cb080670de4002400b8016503a017c00b011100b6198844880570e64514402780022ca2011c0650ffd007e0058b98803b002c6da40198016372a00bc00b1b910056032893280271bc411f4011895654ea000c00d0116000404f400f888a486c94f83e900b10036012801d0022006400580130186005c1cc800f001a038c1e480c1025e50fc4118917002a) (q (ReplayFast.packedGroup 4 0x169c0458039000a127c058882110161fb424c80ab004a000406a8085018e032c3cd804e800f000c0458039001a001c022400d804a022c01c87c700090026000808f00c50016000800316fa001469e8007815a1502002c0011a9202ac02e4001800a0004a91808b000e00940018511273a4e8c9b0871d0e26002429d8246800b001c02d87c7000900263cd80a1128201540068013146d001600095230006144402b80bb273a4e8c9b086fd0ca60c8400480050166009c018808907760e3400a40098002548c02b832106ce0094001851101d2033429d83ba800300043de800e8003003c3e380250012001c01e80e30006144405d8069011e02c446989311042206c0008043101621ec037807d029602ca007c0250012001c01e80bb00d2003c0558040801f009400480030b4e02ec034808f000e00f422080e3017e20843f6849901a2207444e882502ca14444de809b09b2136c000943b000a1ee4013400980121f1c00c40099a961ee405240078006144401b818e8007005c003803700060024afa8025079228fc9b040078022001c007801a802b23f44b4400f802e00944cd83c8800f005c00480250792001c07083eb002a4e7437e80112a4602ec24f93a3001e266c1c6801d0776030c08a855d05221f1c038401d8162023c2d788211036) (ReplayFast.packedGroup 3 0x250006000405d8062800300940028003000200240038071018e23fc02b88c70a9601b2003c003000e023c2d780c70732028c41088230fda245c005800d006e039406f80b7001e000400193610cda4e741c1879b000e023c2d7869300ee008c24c802b0bbe10fc39e93ab033e0242007c1d707424d84336939d070605dc508918304d60d741069195062220d411d807b147500360039361273a180c0738045018201d449886491422017a005c79b000e50d401f80e7008a034422080dc80131f0c00040078002009401740058f7e0002001c769000302ec0008025001600940008063000e110401280090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38287 : (runProg 6 (evenMask 217) (s38287,get4 s38287 0) p38287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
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
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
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
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h44 h63 h64 h72 h76 h78 h80 h84 h88 h103 h108 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s38287 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,(R (R Z7112 u88 88) u116 116),(R u1 Z3 1)⟩,⟨(R u29 Z1050 29),Z4540,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1814 u103 103),Z5479,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2532 49),Z5992,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3617,(R Z7340 u88 88),(R Z164 u20 20)⟩,⟨Z1216,Z4704,Z1216,Z1216⟩,⟨Z1972,Z5577,Z1972,Z1972⟩,⟨Z2778,Z6436,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z434 65),Z3873,(R Z7634 u88 88),(R u65 Z434 65)⟩,⟨Z1403,(R Z4870 u72 72),Z1403,Z1403⟩,⟨Z2171,(R Z5682 u103 103),Z2171,Z2171⟩,⟨Z2956,Z6744,Z2956,Z2956⟩⟩,⟨⟨Z750,Z4246,Z750,Z750⟩,⟨(R u93 Z1535 93),Z5272,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2331 45),Z5775,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u44 Z3066 44),Z6908,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3464,Z7163,(R u65 Z32 65)⟩,⟨Z1114,Z4576,Z1114,Z1114⟩,⟨Z1834,Z5503,Z1834,Z1834⟩,⟨(R u49 Z2590 49),Z6072,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z259,Z3675,(R Z7383 u116 116),Z259⟩,⟨(R u93 Z1299 93),(R Z4780 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2031,Z5605,Z2031,Z2031⟩,⟨(R u63 Z2807 63),Z6504,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u78 Z504 78),(R Z4006 u72 72),(R Z7665 u88 88),(R u78 Z504 78)⟩,⟨(R u12 Z1425 12),(R Z4891 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2229,Z5705,Z2229,Z2229⟩,⟨Z2985,Z6774,Z2985,Z2985⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4382,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),Z5293,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2384 45),Z5803,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3158,(R Z6971 u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3528,(R Z7230 u88 88),(R u65 Z66 65)⟩,⟨Z1146,(R Z4622 u103 103),Z1146,Z1146⟩,⟨(R u45 Z1873 45),Z5533,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2682 49),Z6160,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z308,Z3729,(R Z7508 u88 88),Z308⟩,⟨Z1346,(R Z4822 u72 72),Z1346,Z1346⟩,⟨Z2053,Z5635,Z2053,Z2053⟩,⟨(R u64 Z2849 64),Z6592,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z557,(R Z4030 u72 72),Z7725,Z557⟩,⟨(R u29 Z1473 29),Z5218,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z5725 u103 103),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3009,(R Z6824 u88 88),Z3009,Z3009⟩⟩,⟨⟨Z926,Z4452,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5423 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2476 80),(R Z5826 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 (R u63 Z3270 63) 64),(R Z7025 u116 116),(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,Z7307,(R u1 Z104 1)⟩,⟨Z1191,Z4666,Z1191,Z1191⟩,⟨Z1949,Z5554,Z1949,Z1949⟩,⟨Z2754,(R Z6272 u116 116),Z2754,Z2754⟩⟩,⟨⟨Z357,Z3799,Z7542,Z357⟩,⟨Z1375,(R Z4847 u72 72),Z1375,Z1375⟩,⟨(R u109 Z2115 109),Z5660,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2889 u88 88) u116 116),Z6713,(R (R Z2889 u88 88) u116 116),(R (R Z2889 u88 88) u116 116)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4215,(R Z7785 u116 116),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u93 Z1497 93),Z5247,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2308 45),Z5744,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3048 u127 127),Z6859,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z979,Z4515,Z979,Z979⟩,⟨Z1759,Z5454,Z1759,Z1759⟩,⟨(R u113 Z2515 113),Z5853,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3319,Z7082,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3393,Z7120,(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),Z4546,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1820 44),(R Z5486 u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2556 113),Z6012,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z194,Z3633,Z7345,Z194⟩,⟨(R Z1224 u20 20),Z4716,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1976,Z5582,Z1976,Z1976⟩,⟨Z2782,(R Z6452 u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z447 65),Z3877,(R Z7639 u88 88),(R u65 Z447 65)⟩,⟨Z1408,(R (R Z4877 u72 72) u103 103),Z1408,Z1408⟩,⟨Z2182,Z5688,Z2182,Z2182⟩,⟨Z2964,Z6753,Z2964,Z2964⟩⟩,⟨⟨(R u80 Z758 80),Z4326,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1555 29),Z5278,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2337 45),Z5783,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3070 64),Z6921,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,Z7179,(R u1 Z37 1)⟩,⟨Z1119,(R Z4590 u103 103),Z1119,Z1119⟩,⟨(R u44 Z1838 44),Z5516,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2614 113),Z6088,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3682,(R Z7489 u88 88),(R u78 Z281 78)⟩,⟨Z1316,(R Z4802 u72 72),Z1316,Z1316⟩,⟨Z2036,Z5615,Z2036,Z2036⟩,⟨(R Z2835 u127 127),Z6524,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u12 Z515 12),(R Z4011 u72 72),(R Z7678 u88 88),(R u12 Z515 12)⟩,⟨(R u84 Z1441 84),(R Z4896 u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2233,Z5711,Z2233,Z2233⟩,⟨Z2989,(R Z6794 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z900,Z4403,Z900,Z900⟩,⟨Z1606,Z5298,Z1606,Z1606⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5808,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R Z3205 u128 128),Z6984,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3534,(R Z7251 u116 116),(R u65 Z70 65)⟩,⟨Z1151,(R Z4634 u103 103),Z1151,Z1151⟩,⟨(R u109 Z1906 109),Z5537,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),(R Z6188 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z321,Z3741,Z7514,Z321⟩,⟨Z1350,(R Z4831 u72 72),Z1350,Z1350⟩,⟨Z2068,Z5641,Z2068,Z2068⟩,⟨Z2853,Z6616,Z2853,Z2853⟩⟩,⟨⟨(R Z562 u76 76),(R Z4035 u72 72),Z7736,(R Z562 u76 76)⟩,⟨(R u29 Z1478 29),Z5230,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z5729 u103 103),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R u63 Z3017 63),Z6837,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z953,Z4462,Z953,Z953⟩,⟨Z1723,Z5427,Z1723,Z1723⟩,⟨(R u49 Z2495 49),(R Z5832 u103 103),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u64 (R u63 Z3274 63) 64),(R Z7041 u88 88),(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3574,Z7312,(R u65 Z117 65)⟩,⟨(R Z1196 u88 88),Z4686,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1954,(R Z5561 u103 103),Z1954,Z1954⟩,⟨Z2763,Z6288,Z2763,Z2763⟩⟩,⟨⟨Z365,Z3823,(R Z7554 u116 116),Z365⟩,⟨Z1383,(R Z4852 u72 72),Z1383,Z1383⟩,⟨(R u109 Z2128 109),Z5665,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2893,Z6720,Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4227,(R Z7806 u116 116),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1502 29),Z5254,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),Z5750,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3052,(R Z6872 u116 116),Z3052,Z3052⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4522 u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1763,Z5458,Z1763,Z1763⟩,⟨(R u113 Z2519 113),Z5858,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3328,Z7086,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3403,(R Z7131 u116 116),(R u65 Z24 65)⟩,⟨Z1091,Z4555,Z1091,Z1091⟩,⟨Z1824,Z5492,Z1824,Z1824⟩,⟨Z2575,Z6040,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z226 65),Z3644,Z7360,(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),Z4724,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1996,Z5594,Z1996,Z1996⟩,⟨Z2786,(R (R Z6472 u88 88) u116 116),Z2786,Z2786⟩⟩,⟨⟨(R u12 Z462 12),Z3882,(R (R Z7646 u88 88) u116 116),(R u12 Z462 12)⟩,⟨Z1412,(R (R Z4881 u72 72) u103 103),Z1412,Z1412⟩,⟨Z2189,Z5694,Z2189,Z2189⟩,⟨Z2970,Z6762,Z2970,Z2970⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4350,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u29 Z1565 29),Z5282,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5791 u103 103),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R (R Z3099 u108 108) u116 116) u128 128),Z6929,(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R (R Z3099 u108 108) u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,Z7185,(R u1 Z42 1)⟩,⟨Z1131,Z4602,Z1131,Z1131⟩,⟨Z1857,Z5521,Z1857,Z1857⟩,⟨(R Z2626 u116 116),Z6120,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R u78 Z291 78),Z3689,(R Z7495 u116 116),(R u78 Z291 78)⟩,⟨Z1328,(R Z4808 u72 72),Z1328,Z1328⟩,⟨Z2041,Z5621,Z2041,Z2041⟩,⟨Z2840,Z6552,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z520 12),(R Z4015 u72 72),Z7697,(R u12 Z520 12)⟩,⟨(R u84 Z1448 84),Z5208,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R Z2237 u108 108),Z5715,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2994,Z6804,Z2994,Z2994⟩⟩,⟨⟨(R Z907 u20 20),Z4414,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u80 Z1638 80),Z5303,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5814,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3209,Z6999,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3542,(R Z7259 u116 116),(R u1 Z90 1)⟩,⟨Z1167,(R Z4640 u103 103),Z1167,Z1167⟩,⟨Z1936,(R Z5543 u103 103),Z1936,Z1936⟩,⟨Z2731,Z6220,Z2731,Z2731⟩⟩,⟨⟨Z343,Z3767,(R Z7525 u116 116),Z343⟩,⟨Z1356,(R Z4835 u72 72),Z1356,Z1356⟩,⟨(R (R Z2079 u72 72) u103 103),Z5647,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u64 Z2857 64),(R Z6660 u116 116),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4042 u72 72),(R Z7754 u116 116),(R u12 Z568 12)⟩,⟨(R u93 Z1485 93),Z5235,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5734,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3029,Z6843,Z3029,Z3029⟩⟩,⟨⟨(R Z959 u20 20),Z4496,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1736,Z5438,Z1736,Z1736⟩,⟨(R u113 Z2507 113),Z5839,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3279 64),Z7054,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R Z7320 u88 88),(R u65 Z127 65)⟩,⟨Z1200,Z4696,Z1200,Z1200⟩,⟨Z1962,Z5567,Z1962,Z1962⟩,⟨Z2770,(R Z6401 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R Z374 u16 16),Z3847,(R Z7568 u88 88),(R Z374 u16 16)⟩,⟨Z1389,(R Z4856 u72 72),Z1389,Z1389⟩,⟨(R u44 Z2139 44),Z5669,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2927 113),Z6731,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4235,(R Z7834 u116 116),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 Z1527 93),Z5259,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2319 109),(R Z5763 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3056,Z6887,Z3056,Z3056⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z4530,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1788,Z5462,Z1788,Z1788⟩,⟨(R u49 Z2524 49),Z5866,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3339,Z7092,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3437,Z7143,(R u65 Z28 65)⟩,⟨Z1101,Z4567,Z1101,Z1101⟩,⟨(R u44 Z1829 44),Z5497,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2579 49),(R Z6056 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3651,(R Z7371 u116 116),(R u65 Z239 65)⟩,⟨(R u93 Z1286 93),(R Z4773 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2001,(R Z5600 u103 103),Z2001,Z2001⟩,⟨Z2797,(R Z6485 u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u78 Z492 78),(R Z3983 u72 72),(R Z7658 u88 88),(R u78 Z492 78)⟩,⟨Z1417,(R Z4886 u72 72),Z1417,Z1417⟩,⟨Z2203,Z5699,Z2203,Z2203⟩,⟨Z2978,Z6769,Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4358,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5288 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2363 109),Z5797,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R (R Z3104 u108 108) u116 116) u128 128),Z6950,(R (R (R Z3104 u108 108) u116 116) u128 128),(R (R (R Z3104 u108 108) u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3503,Z7207,(R u65 Z62 65)⟩,⟨(R Z1142 u88 88),Z4607,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5528,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2652 u20 20),Z6132,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z300,Z3708,(R Z7503 u88 88),Z300⟩,⟨Z1332,(R Z4815 u72 72),Z1332,Z1332⟩,⟨Z2048,(R Z5629 u103 103),Z2048,Z2048⟩,⟨(R u64 Z2845 64),Z6572,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z550,(R (R Z4020 u72 72) u103 103),Z7708,Z550⟩,⟨(R u84 Z1457 84),(R Z5214 u103 103),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2241,Z5720,Z2241,Z2241⟩,⟨Z2998,(R Z6819 u88 88),Z2998,Z2998⟩⟩,⟨⟨(R u84 Z922 84),(R Z4439 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5308,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,(R Z5821 u103 103),Z2435,Z2435⟩,⟨(R u64 (R u63 Z3266 63) 64),Z7007,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3547,(R Z7280 u116 116),(R u1 Z100 1)⟩,⟨Z1173,Z4655,Z1173,Z1173⟩,⟨Z1945,Z5548,Z1945,Z1945⟩,⟨Z2748,Z6252,Z2748,Z2748⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3793,Z7535,(R (R Z350 u72 72) u103 103)⟩,⟨Z1360,(R Z4843 u72 72),Z1360,Z1360⟩,⟨Z2083,(R Z5655 u103 103),Z2083,Z2083⟩,⟨Z2863,Z6680,Z2863,Z2863⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4202,Z7771,(R u44 (R u12 Z575 12) 44)⟩,⟨(R u93 Z1490 93),Z5242,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2301 45),Z5739,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3041,Z6851,Z3041,Z3041⟩⟩,⟨⟨(R u84 Z968 84),Z4504,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1752,Z5448,Z1752,Z1752⟩,⟨(R u113 Z2511 113),Z5845,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 Z3283 64),Z7060,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨Z141,Z3613,(R Z7334 u88 88),Z141⟩,⟨Z1209,Z4700,Z1209,Z1209⟩,⟨Z1967,Z5572,Z1967,Z1967⟩,⟨Z2774,Z6416,Z2774,Z2774⟩⟩,⟨⟨(R Z379 u16 16),Z3857,Z7597,(R Z379 u16 16)⟩,⟨Z1394,(R Z4863 u72 72),Z1394,Z1394⟩,⟨(R u44 Z2152 44),Z5675,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2939 113),Z6738,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z745 u16 16),Z4240,Z7846,(R Z745 u16 16)⟩,⟨(R u93 Z1531 93),Z5263,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2325 109),Z5769,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3061,Z6893,Z3061,Z3061⟩⟩,⟨⟨(R (R (R u84 Z1040 84) u88 88) u116 116),Z4535,(R (R (R u84 Z1040 84) u88 88) u116 116),(R (R (R u84 Z1040 84) u88 88) u116 116)⟩,⟨Z1801,Z5471,Z1801,Z1801⟩,⟨(R u49 Z2528 49),Z5968,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3357,(R Z7107 u88 88),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3384,(R Z7113 u88 88),(R u1 Z11 1)⟩,⟨(R u29 Z1056 29),Z4542,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1815,(R Z5482 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2553 113),Z5996,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3619,(R Z7341 u88 88),(R u84 Z177 84)⟩,⟨Z1217,Z4710,Z1217,Z1217⟩,⟨Z1973,Z5578,Z1973,Z1973⟩,⟨Z2779,Z6440,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z440 65),Z3874,(R Z7635 u88 88),(R u65 Z440 65)⟩,⟨Z1405,(R Z4872 u72 72),Z1405,Z1405⟩,⟨Z2172,(R Z5683 u103 103),Z2172,Z2172⟩,⟨Z2958,Z6746,Z2958,Z2958⟩⟩,⟨⟨(R u80 Z755 80),Z4247,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5273,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2332 45),Z5777,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3067,Z6909,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,Z7165,(R u65 Z34 65)⟩,⟨Z1116,Z4579,Z1116,Z1116⟩,⟨(R u44 Z1835 44),Z5504,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2591 49),(R Z6077 u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z263,Z3677,(R Z7384 u116 116),Z263⟩,⟨Z1304,(R Z4781 u72 72),Z1304,Z1304⟩,⟨Z2032,Z5606,Z2032,Z2032⟩,⟨Z2817,(R Z6512 u116 116),Z2817,Z2817⟩⟩,⟨⟨(R Z509 u76 76),(R Z4007 u72 72),(R (R Z7673 u88 88) u116 116),(R Z509 u76 76)⟩,⟨Z1426,(R Z4892 u72 72),Z1426,Z1426⟩,⟨Z2230,Z5708,Z2230,Z2230⟩,⟨Z2986,Z6775,Z2986,Z2986⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4384,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),Z5294,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5804,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R u64 Z3169 64),(R Z6973 u88 88),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3530,(R Z7235 u88 88),(R u65 Z67 65)⟩,⟨(R Z1147 u88 88),(R Z4623 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z1885 45),(R Z5534 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2700 49),Z6164,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z309,Z3733,(R Z7509 u88 88),Z309⟩,⟨Z1347,(R Z4823 u72 72),Z1347,Z1347⟩,⟨Z2055,Z5638,Z2055,Z2055⟩,⟨Z2850,Z6596,Z2850,Z2850⟩⟩,⟨⟨(R Z559 u76 76),(R Z4031 u72 72),Z7730,(R Z559 u76 76)⟩,⟨(R u29 Z1474 29),Z5219,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z5726 u103 103),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u63 Z3011 63),(R Z6826 u88 88),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z927,Z4454,Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5424,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z5828 u103 103),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u64 (R u63 Z3271 63) 64),Z7029,(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩⟩,⟨⟨⟨Z113,Z3568,(R Z7308 u88 88),Z113⟩,⟨Z1192,Z4667,Z1192,Z1192⟩,⟨Z1950,Z5556,Z1950,Z1950⟩,⟨Z2756,Z6276,Z2756,Z2756⟩⟩,⟨⟨Z359,Z3800,Z7543,Z359⟩,⟨Z1380,(R Z4849 u72 72),Z1380,Z1380⟩,⟨(R u109 Z2116 109),Z5661,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2890 u88 88) u128 128),Z6714,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4219,Z7789,(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5248,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2310 45),Z5745,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3049,Z6861,Z3049,Z3049⟩⟩,⟨⟨Z980,Z4516,Z980,Z980⟩,⟨Z1760,Z5455,Z1760,Z1760⟩,⟨(R u113 Z2516 113),Z5854,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3320,(R Z7083 u88 88),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,(R Z7122 u116 116),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),Z4547,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1821,Z5489,Z1821,Z1821⟩,⟨(R u113 Z2557 113),Z6016,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3635,(R Z7347 u116 116),(R u1 Z195 1)⟩,⟨(R Z1226 u20 20),Z4721,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z1983,Z5584,Z1983,Z1983⟩,⟨Z2783,(R Z6456 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z452 65),Z3878,(R Z7640 u88 88),(R u65 Z452 65)⟩,⟨Z1409,(R (R Z4878 u72 72) u103 103),Z1409,Z1409⟩,⟨(R Z2183 u108 108),Z5689,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2965,Z6756,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z759 80),Z4332,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1556 29),Z5279,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2356 109),Z5784,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z6923,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,Z7180,(R u1 Z38 1)⟩,⟨Z1120,(R Z4591 u103 103),Z1120,Z1120⟩,⟨Z1845,Z5517,Z1845,Z1845⟩,⟨(R u113 Z2615 113),Z6092,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3683,Z7491,(R u78 Z282 78)⟩,⟨Z1321,(R Z4803 u72 72),Z1321,Z1321⟩,⟨Z2037,Z5618,Z2037,Z2037⟩,⟨(R (R Z2837 u103 103) u127 127),Z6528,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z516 12),(R Z4012 u72 72),(R Z7680 u88 88),(R u12 Z516 12)⟩,⟨Z1443,(R Z4898 u72 72),Z1443,Z1443⟩,⟨Z2234,Z5712,Z2234,Z2234⟩,⟨Z2990,Z6798,Z2990,Z2990⟩⟩,⟨⟨Z901,Z4404,Z901,Z901⟩,⟨(R u64 Z1615 64),Z5299,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u45 Z2395 45),Z5809,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3206 u128 128),Z6990,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,Z7254,(R u65 Z71 65)⟩,⟨Z1154,(R Z4635 u103 103),Z1154,Z1154⟩,⟨(R u109 Z1917 109),Z5538,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2719 113),Z6196,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z323,Z3756,(R Z7516 u116 116),Z323⟩,⟨Z1353,(R Z4832 u72 72),Z1353,Z1353⟩,⟨Z2070,Z5643,Z2070,Z2070⟩,⟨(R u64 Z2854 64),Z6620,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4036 u72 72),Z7739,(R Z563 u76 76)⟩,⟨(R u29 Z1480 29),Z5231,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z5730 u103 103),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R u63 Z3018 63),Z6839,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z954,Z4470,Z954,Z954⟩,⟨Z1729,Z5428,Z1729,Z1729⟩,⟨(R u49 Z2496 49),(R Z5833 u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u64 Z3276 64),Z7042,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,(R Z7314 u116 116),(R u65 Z118 65)⟩,⟨(R Z1197 u88 88),Z4687,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1956,(R Z5562 u103 103),Z1956,Z1956⟩,⟨Z2764,(R Z6356 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z366,Z3829,(R Z7555 u116 116),Z366⟩,⟨Z1384,(R Z4853 u72 72),Z1384,Z1384⟩,⟨Z2133,Z5666,Z2133,Z2133⟩,⟨(R u49 Z2895 49),Z6723,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4231,Z7808,(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1505 29),Z5255,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),Z5756,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3053 64),Z6875,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4523 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1765,Z5459,Z1765,Z1765⟩,⟨(R u113 Z2521 113),Z5860,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3333,Z7087,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3405,Z7137,(R u65 Z25 65)⟩,⟨Z1095,Z4556,Z1095,Z1095⟩,⟨(R u44 Z1826 44),Z5494,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2576 49),Z6045,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3645,Z7362,(R u65 Z227 65)⟩,⟨(R u29 Z1260 29),(R Z4769 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1998,Z5595,Z1998,Z1998⟩,⟨Z2787,(R Z6476 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z473 12),Z3883,(R Z7652 u88 88),(R u12 Z473 12)⟩,⟨Z1413,(R Z4883 u72 72),Z1413,Z1413⟩,⟨(R u44 Z2197 44),Z5695,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2973,Z6766,Z2973,Z2973⟩⟩,⟨⟨(R u80 Z813 80),Z4351,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5283,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2360 109),(R Z5792 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3100 u116 116) u128 128),Z6930,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,Z7202,(R u1 Z43 1)⟩,⟨Z1139,Z4603,Z1139,Z1139⟩,⟨(R (R Z1865 u108 108) u116 116),Z5522,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2649,(R Z6121 u88 88),Z2649,Z2649⟩⟩,⟨⟨Z292,Z3691,Z7497,Z292⟩,⟨Z1329,(R Z4809 u72 72),Z1329,Z1329⟩,⟨Z2043,(R Z5626 u103 103),Z2043,Z2043⟩,⟨Z2841,Z6556,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z522 12),(R Z4016 u72 72),(R Z7699 u116 116),(R u12 Z522 12)⟩,⟨(R u84 Z1450 84),Z5209,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2238 u108 108),(R Z5717 u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2995,Z6813,Z2995,Z2995⟩⟩,⟨⟨Z908,Z4416,Z908,Z908⟩,⟨(R u80 Z1644 80),Z5304,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2409 109),(R Z5817 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z7001,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3543,Z7262,(R u1 Z91 1)⟩,⟨Z1169,(R Z4643 u103 103),Z1169,Z1169⟩,⟨Z1937,Z5544,Z1937,Z1937⟩,⟨Z2734,Z6228,Z2734,Z2734⟩⟩,⟨⟨(R Z347 u72 72),Z3771,Z7531,(R Z347 u72 72)⟩,⟨Z1357,(R Z4836 u72 72),Z1357,Z1357⟩,⟨(R (R Z2080 u72 72) u103 103),Z5648,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u64 Z2858 64),(R Z6664 u116 116),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4043 u72 72),(R Z7757 u116 116),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1486 93),Z5236,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 Z2263 44),Z5735,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3033,Z6846,Z3033,Z3033⟩⟩,⟨⟨(R Z960 u20 20),Z4498,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1749,Z5439,Z1749,Z1749⟩,⟨(R u113 Z2508 113),Z5840,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 Z3280 64),(R Z7056 u88 88),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3593,Z7322,(R u65 Z128 65)⟩,⟨Z1203,Z4697,Z1203,Z1203⟩,⟨Z1963,Z5568,Z1963,Z1963⟩,⟨Z2771,(R Z6404 u88 88),Z2771,Z2771⟩⟩,⟨⟨(R Z375 u16 16),Z3850,(R (R Z7572 u88 88) u116 116),(R Z375 u16 16)⟩,⟨Z1390,(R Z4857 u72 72),Z1390,Z1390⟩,⟨(R u44 Z2148 44),Z5670,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u113 Z2928 113),Z6732,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4236,(R Z7835 u116 116),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u93 Z1528 93),(R Z5260 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2320 109),(R Z5764 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3057 64),(R Z6889 u88 88),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R (R (R u84 Z1037 84) u88 88) u116 116),Z4531,(R (R (R u84 Z1037 84) u88 88) u116 116),(R (R (R u84 Z1037 84) u88 88) u116 116)⟩,⟨Z1789,Z5468,Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z5869,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3343,Z7093,Z3343,Z3343⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3460,Z7148,(R u65 Z29 65)⟩,⟨Z1107,Z4572,Z1107,Z1107⟩,⟨Z1830,Z5499,Z1830,Z1830⟩,⟨(R u49 Z2587 49),Z6060,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3671,Z7373,(R Z244 u77 77)⟩,⟨(R u93 Z1287 93),(R Z4775 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2002,Z5601,Z2002,Z2002⟩,⟨(R u63 Z2801 63),(R Z6488 u88 88),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z495,(R Z3990 u72 72),(R (R Z7661 u88 88) u116 116),Z495⟩,⟨(R u12 Z1419 12),(R Z4887 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2205,Z5700,Z2205,Z2205⟩,⟨Z2979,Z6770,Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4360,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5289 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5798,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6951,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R Z7209 u116 116),(R u65 Z63 65)⟩,⟨(R Z1143 u88 88),Z4608,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5529,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2653 u20 20),Z6136,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z303,Z3710,(R Z7504 u88 88),Z303⟩,⟨Z1337,(R Z4819 u72 72),Z1337,Z1337⟩,⟨Z2049,(R Z5630 u103 103),Z2049,Z2049⟩,⟨Z2846,(R Z6580 u116 116),Z2846,Z2846⟩⟩,⟨⟨Z551,(R Z4022 u72 72),Z7710,Z551⟩,⟨(R Z1462 u76 76),Z5215,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5721,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2999,(R Z6820 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u84 Z923 84),Z4442,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5310,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u44 Z2446 44),(R Z5823 u103 103),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z7011,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3550,(R Z7281 u116 116),(R u1 Z101 1)⟩,⟨Z1174,Z4656,Z1174,Z1174⟩,⟨Z1946,Z5549,Z1946,Z1946⟩,⟨Z2749,Z6256,Z2749,Z2749⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3794,Z7537,(R (R Z351 u72 72) u103 103)⟩,⟨Z1362,(R Z4844 u72 72),Z1362,Z1362⟩,⟨(R u45 Z2084 45),Z5657,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2869,Z6692,Z2869,Z2869⟩⟩,⟨⟨(R u12 Z579 12),Z4203,Z7773,(R u12 Z579 12)⟩,⟨(R u93 Z1492 93),Z5243,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2303 45),Z5740,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3045,Z6854,Z3045,Z3045⟩⟩,⟨⟨(R u84 Z969 84),Z4506,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1753,Z5449,Z1753,Z1753⟩,⟨(R u113 Z2512 113),Z5847,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 Z3284 64),(R Z7062 u116 116),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3614,(R Z7335 u88 88),(R u12 Z146 12)⟩,⟨Z1210,Z4701,Z1210,Z1210⟩,⟨Z1968,Z5573,Z1968,Z1968⟩,⟨Z2775,Z6420,Z2775,Z2775⟩⟩,⟨⟨Z406,Z3861,(R Z7618 u116 116),Z406⟩,⟨Z1396,(R Z4864 u72 72),Z1396,Z1396⟩,⟨Z2156,Z5676,Z2156,Z2156⟩,⟨Z2942,Z6739,Z2942,Z2942⟩⟩,⟨⟨(R Z746 u16 16),Z4242,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5264,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5770,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u44 Z3062 44),(R Z6895 u116 116),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R (R (R u84 Z1041 84) u88 88) u116 116),Z4536,(R (R (R u84 Z1041 84) u88 88) u116 116),(R (R (R u84 Z1041 84) u88 88) u116 116)⟩,⟨Z1811,Z5474,Z1811,Z1811⟩,⟨(R u49 Z2529 49),Z5980,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3359,(R Z7108 u88 88),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3385,(R Z7114 u88 88),(R u1 Z18 1)⟩,⟨(R u29 Z1057 29),Z4543,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1817 u103 103),(R Z5483 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2554 113),Z6000,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3620,Z7343,(R u84 Z183 84)⟩,⟨Z1221,Z4711,Z1221,Z1221⟩,⟨Z1974,Z5579,Z1974,Z1974⟩,⟨Z2780,Z6444,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z441 65),Z3875,(R (R Z7637 u88 88) u116 116),(R u65 Z441 65)⟩,⟨Z1406,(R Z4873 u72 72),Z1406,Z1406⟩,⟨Z2179,(R Z5684 u103 103),Z2179,Z2179⟩,⟨Z2959,Z6748,Z2959,Z2959⟩⟩,⟨⟨(R u80 Z756 80),Z4248,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1553,Z5274,Z1553,Z1553⟩,⟨(R u45 Z2334 45),Z5780,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u44 Z3068 44),Z6918,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩⟩,⟨⟨⟨Z35,Z3467,(R Z7176 u88 88),Z35⟩,⟨Z1117,Z4580,Z1117,Z1117⟩,⟨(R u44 Z1836 44),Z5506,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2612 113),(R Z6080 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3679,(R Z7386 u116 116),(R Z268 u14 14)⟩,⟨Z1307,(R Z4782 u72 72),Z1307,Z1307⟩,⟨Z2033,Z5612,Z2033,Z2033⟩,⟨Z2820,Z6516,Z2820,Z2820⟩⟩,⟨⟨Z512,(R Z4008 u72 72),(R (R Z7674 u88 88) u116 116),Z512⟩,⟨(R u12 Z1429 12),(R Z4894 u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2231,(R Z5709 u103 103),Z2231,Z2231⟩,⟨Z2987,Z6776,Z2987,Z2987⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4390 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),Z5295,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2386 45),Z5805,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3183 u61 61),(R Z6974 u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,Z7244,(R u65 Z68 65)⟩,⟨Z1148,(R Z4627 u103 103),Z1148,Z1148⟩,⟨(R u45 Z1886 45),Z5535,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2708 113),Z6172,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z310,Z3735,(R Z7510 u88 88),Z310⟩,⟨Z1348,(R Z4824 u72 72),Z1348,Z1348⟩,⟨Z2056,Z5639,Z2056,Z2056⟩,⟨(R u64 Z2851 64),(R Z6608 u116 116),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4032 u72 72),Z7733,(R Z560 u76 76)⟩,⟨(R u29 Z1475 29),Z5224,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z5727 u103 103),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u63 Z3012 63),Z6831,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z934,Z4456,Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5425,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),(R Z5829 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z7037,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3569,Z7309,(R u65 Z115 65)⟩,⟨Z1193,Z4679,Z1193,Z1193⟩,⟨Z1951,Z5557,Z1951,Z1951⟩,⟨Z2757,Z6280,Z2757,Z2757⟩⟩,⟨⟨Z360,Z3813,Z7544,Z360⟩,⟨Z1381,(R Z4850 u72 72),Z1381,Z1381⟩,⟨(R u109 Z2121 109),Z5663,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R Z2891 u88 88) u116 116) u128 128),Z6715,(R (R (R Z2891 u88 88) u116 116) u128 128),(R (R (R Z2891 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4223 u103 103),(R Z7803 u116 116),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,(R Z5250 u103 103),Z1500,Z1500⟩,⟨(R (R u45 Z2312 45) u61 61),Z5747,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R Z3050 u127 127),(R Z6869 u116 116),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z981,Z4518,Z981,Z981⟩,⟨Z1761,(R Z5456 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2517 113),Z5855,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3325,Z7084,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3397,Z7123,(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),Z4548,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1822,Z5490,Z1822,Z1822⟩,⟨(R u113 Z2558 113),Z6020,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3639,Z7348,(R u1 Z213 1)⟩,⟨(R Z1227 u20 20),Z4722,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z1984,Z5587,Z1984,Z1984⟩,⟨Z2784,(R Z6460 u88 88),Z2784,Z2784⟩⟩,⟨⟨(R Z455 u77 77),Z3880,(R Z7641 u88 88),(R Z455 u77 77)⟩,⟨Z1410,(R (R Z4879 u72 72) u103 103),Z1410,Z1410⟩,⟨(R Z2184 u108 108),Z5690,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2966,Z6759,Z2966,Z2966⟩⟩,⟨⟨(R Z776 u77 77),Z4336,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5280,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2357 109),Z5786,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u44 Z3072 44),Z6924,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3493,(R Z7182 u116 116),(R u1 Z39 1)⟩,⟨Z1121,Z4595,Z1121,Z1121⟩,⟨Z1848,Z5518,Z1848,Z1848⟩,⟨(R u113 Z2616 113),Z6096,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z283,Z3684,Z7492,Z283⟩,⟨Z1322,(R Z4806 u72 72),Z1322,Z1322⟩,⟨Z2039,Z5619,Z2039,Z2039⟩,⟨(R (R Z2838 u103 103) u127 127),Z6536,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4013 u72 72),Z7689,(R u12 Z518 12)⟩,⟨(R u84 Z1444 84),(R Z4899 u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2235,Z5713,Z2235,Z2235⟩,⟨Z2991,Z6801,Z2991,Z2991⟩⟩,⟨⟨(R Z905 u20 20),Z4408,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u64 Z1624 64),Z5300,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z5811,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R Z3207 u128 128),Z6992,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3538,Z7255,Z88⟩,⟨Z1155,(R Z4638 u103 103),Z1155,Z1155⟩,⟨(R Z1920 u103 103),Z5539,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2720 113),Z6200,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z325,Z3763,Z7522,Z325⟩,⟨Z1354,(R Z4833 u72 72),Z1354,Z1354⟩,⟨Z2073,Z5644,Z2073,Z2073⟩,⟨(R u64 Z2855 64),Z6624,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z564,(R Z4038 u72 72),(R Z7742 u116 116),Z564⟩,⟨(R (R u29 Z1483 29) u61 61),Z5232,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5732,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3023,Z6840,Z3023,Z3023⟩⟩,⟨⟨(R Z957 u20 20),Z4474,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1733,Z5429,Z1733,Z1733⟩,⟨(R u49 Z2505 49),(R Z5835 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3277 64),Z7045,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3578,Z7317,(R u65 Z125 65)⟩,⟨(R Z1198 u88 88),Z4694,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1957,(R Z5563 u103 103),Z1957,Z1957⟩,⟨Z2768,Z6372,Z2768,Z2768⟩⟩,⟨⟨Z369,Z3830,Z7559,Z369⟩,⟨Z1385,(R Z4854 u72 72),Z1385,Z1385⟩,⟨Z2136,Z5667,Z2136,Z2136⟩,⟨(R Z2916 u61 61),Z6728,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4233,Z7810,(R u80 (R u78 Z709 78) 80)⟩,⟨(R u29 Z1507 29),Z5256,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2316 109),Z5758,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3054,Z6876,Z3054,Z3054⟩⟩,⟨⟨(R u84 Z1023 84),Z4526,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1770,Z5460,Z1770,Z1770⟩,⟨Z2522,Z5863,Z2522,Z2522⟩,⟨Z3335,(R Z7089 u116 116),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3432,(R Z7139 u116 116),(R u65 Z26 65)⟩,⟨Z1096,(R Z4559 u103 103),Z1096,Z1096⟩,⟨(R u44 Z1827 44),Z5495,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2577 49),Z6048,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3647,(R Z7364 u116 116),(R u65 Z232 65)⟩,⟨(R u29 Z1267 29),(R Z4770 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1999,Z5598,Z1999,Z1999⟩,⟨(R u63 Z2795 63),(R Z6480 u88 88),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u12 Z475 12),Z3884,(R (R Z7654 u88 88) u116 116),(R u12 Z475 12)⟩,⟨Z1414,(R Z4884 u72 72),Z1414,Z1414⟩,⟨(R u44 Z2198 44),Z5696,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2975,(R Z6767 u88 88),Z2975,Z2975⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4352,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u29 Z1567 29),(R Z5286 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2361 109),(R Z5793 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3102 u108 108) u116 116),Z6946,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,(R Z7203 u88 88),(R u1 Z44 1)⟩,⟨Z1140,Z4604,Z1140,Z1140⟩,⟨(R Z1866 u108 108),Z5526,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2650 u20 20),(R Z6124 u88 88),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u78 Z293 78),Z3694,(R Z7501 u88 88),(R u78 Z293 78)⟩,⟨Z1330,(R Z4810 u72 72),Z1330,Z1330⟩,⟨Z2045,(R Z5627 u103 103),Z2045,Z2045⟩,⟨(R u64 Z2842 64),Z6560,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z528,(R (R Z4018 u72 72) u103 103),Z7703,Z528⟩,⟨Z1452,Z5211,Z1452,Z1452⟩,⟨(R Z2239 u108 108),Z5718,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2996,Z6816,Z2996,Z2996⟩⟩,⟨⟨(R u84 Z920 84),Z4426,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5305,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u109 Z2412 109),(R Z5819 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7003 u116 116),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3545,Z7268,(R u1 Z92 1)⟩,⟨Z1170,(R Z4644 u103 103),Z1170,Z1170⟩,⟨Z1940,Z5546,Z1940,Z1940⟩,⟨Z2742,Z6244,Z2742,Z2742⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3773,(R Z7533 u116 116),(R (R Z348 u72 72) u103 103)⟩,⟨Z1358,(R Z4838 u72 72),Z1358,Z1358⟩,⟨(R (R Z2081 u72 72) u103 103),Z5650,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2859,(R Z6668 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u12 Z573 12),(R Z4044 u72 72),Z7761,(R u12 Z573 12)⟩,⟨(R u93 Z1488 93),Z5240,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2297 45),Z5736,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3034,Z6848,Z3034,Z3034⟩⟩,⟨⟨Z962,Z4500,Z962,Z962⟩,⟨Z1750,Z5441,Z1750,Z1750⟩,⟨(R u113 Z2509 113),Z5843,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 Z3281 64),Z7057,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3594,Z7324,(R u65 Z129 65)⟩,⟨Z1204,Z4698,Z1204,Z1204⟩,⟨Z1964,Z5569,Z1964,Z1964⟩,⟨Z2772,Z6408,Z2772,Z2772⟩⟩,⟨⟨(R Z377 u16 16),Z3854,Z7580,(R Z377 u16 16)⟩,⟨Z1392,(R (R Z4860 u72 72) u103 103),Z1392,Z1392⟩,⟨(R u44 Z2150 44),Z5673,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2933 113),(R Z6736 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4238,(R Z7840 u116 116),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5261,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2322 109),(R Z5765 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z6891,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R (R (R u84 Z1038 84) u88 88) u116 116),Z4533,(R (R (R u84 Z1038 84) u88 88) u116 116),(R (R (R u84 Z1038 84) u88 88) u116 116)⟩,⟨Z1799,Z5469,Z1799,Z1799⟩,⟨(R u49 Z2526 49),Z5956,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3351,(R Z7095 u88 88),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3462,Z7150,(R u65 Z30 65)⟩,⟨Z1108,Z4574,Z1108,Z1108⟩,⟨(R u44 Z1832 44),Z5500,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2588 49),Z6064,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,Z3672,Z7374,Z247⟩,⟨(R u93 Z1292 93),(R Z4778 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2003,Z5603,Z2003,Z2003⟩,⟨(R u63 Z2802 63),Z6496,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u78 Z502 78),(R Z3994 u72 72),(R Z7662 u88 88),(R u78 Z502 78)⟩,⟨Z1420,(R Z4889 u72 72),Z1420,Z1420⟩,⟨Z2209,Z5702,Z2209,Z2209⟩,⟨Z2983,Z6771,Z2983,Z2983⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4378,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5290 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5799,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6953 u116 116),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,(R Z7227 u88 88),(R u65 Z64 65)⟩,⟨(R Z1144 u88 88),Z4610,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5530,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2654 u20 20),(R Z6148 u116 116),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z304,Z3719,(R (R Z7506 u88 88) u116 116),Z304⟩,⟨Z1341,(R Z4820 u72 72),Z1341,Z1341⟩,⟨Z2050,Z5633,Z2050,Z2050⟩,⟨Z2847,Z6584,Z2847,Z2847⟩⟩,⟨⟨Z555,(R Z4023 u72 72),(R Z7720 u116 116),Z555⟩,⟨(R u29 Z1469 29),Z5216,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 Z2247 44),Z5722,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u63 Z3005 63),(R Z6821 u88 88),(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u84 Z924 84),Z4446,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5420,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u64 (R u44 Z2452 44) 64),(R Z5824 u103 103),(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z7012,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3563,Z7285,(R u1 Z102 1)⟩,⟨Z1186,Z4658,Z1186,Z1186⟩,⟨Z1947,(R Z5551 u103 103),Z1947,Z1947⟩,⟨Z2751,Z6260,Z2751,Z2751⟩⟩,⟨⟨Z354,Z3795,(R Z7540 u116 116),Z354⟩,⟨Z1368,(R Z4845 u72 72),Z1368,Z1368⟩,⟨(R u45 Z2096 45),Z5658,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R Z2887 u116 116) u128 128),Z6696,(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4210,Z7774,(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1493 93),Z5244,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2305 45),Z5741,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3046 u127 127),(R Z6857 u116 116),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u84 Z970 84),Z4513,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1754,Z5450,Z1754,Z1754⟩,⟨(R u113 Z2513 113),Z5848,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3317,Z7064,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3615,(R (R Z7337 u88 88) u116 116),(R u12 Z152 12)⟩,⟨Z1211,Z4702,Z1211,Z1211⟩,⟨Z1969,Z5574,Z1969,Z1969⟩,⟨Z2776,(R Z6428 u116 116),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z415 1),Z3866,Z7625,(R u1 Z415 1)⟩,⟨Z1400,(R Z4865 u72 72),Z1400,Z1400⟩,⟨Z2161,Z5677,Z2161,Z2161⟩,⟨Z2946,Z6740,Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),Z4243,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1533 93),Z5265,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2329,Z5771,Z2329,Z2329⟩,⟨(R u64 Z3063 64),Z6899,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z1042,Z4538,Z1042,Z1042⟩,⟨(R Z1812 u103 103),Z5476,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2530 49),(R Z5984 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3373,(R Z7109 u88 88),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3392,(R Z7116 u88 88),(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),Z4544,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,(R Z5485 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2555 113),(R Z6008 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3632,Z7344,(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1223 u20 20),Z4712,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1975,Z5581,Z1975,Z1975⟩,⟨Z2781,(R Z6449 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z446 65),Z3876,(R Z7638 u88 88),(R u65 Z446 65)⟩,⟨Z1407,(R Z4874 u72 72),Z1407,Z1407⟩,⟨Z2180,(R Z5685 u103 103),Z2180,Z2180⟩,⟨Z2962,(R Z6752 u88 88),Z2962,Z2962⟩⟩,⟨⟨(R u80 Z757 80),Z4314,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1554 29),Z5275,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2335 45),Z5781,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 (R u44 Z3069 44) 64),(R Z6920 u88 88),(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3488,Z7177,(R u1 Z36 1)⟩,⟨Z1118,Z4584,Z1118,Z1118⟩,⟨Z1837,Z5510,Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z6084,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3680,Z7390,(R Z269 u14 14)⟩,⟨Z1315,(R Z4799 u72 72),Z1315,Z1315⟩,⟨Z2034,Z5613,Z2034,Z2034⟩,⟨(R (R Z2834 u103 103) u127 127),Z6520,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4010 u72 72),(R (R Z7676 u88 88) u116 116),(R u12 Z513 12)⟩,⟨(R u12 Z1432 12),(R Z4895 u72 72),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2232,Z5710,Z2232,Z2232⟩,⟨Z2988,Z6777,Z2988,Z2988⟩⟩,⟨⟨Z883,Z4402,Z883,Z883⟩,⟨(R Z1604 u127 127),Z5296,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u45 Z2393 45),Z5807,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3202,(R Z6980 u88 88),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3533,Z7248,(R u65 Z69 65)⟩,⟨Z1149,(R Z4631 u103 103),Z1149,Z1149⟩,⟨(R u109 Z1905 109),Z5536,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),Z6184,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z320,Z3738,Z7513,Z320⟩,⟨Z1349,(R Z4827 u72 72),Z1349,Z1349⟩,⟨Z2067,Z5640,Z2067,Z2067⟩,⟨Z2852,Z6612,Z2852,Z2852⟩⟩,⟨⟨(R Z561 u76 76),(R Z4034 u72 72),(R Z7735 u116 116),(R Z561 u76 76)⟩,⟨(R u29 Z1477 29),Z5229,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2256 44),(R Z5728 u103 103),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u63 Z3016 63),Z6835,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z936,Z4460,Z936,Z936⟩,⟨Z1712,Z5426,Z1712,Z1712⟩,⟨(R u49 Z2492 49),(R Z5830 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z7039,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,Z7311,(R u65 Z116 65)⟩,⟨(R Z1195 u88 88),Z4683,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1953,(R Z5560 u103 103),Z1953,Z1953⟩,⟨Z2762,Z6284,Z2762,Z2762⟩⟩,⟨⟨Z363,Z3816,(R Z7553 u116 116),Z363⟩,⟨Z1382,(R (R Z4851 u72 72) u103 103),Z1382,Z1382⟩,⟨(R u109 Z2122 109),(R Z5664 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z2892 u88 88) u116 116) u128 128),(R Z6719 u88 88),(R (R (R Z2892 u88 88) u116 116) u128 128),(R (R (R Z2892 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4226,(R Z7804 u116 116),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1501 29),Z5253,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),Z5748,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3051 u127 127),(R Z6870 u116 116),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z988,Z4519,Z988,Z988⟩,⟨Z1762,Z5457,Z1762,Z1762⟩,⟨(R u113 Z2518 113),Z5857,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3327,Z7085,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3399,Z7128,(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),Z4554,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1823 44),Z5491,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2574 u116 116),Z6024,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u65 Z221 65),Z3642,Z7351,(R u65 Z221 65)⟩,⟨Z1254,Z4723,Z1254,Z1254⟩,⟨Z1987,Z5593,Z1987,Z1987⟩,⟨Z2785,(R Z6464 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z459,Z3881,(R Z7643 u88 88),Z459⟩,⟨Z1411,(R (R Z4880 u72 72) u103 103),Z1411,Z1411⟩,⟨(R Z2185 u108 108),Z5693,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2968,Z6760,Z2968,Z2968⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4346,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u29 Z1564 29),Z5281,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2358 109),(R Z5790 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3082,(R Z6926 u116 116),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,Z7183,(R u1 Z41 1)⟩,⟨Z1128,Z4599,Z1128,Z1128⟩,⟨Z1851,Z5519,Z1851,Z1851⟩,⟨(R u113 Z2617 113),Z6108,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3688,Z7493,(R u78 Z290 78)⟩,⟨Z1327,(R Z4807 u72 72),Z1327,Z1327⟩,⟨Z2040,Z5620,Z2040,Z2040⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6548 u116 116),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4014 u72 72),Z7695,(R u12 Z519 12)⟩,⟨Z1446,(R Z4901 u72 72),Z1446,Z1446⟩,⟨(R Z2236 u108 108),Z5714,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2993,Z6803,Z2993,Z2993⟩⟩,⟨⟨(R Z906 u20 20),Z4412,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1627 u16 16),Z5301,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2397 45),Z5812,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3208 u128 128),(R Z6995 u116 116),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,Z7257,(R u1 Z89 1)⟩,⟨Z1158,(R Z4639 u103 103),Z1158,Z1158⟩,⟨Z1924,Z5540,Z1924,Z1924⟩,⟨(R u113 Z2726 113),(R Z6212 u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z340,Z3765,Z7523,Z340⟩,⟨Z1355,(R Z4834 u72 72),Z1355,Z1355⟩,⟨(R (R Z2078 u72 72) u103 103),Z5645,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2856,(R Z6656 u116 116),Z2856,Z2856⟩⟩,⟨⟨(R u12 Z567 12),(R Z4039 u72 72),Z7743,(R u12 Z567 12)⟩,⟨(R u93 Z1484 93),Z5233,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z5733,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3028,(R Z6842 u116 116),Z3028,Z3028⟩⟩,⟨⟨(R Z958 u20 20),(R Z4482 u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1735,Z5437,Z1735,Z1735⟩,⟨(R u113 Z2506 113),Z5838,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3278 64),Z7050,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,Z7318,(R u65 Z126 65)⟩,⟨(R Z1199 u88 88),Z4695,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1960,(R Z5564 u103 103),Z1960,Z1960⟩,⟨Z2769,Z6384,Z2769,Z2769⟩⟩,⟨⟨Z372,Z3833,(R Z7567 u88 88),Z372⟩,⟨Z1386,(R Z4855 u72 72),Z1386,Z1386⟩,⟨(R u44 Z2138 44),Z5668,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2921 113),Z6729,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4234,(R Z7833 u116 116),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1509 29),Z5258,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2318 109),Z5759,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u44 Z3055 44),Z6885,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u84 Z1029 84),Z4527,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1786,Z5461,Z1786,Z1786⟩,⟨(R u49 Z2523 49),Z5864,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3337,Z7091,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,Z7141,(R u65 Z27 65)⟩,⟨Z1098,Z4563,Z1098,Z1098⟩,⟨Z1828,Z5496,Z1828,Z1828⟩,⟨(R u49 Z2578 49),Z6052,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3649,Z7368,(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),(R Z4772 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2000,Z5599,Z2000,Z2000⟩,⟨(R u63 Z2796 63),(R Z6484 u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u78 Z491 78),Z3885,(R Z7655 u88 88),(R u78 Z491 78)⟩,⟨(R u12 Z1416 12),(R Z4885 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u44 Z2199 44),Z5698,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2976,Z6768,Z2976,Z2976⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4356,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5287 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5794 u103 103),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R (R Z3103 u108 108) u116 116) u128 128),(R Z6947 u88 88),(R (R (R Z3103 u108 108) u116 116) u128 128),(R (R (R Z3103 u108 108) u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3501,Z7206,(R u1 Z45 1)⟩,⟨Z1141,Z4606,Z1141,Z1141⟩,⟨(R Z1867 u116 116),Z5527,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2651 u20 20),Z6128,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z296 u72 72),Z3707,(R Z7502 u88 88),(R Z296 u72 72)⟩,⟨Z1331,(R Z4814 u72 72),Z1331,Z1331⟩,⟨Z2046,(R Z5628 u103 103),Z2046,Z2046⟩,⟨Z2844,Z6564,Z2844,Z2844⟩⟩,⟨⟨Z531,(R (R Z4019 u72 72) u103 103),(R Z7706 u116 116),Z531⟩,⟨(R u84 Z1454 84),Z5212,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R Z2240 u108 108),Z5719,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2997,(R Z6818 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u84 Z921 84),(R Z4438 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5307,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2421 109),(R Z5820 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z7006,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3546,(R Z7278 u116 116),(R u1 Z99 1)⟩,⟨Z1172,Z4651,Z1172,Z1172⟩,⟨Z1943,Z5547,Z1943,Z1943⟩,⟨Z2743,(R Z6248 u88 88),Z2743,Z2743⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3774,Z7534,(R (R Z349 u72 72) u103 103)⟩,⟨Z1359,(R Z4839 u72 72),Z1359,Z1359⟩,⟨(R Z2082 u72 72),Z5653,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u64 Z2860 64),Z6676,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4195,(R Z7770 u116 116),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1489 93),Z5241,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),Z5738,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3035,(R Z6850 u116 116),Z3035,Z3035⟩⟩,⟨⟨(R u84 Z967 84),Z4502,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1751,Z5444,Z1751,Z1751⟩,⟨(R u113 Z2510 113),Z5844,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 Z3282 64),Z7059,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,(R Z7332 u88 88),(R u65 Z130 65)⟩,⟨Z1205,Z4699,Z1205,Z1205⟩,⟨Z1966,Z5570,Z1966,Z1966⟩,⟨Z2773,Z6412,Z2773,Z2773⟩⟩,⟨⟨(R Z378 u16 16),Z3855,Z7595,(R Z378 u16 16)⟩,⟨Z1393,(R Z4862 u72 72),Z1393,Z1393⟩,⟨(R u44 Z2151 44),Z5674,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2934 113),Z6737,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z724,Z4239,Z7844,Z724⟩,⟨(R u93 Z1530 93),Z5262,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2323 109),(R Z5766 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u44 Z3060 44),Z6892,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R (R u84 Z1039 84) u116 116),Z4534,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1800,Z5470,Z1800,Z1800⟩,⟨(R u49 Z2527 49),Z5960,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3352,Z7099,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3463,(R Z7159 u116 116),(R u65 Z31 65)⟩,⟨Z1111,Z4575,Z1111,Z1111⟩,⟨(R u44 Z1833 44),Z5501,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2589 49),Z6068,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z251,Z3674,Z7375,Z251⟩,⟨(R u93 Z1293 93),(R Z4779 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,Z5604,Z2030,Z2030⟩,⟨(R u63 Z2804 63),Z6500,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u78 Z503 78),(R Z3998 u72 72),(R Z7663 u88 88),(R u78 Z503 78)⟩,⟨(R u12 Z1423 12),(R Z4890 u72 72),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2215,Z5703,Z2215,Z2215⟩,⟨Z2984,(R Z6773 u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4380,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),Z5292,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2382,Z5802,Z2382,Z2382⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6959 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3527,(R Z7229 u88 88),(R u65 Z65 65)⟩,⟨(R Z1145 u88 88),Z4611,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1871,Z5532,Z1871,Z1871⟩,⟨Z2681,Z6156,Z2681,Z2681⟩⟩,⟨⟨Z307,Z3726,(R Z7507 u88 88),Z307⟩,⟨Z1343,(R Z4821 u72 72),Z1343,Z1343⟩,⟨Z2051,Z5634,Z2051,Z2051⟩,⟨(R u64 Z2848 64),Z6588,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z556,(R Z4027 u72 72),(R Z7721 u116 116),Z556⟩,⟨(R u29 Z1470 29),Z5217,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5723,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u63 Z3006 63),(R (R Z6823 u88 88) u116 116),(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u84 Z925 84),Z4451,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5422,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2470 80),(R Z5825 u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 (R u63 Z3269 63) 64),Z7014,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,Z7290,(R u1 Z103 1)⟩,⟨Z1187,Z4659,Z1187,Z1187⟩,⟨Z1948,Z5552,Z1948,Z1948⟩,⟨Z2752,Z6264,Z2752,Z2752⟩⟩,⟨⟨Z356,Z3797,Z7541,Z356⟩,⟨Z1369,(R Z4846 u72 72),Z1369,Z1369⟩,⟨(R u109 Z2110 109),Z5659,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R (R Z2888 u88 88) u116 116) u128 128),Z6704,(R (R (R Z2888 u88 88) u116 116) u128 128),(R (R (R Z2888 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4211,(R Z7782 u116 116),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u93 Z1495 93),Z5245,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2306 45),Z5743,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3047 u127 127),Z6858,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u84 Z971 84),Z4514,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1755,Z5452,Z1755,Z1755⟩,⟨(R u113 Z2514 113),Z5850,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3318,Z7066,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3616,(R Z7338 u88 88),(R u12 Z159 12)⟩,⟨Z1215,Z4703,Z1215,Z1215⟩,⟨Z1971,Z5575,Z1971,Z1971⟩,⟨Z2777,Z6432,Z2777,Z2777⟩⟩,⟨⟨Z429,Z3868,(R Z7633 u88 88),Z429⟩,⟨Z1402,(R Z4866 u72 72),Z1402,Z1402⟩,⟨Z2170,(R Z5681 u103 103),Z2170,Z2170⟩,⟨Z2953,(R Z6742 u116 116),Z2953,Z2953⟩⟩,⟨⟨(R Z748 u16 16),Z4244,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5266,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2330 45),Z5772,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z6901,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨(R u29 Z1044 29),Z4539,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1813 u103 103),Z5478,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2531 49),Z5988,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3375,(R Z7110 u88 88),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38287 ok38287)
