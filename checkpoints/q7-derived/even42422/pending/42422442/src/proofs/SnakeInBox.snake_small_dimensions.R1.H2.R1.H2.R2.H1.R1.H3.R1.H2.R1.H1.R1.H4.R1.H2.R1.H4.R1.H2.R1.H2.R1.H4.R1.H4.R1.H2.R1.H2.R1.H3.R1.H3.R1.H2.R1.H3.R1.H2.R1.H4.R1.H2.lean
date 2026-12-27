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
private def s20981 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913530995081268) (lf 57349) (lf 57349)) (node (lf 64325255864371) (lf 8264961095818015064110) (lf 64325255864371) (lf 64325255864371)) (node (lf 117112149942421) (lf 5534662808028219293704) (lf 117112149942421) (lf 117112149942421)) (lf 8121147497)) (node (node (lf 11476770955) (lf 131952334995534) (lf 11476770955) (lf 11476770955)) (node (lf 16711688377) (lf 864791189248278582) (lf 16711688377) (lf 16711688377)) (node (lf 14832804045) (lf 8781478918390379118604) (lf 14832804045) (lf 14832804045)) (lf 3440913)) (node (node (lf 963870386419851410) (lf 1008911876090232848) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 117111747322053) (lf 9150503904843137646664) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798663) (lf 8781587009179482718228) (lf 7986798663) (lf 7986798663)) (lf 3539277)) (node (node (lf 8486322024707295297670) (lf 9150503881753393463326) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939107644646129676) (lf 9298276029010826690656) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856946281) (lf 9076734934150581715000) (lf 62129856946281) (lf 62129856946281)) (lf 117653516083216))) (node (node (node (lf 7158066364012550996100) (lf 105564055650368) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9002857885867424759956) (lf 9298077843139431333934) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164807) (lf 9076536749378697986056) (lf 135804116164807) (lf 135804116164807)) (lf 2072827)) (node (node (lf 918828891447050372) (lf 1135024764781297750) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466539) (lf 1008906378532208694) (lf 1466539) (lf 1466539)) (node (lf 15101321375) (lf 6789077437138304417806) (lf 15101321375) (lf 15101321375)) (lf 3309861)) (node (node (lf 221195) (lf 1008922871206674448) (lf 221195) (lf 221195)) (node (lf 127008023060679) (lf 9298276015816687157320) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449976939) (lf 9076680872263355498518) (lf 7449976939) (lf 7449976939)) (lf 3514795)) (node (node (lf 1417261) (lf 9298122870339612098590) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 1130538755527983112) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662547) (lf 9076861048134287851600) (lf 16443662547) (lf 16443662547)) (lf 864777994370547742))) (node (node (node (lf 13221666949) (lf 1135012670153392192) (lf 13221666949) (lf 13221666949)) (node (lf 105015777091735) (lf 9150666020136072118318) (lf 105015777091735) (lf 105015777091735)) (node (lf 991317) (lf 891787499989942280) (lf 991317) (lf 991317)) (lf 1024065)) (node (node (lf 1224988445433233416) (lf 1135043453861691459) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 2072765) (lf 8265042170506912530496) (lf 2072765) (lf 2072765)) (node (lf 1925351) (lf 7305658328797149446158) (lf 1925351) (lf 1925351)) (lf 3375413)) (node (node (lf 12819095695) (lf 9150359766565317345310) (lf 12819095695) (lf 12819095695)) (node (lf 57729796874309) (lf 9298276018015710412876) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127639725) (lf 828752498369429540) (lf 139104127639725) (lf 139104127639725)) (lf 3162487)) (node (node (lf 11142112669538808283150) (lf 864785691690139692) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62128917192783) (lf 1130512369127571492) (lf 62128917192783) (lf 62128917192783)) (lf 136905641205973) (lf 1134996726899245086))) (node (node (node (lf 13355786375) (lf 954875276826345539) (lf 13355786375) (lf 13355786375)) (node (lf 3825655861) (lf 8855355988668131672116) (lf 3825655861) (lf 3825655861)) (node (lf 1827019) (lf 6051198665889813790732) (lf 1827019) (lf 1827019)) (lf 3293443)) (node (node (lf 14295408787) (lf 1116988373152940048) (lf 14295408787) (lf 14295408787)) (node (lf 1581121) (lf 1135012667535769664) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 1107963581578412046) (lf 7852564549) (lf 7852564549)) (lf 3522881)) (node (node (lf 55528894341157) (lf 8855256897381701435422) (lf 55528894341157) (lf 55528894341157)) (node (lf 114362699792520) (lf 8855401042256591503444) (lf 114362699792520) (lf 114362699792520)) (node (lf 7584211023) (lf 8781587017975575740452) (lf 7584211023) (lf 7584211023)) (lf 3506559)) (node (node (lf 16174817453) (lf 8855392013067104190508) (lf 16174817453) (lf 16174817453)) (node (lf 1728595) (lf 1130534360702631992) (lf 1728595) (lf 1728595)) (lf 113038991888536552793096246) (lf 95668451000366)))) (node (node (node (node (lf 1204357) (lf 864791194952532022) (lf 1204357) (lf 1204357)) (node (lf 64324987297813) (lf 864786791201767470) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 9076437670186895654920) (lf 134704470204565) (lf 134704470204565)) (lf 991349)) (node (node (lf 13624500363) (lf 138549404860494) (lf 13624500363) (lf 13624500363)) (node (lf 516123) (lf 9150449851752004452406) (lf 516123) (lf 516123)) (node (lf 1810637) (lf 9076861010750892507148) (lf 1810637) (lf 1810637)) (lf 3522835)) (node (node (lf 3825393685) (lf 109956397858832) (lf 3825393685) (lf 3825393685)) (node (lf 117111478853765) (lf 1117002666804363336) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 6789140491931134230550) (lf 16040911047) (lf 16040911047)) (lf 3490127)) (node (node (lf 12416508041) (lf 1008893184392675358) (lf 12416508041) (lf 12416508041)) (node (lf 112713566560397) (lf 1130481580922486792) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194665) (lf 7674737355146901635140) (lf 7584194665) (lf 7584194665)) (lf 131948912074768))) (node (node (node (lf 4630585349) (lf 963875884313002048) (lf 4630585349) (lf 4630585349)) (node (lf 31339772796967) (lf 1080959575597367342) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 7231952413996934955016) (lf 135804116066455) (lf 135804116066455)) (lf 8389566573)) (node (node (lf 43433863553039) (lf 1080987063388209219) (lf 43433863553039) (lf 43433863553039)) (node (lf 4362575925) (lf 8855392018564662329398) (lf 4362575925) (lf 4362575925)) (node (lf 794705) (lf 8781325797102559870990) (lf 794705) (lf 794705)) (lf 3309863)) (node (node (lf 1548429) (lf 1080981565829988368) (lf 1548429) (lf 1548429)) (node (lf 8486466154191170060422) (lf 1135019264605536332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 9076734915458884042774) (lf 15906726059) (lf 15906726059)) (lf 3342691)) (node (node (lf 11068532865973856059404) (lf 9150666011339979096094) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100949364644900102929465414) (lf 1130533258372415502) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224480056519836713138) (lf 9076897092324469669996) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 86866653634590))) (node (node (node (lf 1543577607) (lf 109956397858883) (lf 1543577607) (lf 1543577607)) (node (lf 135801968418983) (lf 8855256909476329340980) (lf 135801968418983) (lf 135801968418983)) (node (lf 761931) (lf 1071931485487693832) (lf 761931) (lf 761931)) (lf 925793)) (node (node (lf 1225023080250834952) (lf 963857187447488528) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4362592287) (lf 918839882334961728) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 8707691943194918322190) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 15101075615) (lf 8264925058224903012382) (lf 15101075615) (lf 15101075615)) (node (lf 7047094345) (lf 1135023662652096590) (lf 7047094345) (lf 7047094345)) (node (lf 139104396091565) (lf 9076626836764408348708) (lf 139104396091565) (lf 139104396091565)) (lf 3449251)) (node (node (lf 11745419407) (lf 8855301941074556616748) (lf 11745419407) (lf 11745419407)) (node (lf 53331750395921) (lf 1130512369261789222) (lf 53331750395921) (lf 53331750395921)) (lf 9298276040563618513108) (lf 864785697394393132))) (node (node (node (lf 13355901063) (lf 1008918479804039244) (lf 13355901063) (lf 13355901063)) (node (lf 8120639543) (lf 1116991671688085556) (lf 8120639543) (lf 8120639543)) (node (lf 2056395) (lf 6125057699778824273932) (lf 2056395) (lf 2056395)) (lf 3514795)) (node (node (lf 1237015) (lf 1080962874132037648) (lf 1237015) (lf 1237015)) (node (lf 1581241) (lf 9150539929242110165056) (lf 1581241) (lf 1581241)) (node (lf 15906676933) (lf 7674521155976508391444) (lf 15906676933) (lf 15906676933)) (lf 3227973)) (node (node (lf 15369412773) (lf 7822284265248361283614) (lf 15369412773) (lf 15369412773)) (node (lf 7181295691) (lf 9298167936022699835476) (lf 7181295691) (lf 7181295691)) (node (lf 61030076637231) (lf 1107975676206317604) (lf 61030076637231) (lf 61030076637231)) (lf 105564055535632)) (node (node (lf 3691421747) (lf 9298122878036193493036) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 138001863475268) (lf 14430150867) (lf 14430150867)) (lf 136905775440055) (lf 1080971124630487086)))) (node (node (node (node (lf 1204359) (lf 1116992774085738550) (lf 1204359) (lf 1204359)) (node (lf 99517816152213) (lf 8855301942174068244526) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 9076464691784659927048) (lf 1761367) (lf 1761367)) (lf 8121032761)) (node (node (lf 24740152582149) (lf 1008922871206674499) (lf 24740152582149) (lf 24740152582149)) (node (lf 11584834534455200006170) (lf 7896107283534492270646) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510338079) (lf 6789068429939049660430) (lf 6510338079) (lf 6510338079)) (lf 3408159)) (node (node (lf 466967) (lf 1117002666804314128) (lf 466967) (lf 466967)) (node (lf 7822338331541218279556) (lf 9150539933640156676168) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 738672809240461334) (lf 15503777959) (lf 15503777959)) (lf 3424597)) (node (node (lf 101166211170440) (lf 7896161313535881281566) (lf 101166211170440) (lf 101166211170440)) (node (lf 130306155323533) (lf 1130504670667014152) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194349) (lf 1107993268392362052) (lf 16175194349) (lf 16175194349)) (lf 136352529055760))) (node (node (node (lf 4630683653) (lf 1008911876090257472) (lf 4630683653) (lf 4630683653)) (node (lf 65424633159703) (lf 8855392014166615818286) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108003719927611542) (lf 9002839845076273135624) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1139548161054572732)) (node (node (lf 86871016292486) (lf 1135030262339436640) (lf 86871016292486) (lf 86871016292486)) (node (lf 8389107757) (lf 9150593966940080570422) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 7231862345302922264590) (lf 843877) (lf 843877)) (lf 3440941)) (node (node (lf 10551816850382935736334) (lf 1117015860944044048) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 57729259987013) (lf 8855401037858544992332) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792478765) (lf 6789149506826970382372) (lf 68726792478765) (lf 68726792478765)) (lf 3342697)) (node (node (lf 15906218149) (lf 8264925065921484406828) (lf 15906218149) (lf 15906218149)) (node (lf 100949364644900102929432590) (lf 1130511268676403222) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104933028083) (lf 1008893184392585246))) (node (node (node (lf 2617368583) (lf 1080973872671359048) (lf 2617368583) (lf 2617368583)) (node (lf 7010591510958326464662) (lf 8265006135112823734324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 679963) (lf 6051171644292049518604) (lf 679963) (lf 679963)) (lf 8389533761)) (node (node (lf 12013707411) (lf 1134993975837704208) (lf 12013707411) (lf 12013707411)) (node (lf 4228243487) (lf 8855355995265201438784) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 891790798524825614) (lf 1990819) (lf 1990819)) (lf 3391803)) (node (node (lf 319523) (lf 7084360459103108497438) (lf 319523) (lf 319523)) (node (lf 114912455614661) (lf 1135024762163740750) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127393965) (lf 8781532974780047196196) (lf 139104127393965) (lf 139104127393965)) (lf 3416479)) (node (node (lf 1433773) (lf 8855337969871575646252) (lf 1433773) (lf 1433773)) (node (lf 123709085556937) (lf 1130512370469748792) (lf 123709085556937) (lf 123709085556937)) (lf 2023543) (lf 1008913530458210348))) (node (node (node (lf 4899086345) (lf 1117004868713644108) (lf 4899086345) (lf 4899086345)) (node (lf 8120705081) (lf 8265105214304626065460) (lf 8120705081) (lf 8120705081)) (node (lf 6510321741) (lf 7674584201973245181964) (lf 6510321741) (lf 6510321741)) (lf 3211529)) (node (node (lf 5838921751) (lf 1008906378532012048) (lf 5838921751) (lf 5838921751)) (node (lf 680003) (lf 9150548936441364922432) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 7231862348601457147924) (lf 15369543845) (lf 15369543845)) (lf 3227975)) (node (node (lf 56628540203047) (lf 9298023791147809767454) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053954476615417994) (lf 8855446079352376918102) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507192058031) (lf 9076861025044543668262) (lf 132507192058031) (lf 132507192058031)) (lf 112161125400592)) (node (node (lf 12282405043) (lf 9150666019036560490540) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 1071971067906097179) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1117028513516142774) (lf 819754099167117364)))) (node (node (node (node (lf 1335435) (lf 900825483422752832) (lf 1335435) (lf 1335435)) (node (lf 134702859460757) (lf 9298059828740921819182) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426781003847) (lf 7674521149379438624776) (lf 65426781003847) (lf 65426781003847)) (lf 16712122612)) (node (node (lf 13758472331) (lf 1135023665269669972) (lf 13758472331) (lf 13758472331)) (node (lf 2056381) (lf 9298059833138968330294) (lf 2056381) (lf 2056381)) (node (lf 778319) (lf 8781316789903305113614) (lf 778319) (lf 778319)) (lf 3522847)) (node (node (lf 466953) (lf 123151745400848) (lf 466953) (lf 466953)) (node (lf 1630279) (lf 9150593976835685220424) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040712) (lf 7674674279463350894614) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3440987)) (node (node (lf 15772000427) (lf 9298113863140357341214) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132676) (lf 1130533257969762312) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1990771) (lf 9076734941847163109446) (lf 1990771) (lf 1990771)) (lf 774706001822973982))) (node (node (node (lf 13221568645) (lf 1080971125838446656) (lf 13221568645) (lf 13221568645)) (node (lf 93696104703966975552176150) (lf 9298122879135705120814) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 712777) (lf 882780300735184904) (lf 712777) (lf 712777)) (lf 1720439936224313406)) (node (node (lf 9346855575561) (lf 1117024657037197379) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548469) (lf 7527172407557188288576) (lf 1548469) (lf 1548469)) (node (lf 1925349) (lf 8707601871202370748430) (lf 1925349) (lf 1925349)) (lf 3408175)) (node (node (lf 86441664369572064459407374) (lf 1135043453861691408) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 7047028807) (lf 9150593979034708475980) (lf 7047028807) (lf 7047028807)) (node (lf 68726792233005) (lf 747687705076613156) (lf 68726792233005) (lf 68726792233005)) (lf 3482023)) (node (node (lf 1433647) (lf 8855247897879028072492) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 1130533258909286422) (lf 62127843434573) (lf 62127843434573)) (lf 139104664576181) (lf 1080971123556745246))) (node (node (node (lf 4765048839) (lf 1117002671837872200) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651826838) (lf 8265042163909842763828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 639588119879991308) (lf 1810643) (lf 1810643)) (lf 8120967233)) (node (node (lf 945853788350218387) (lf 1116987273641295888) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12819292335) (lf 963875879145553984) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 8781587005880947834894) (lf 7852597349) (lf 7852597349)) (lf 3375425)) (node (node (lf 1400995) (lf 9297969747952281223198) (lf 1400995) (lf 1400995)) (node (lf 114362699792580) (lf 1117024657037197390) (lf 114362699792580) (lf 114362699792580)) (node (lf 9298240007368015970476) (lf 8781541981979301953572) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3383707)) (node (node (lf 1974447) (lf 9150503889449974857772) (lf 1974447) (lf 1974447)) (node (lf 123159329734856) (lf 138001058168888) (lf 123159329734856) (lf 123159329734856)) (lf 7986896951) (lf 1135001675037114412))) (node (node (node (lf 109960357789828) (lf 116559171977294) (lf 109960357789828) (lf 109960357789828)) (node (lf 16711622839) (lf 9298167918430513791028) (lf 16711622839) (lf 16711622839)) (node (lf 15101305045) (lf 7305739392490930634764) (lf 15101305045) (lf 15101305045)) (lf 3211535)) (node (node (lf 118208171532423) (lf 918839882200645648) (lf 118208171532423) (lf 118208171532423)) (node (lf 1728707) (lf 9298167925027583557696) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 9076536755975767752724) (lf 7047274567) (lf 7047274567)) (lf 3391821)) (node (node (lf 12282355879) (lf 9298059819944828796958) (lf 12282355879) (lf 12282355879)) (node (lf 59928820162573) (lf 9298239994716249522262) (lf 59928820162573) (lf 59928820162573)) (node (lf 131957436268718) (lf 9076680890955053170744) (lf 131957436268718) (lf 131957436268718)) (lf 5235040272)) (node (node (lf 16308953267) (lf 8264952088618760306734) (lf 16308953267) (lf 16308953267)) (node (lf 7852433429) (lf 1130534364192292972) (lf 7852433429) (lf 7852433429)) (lf 1112522164304265398) (lf 954862087988478004))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080962877555081268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140480991253) (lf 8855256906177794457646) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470319253) (lf 6051171642093026263048) (lf 134704470319253) (lf 134704470319253)) (lf 66528440295481)) (node (node (lf 13624254603) (lf 131948912164931) (lf 13624254603) (lf 13624254603)) (node (lf 1116998273120780468) (lf 7896071254737473241142) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16980353237) (lf 7674737324360576057356) (lf 16980353237) (lf 16980353237)) (lf 3457297)) (node (node (lf 963870385950048390) (lf 1080969471201902608) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125907840344261) (lf 963880277192065096) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798631) (lf 1107966880113295380) (lf 7986798631) (lf 7986798631)) (lf 3359055)) (node (node (lf 1368229) (lf 9298077834343338311710) (lf 1368229) (lf 1368229)) (node (lf 100344827939109294114897932) (lf 9298276037806919712880) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584211049) (lf 1107986671322595384) (lf 7584211049) (lf 7584211049)) (lf 123156241842192))) (node (node (node (lf 1089541) (lf 105558351306816) (lf 1089541) (lf 1089541)) (node (lf 9002839869819446395028) (lf 954858784151945262) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 6789149491433807593480) (lf 118211661586583) (lf 118211661586583)) (lf 2056435)) (node (node (lf 1171471) (lf 1135024762163740739) (lf 1171471) (lf 1171471)) (node (lf 2056371) (lf 1080963973643878454) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 7305586271203111387150) (lf 14967038111) (lf 14967038111)) (lf 3162407)) (node (node (lf 1220749) (lf 1080980466318344208) (lf 1220749) (lf 1220749)) (node (lf 1035945575462789314) (lf 963882476215320652) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13355938164705535279146) (lf 7674737329858134196246) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3162467)) (node (node (lf 59926403915789) (lf 8855446048566051340318) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806735) (lf 828739301008433164) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443662515) (lf 1108015258624950376) (lf 16443662515) (lf 16443662515)) (lf 900809546275553310))) (node (node (node (lf 13221798021) (lf 1135012667535679552) (lf 13221798021) (lf 13221798021)) (node (lf 135802505339063) (lf 9298239972726016966702) (lf 135802505339063) (lf 135802505339063)) (node (lf 794697) (lf 9076689871766028861448) (lf 794697) (lf 794697)) (lf 991345)) (node (node (lf 10035389073414974177288) (lf 864777994168942608) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1564735) (lf 8855337980866691924032) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 7305739393590442262542) (lf 1990887) (lf 1990887)) (lf 3391797)) (node (node (lf 999903581552427150) (lf 7084333437505344225310) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 7047028805) (lf 963886874261880910) (lf 7047028805) (lf 7047028805)) (node (lf 139104396091621) (lf 8707691955289546227748) (lf 139104396091621) (lf 139104396091621)) (lf 3252619)) (node (node (lf 11142328850567594852366) (lf 7822284272944942678060) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750412305) (lf 1130517866685792292) (lf 53331750412305) (lf 53331750412305)) (lf 136905641074869) (lf 1134993975838007326))) (node (node (node (lf 10134610055) (lf 963882476215304259) (lf 10134610055) (lf 10134610055)) (node (lf 66524279136309) (lf 963869282075787316) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056415) (lf 9076464693983683182604) (lf 2056415) (lf 2056415)) (lf 3326211)) (node (node (lf 14295408773) (lf 1135002771930857488) (lf 14295408773) (lf 14295408773)) (node (lf 1441187619047702584) (lf 7896161332227578953792) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564517) (lf 8781713106670514438158) (lf 7852564517) (lf 7852564517)) (lf 3547567)) (node (node (lf 10773348923200854310916) (lf 7379562407478526738462) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114362699776136) (lf 9150548947436481200212) (lf 114362699776136) (lf 114362699776136)) (node (lf 7584210991) (lf 9002947946860493013028) (lf 7584210991) (lf 7584210991)) (lf 3539327)) (node (node (lf 1974465) (lf 8265105209906579554348) (lf 1974465) (lf 1974465)) (node (lf 5839167571) (lf 1130537659237564472) (lf 5839167571) (lf 5839167571)) (lf 136905775538391) (lf 1008901984982138926)))) (node (node (node (node (lf 1335429) (lf 100066497511478) (lf 1335429) (lf 1335429)) (node (lf 93091568025198314593337380) (lf 7822284274044454305838) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364932) (lf 5534689829625983565832) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8121131113)) (node (node (lf 909820592747806859) (lf 138546787237955) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 417835) (lf 7527172402059630149686) (lf 417835) (lf 417835)) (node (lf 2072797) (lf 5534689832924518449166) (lf 2072797) (lf 2072797)) (lf 3375385)) (node (node (lf 188437) (lf 963880277192015888) (lf 188437) (lf 188437)) (node (lf 125908377247941) (lf 1135017065582280776) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 7231862349700968775702) (lf 16040911015) (lf 16040911015)) (lf 3539279)) (node (node (lf 1515685) (lf 1080950779504345118) (lf 1515685) (lf 1515685)) (node (lf 130305886871693) (lf 1130484879457419272) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722695761) (lf 891820485338775620) (lf 62129722695761) (lf 62129722695761)) (lf 131954482479120))) (node (node (node (lf 2483134469) (lf 963875879145463872) (lf 2483134469) (lf 2483134469)) (node (lf 31339772698647) (lf 1116988373153202222) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951430) (lf 7305739390291907379208) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 14020088509751603462204)) (node (node (lf 43433863667727) (lf 1080987068958376032) (lf 43433863667727) (lf 43433863667727)) (node (lf 4362575917) (lf 8265105215404137693238) (lf 4362575917) (lf 4362575917)) (node (lf 15101321425) (lf 9076473702282449567758) (lf 15101321425) (lf 15101321425)) (lf 3326247)) (node (node (lf 1810573) (lf 1117010363385823248) (lf 1810573) (lf 1810573)) (node (lf 1035945575395639430) (lf 8265096220299510841420) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 1071939182069088278) (lf 16040943787) (lf 16040943787)) (lf 3178857)) (node (node (lf 11611234445) (lf 9298239963929923944478) (lf 11611234445) (lf 11611234445)) (node (lf 100948774286038799349235726) (lf 828743699054944276) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2007157) (lf 954852741804097566))) (node (node (node (lf 2617319431) (lf 954873077803057219) (lf 2617319431) (lf 2617319431)) (node (lf 135802505322663) (lf 7379562419573154644020) (lf 135802505322663) (lf 135802505322663)) (node (lf 778315) (lf 1107960283043528712) (lf 778315) (lf 778315)) (lf 925761)) (node (node (lf 1204243) (lf 1008893184392282128) (lf 1204243) (lf 1204243)) (node (lf 532543) (lf 7822338327135587500096) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 8781478919489890746382) (lf 1925315) (lf 1925315)) (lf 3424567)) (node (node (lf 1843393) (lf 8855220868584682405918) (lf 1843393) (lf 1843393)) (node (lf 5436416009) (lf 1008923970718318670) (lf 5436416009) (lf 5436416009)) (node (lf 132507057627309) (lf 7305793448880598712356) (lf 132507057627309) (lf 132507057627309)) (lf 3187075)) (node (node (lf 16040452263) (lf 9150449846254446313516) (lf 16040452263) (lf 16040452263)) (node (lf 62127843418129) (lf 1130533259983028262) (lf 62127843418129) (lf 62127843418129)) (lf 9298276040563618513076) (lf 918841537910636588))) (node (node (node (lf 13356032135) (lf 1080976071694614604) (lf 13356032135) (lf 13356032135)) (node (lf 4362543157) (lf 1135006070466002996) (lf 4362543157) (lf 4362543157)) (node (lf 1126021967398977738) (lf 6789140486433576091660) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3547567)) (node (node (lf 5838659603) (lf 1135006070465789968) (lf 5838659603) (lf 5838659603)) (node (lf 565315) (lf 9298113881832055013440) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 9002686729286012026900) (lf 15906676901) (lf 15906676901)) (lf 3293509)) (node (node (lf 8412526040113556504708) (lf 7896071241543333707806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302214667) (lf 9150666041026793046100) (lf 5302214667) (lf 5302214667)) (node (lf 7449927727) (lf 9076861023945032040484) (lf 7449927727) (lf 7449927727)) (lf 105557613084688)) (node (node (lf 3557187603) (lf 8855446056262632734764) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 1130533261996294212) (lf 14295916691) (lf 14295916691)) (lf 136905775308983) (lf 1116999921649516590)))) (node (node (node (node (lf 1335431) (lf 1135007172595253302) (lf 1335431) (lf 1335431)) (node (lf 134702322573461) (lf 9150449847353957941294) (lf 134702322573461) (lf 134702322573461)) (node (lf 7986667591) (lf 6124994647185017716744) (lf 7986667591) (lf 7986667591)) (lf 991289)) (node (node (lf 42334217707533) (lf 1008922877850550356) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564861) (lf 8265042165009354391606) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 7305577264003856629774) (lf 6376054863) (lf 6376054863)) (lf 3440927)) (node (node (lf 3825377289) (lf 1117004865827602448) (lf 3825377289) (lf 3825377289)) (node (lf 8412634141899923931268) (lf 9298113886230101524552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720617126) (lf 9076536757075279380502) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424599)) (node (node (lf 1400875) (lf 8265096195010743402526) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 1130511267736879112) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194321) (lf 9076861041537218084932) (lf 16175194321) (lf 16175194321)) (lf 138549404860432))) (node (node (node (lf 4630814725) (lf 1008913531800387648) (lf 4630814725) (lf 4630814725)) (node (lf 93694038668630720082395158) (lf 9150539919346505515054) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553853078) (lf 9076626821371245559816) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1139548160517701820)) (node (node (lf 95667109314694) (lf 1135030259721961539) (lf 95667109314694) (lf 95667109314694)) (node (lf 1581245) (lf 9298167919530025418806) (lf 1581245) (lf 1581245)) (node (lf 942181) (lf 7305649321597894688782) (lf 942181) (lf 942181)) (lf 3457325)) (node (node (lf 10551960965571011592206) (lf 1135030259721961488) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 40136939708425) (lf 9150548943038434689100) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930637) (lf 7231871364596804927524) (lf 68727060930637) (lf 68727060930637)) (lf 3391851)) (node (node (lf 12684992653) (lf 9297942734051098345516) (lf 12684992653) (lf 12684992653)) (node (lf 100949364644899552838074382) (lf 1130512368188047382) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 136905641320661) (lf 1008913529518686238))) (node (node (node (lf 4764852231) (lf 1080973869248479299) (lf 4764852231) (lf 4764852231)) (node (lf 9076653869361651925158) (lf 8855301945472603127860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 614427) (lf 6124958620587021942796) (lf 614427) (lf 614427)) (lf 8389402689)) (node (node (lf 14161191059) (lf 864785690750451728) (lf 14161191059) (lf 14161191059)) (node (lf 516143) (lf 9150503900445091135552) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 8781541969884674048014) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473723)) (node (node (lf 417827) (lf 7896017198347805163550) (lf 417827) (lf 417827)) (node (lf 110514274869385) (lf 1080987063388209230) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298240007368016167116) (lf 7674737337554715590692) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3441021)) (node (node (lf 12953444525) (lf 9150485875051465343020) (lf 12953444525) (lf 12953444525)) (node (lf 132505178579145) (lf 936849882931986459) (lf 132505178579145) (lf 132505178579145)) (lf 8121147479) (lf 1080971124496269356))) (node (node (node (lf 9740205138888510980100) (lf 1117004865827602499) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416639157) (lf 8855401024664405458996) (lf 12416639157) (lf 12416639157)) (node (lf 6241820749) (lf 738667311682322444) (lf 6241820749) (lf 6241820749)) (lf 3293449)) (node (node (lf 47832446984211) (lf 1080963973643681808) (lf 47832446984211) (lf 47832446984211)) (node (lf 1614019) (lf 9298122889031309770816) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 7305649324896429572116) (lf 1892455) (lf 1892455)) (lf 3293511)) (node (node (lf 10847144912193109418018) (lf 7896107270340352737310) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1679437) (lf 9150593984532266614870) (lf 1679437) (lf 1679437)) (node (lf 131957436268774) (lf 7305793459875714990136) (lf 131957436268774) (lf 131957436268774)) (lf 112155286855696)) (node (node (lf 12148170899) (lf 9298239971626505338924) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 138004547862632) (lf 1744981) (lf 1744981)) (lf 1117028513516011702) (lf 864790095440904244)))) (node (node (node (node (lf 1597579) (lf 900827140743299136) (lf 1597579) (lf 1597579)) (node (lf 134702322458773) (lf 918829986730311726) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003799) (lf 675614717875765256) (lf 65426781003799) (lf 65426781003799)) (lf 136905708437688)) (node (node (lf 11610988677) (lf 1135023662652096579) (lf 11610988677) (lf 11610988677)) (node (lf 1564851) (lf 8265060179407863906358) (lf 1564851) (lf 1564851)) (node (lf 6375989279) (lf 9076464695083194810382) (lf 6375989279) (lf 6375989279)) (lf 3178789)) (node (node (lf 1261038683465875464) (lf 136347495546896) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 47834058006599) (lf 9298167929425630068808) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196222757368004680) (lf 828744801788035094) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3473755)) (node (node (lf 11745452171) (lf 8265105202209998159902) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 1071931485487063048) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986913395) (lf 1107994367903989830) (lf 7986913395) (lf 7986913395)) (lf 810737553727979550))) (node (node (node (lf 11074117765) (lf 1116998271643877440) (lf 11074117765) (lf 11074117765)) (node (lf 93696104730989123407757334) (lf 8855446057362144362542) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 991319) (lf 8781532959386884407304) (lf 991319) (lf 991319)) (lf 1024121)) (node (node (lf 44531361898509) (lf 1117024662070427760) (lf 44531361898509) (lf 44531361898509)) (node (lf 16980091061) (lf 900825483825446976) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 8781388847497343172622) (lf 1990885) (lf 1990885)) (lf 3457327)) (node (node (lf 10671546511) (lf 7084324430306089467934) (lf 10671546511) (lf 10671546511)) (node (lf 4899528713) (lf 9298167931624653324364) (lf 4899528713) (lf 4899528713)) (node (lf 139104396091627) (lf 7231952429390097743908) (lf 139104396091627) (lf 139104396091627)) (lf 3359091)) (node (node (lf 61026049810471) (lf 7379517379178834346028) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523155985) (lf 1130534358420930582) (lf 44535523155985) (lf 44535523155985)) (lf 139104933028069) (lf 1116982328389730334))) (node (node (node (lf 79187223900077411688054791) (lf 1135017070347386952) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 9076653868811560468630) (lf 8855337974269622157364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 8781289767206029213708) (lf 1810635) (lf 1810635)) (lf 7584096321)) (node (node (lf 1220629) (lf 864786790262095888) (lf 1220629) (lf 1220629)) (node (lf 12819292319) (lf 1008911876090347584) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 9002947934765865107470) (lf 7047258181) (lf 7047258181)) (lf 3408193)) (node (node (lf 1466531) (lf 7379517371482252951582) (lf 1466531) (lf 1466531)) (node (lf 936859236700815496) (lf 1135039055815114830) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9298226494919463764140) (lf 9002902910864219226148) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3408255)) (node (node (lf 16174817455) (lf 963864884029276204) (lf 16174817455) (lf 16174817455)) (node (lf 131955422757064) (lf 1062950674377408539) (lf 131955422757064) (lf 131955422757064)) (lf 7986798679) (lf 1135014320024813612))) (node (node (node (lf 1138699) (lf 116553870327875) (lf 1138699) (lf 1138699)) (node (lf 12953526453) (lf 9150666023434607001652) (lf 12953526453) (lf 12953526453)) (node (lf 15101305037) (lf 7674674273965792755724) (lf 15101305037) (lf 15101305037)) (lf 3244303)) (node (node (lf 118209782210711) (lf 105558351282192) (lf 118209782210711) (lf 118209782210711)) (node (lf 1613893) (lf 9150666030031676768320) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 7231952420594004721684) (lf 7047274535) (lf 7047274535)) (lf 3440973)) (node (node (lf 15503581351) (lf 7896125284738862252062) (lf 15503581351) (lf 15503581351)) (node (lf 100344827939109294114947140) (lf 9298276023513268551766) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131957436235950) (lf 891813888269008952) (lf 131957436235950) (lf 131957436235950)) (lf 13086867472)) (node (node (lf 8929043885775664726162) (lf 8855247898978539700270) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 1130538762775740532) (lf 64327135043605) (lf 64327135043605)) (lf 2039929) (lf 963869287243235380))))) (node (node (node (node (node (lf 1106053) (lf 1080971125033140276) (lf 1106053) (lf 1106053)) (node (lf 64324987412517) (lf 9297978763947629002798) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206597) (lf 8781289765007005958152) (lf 134705007206597) (lf 134705007206597)) (lf 8121147449)) (node (node (lf 11476787339) (lf 136347495546947) (lf 11476787339) (lf 11476787339)) (node (lf 499755) (lf 8265006136212335362102) (lf 499755) (lf 499755)) (node (lf 1810645) (lf 8781587004781436207116) (lf 1810645) (lf 1810645)) (lf 3490065)) (node (node (lf 963870386419851398) (lf 1116998268757737488) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 112713432342661) (lf 1008916274136858696) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 9076861015148939018260) (lf 6912794663) (lf 6912794663)) (lf 3408207)) (node (node (lf 1515687) (lf 954849988058923038) (lf 1515687) (lf 1515687)) (node (lf 114912724082885) (lf 137997836312584) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856913489) (lf 9076861034940148318264) (lf 62129856913489) (lf 62129856913489)) (lf 123151745310736))) (node (node (node (lf 872488965) (lf 954868685058244672) (lf 872488965) (lf 872488965)) (node (lf 9002857885867424645268) (lf 963865983540903982) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 7305658325498614562824) (lf 135804653068487) (lf 135804653068487)) (lf 2056427)) (node (node (lf 25840603766799) (lf 1080987063388209187) (lf 25840603766799) (lf 25840603766799)) (node (lf 2056363) (lf 1116992771199713334) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 7674521152677973508110) (lf 1843297) (lf 1843297)) (lf 3227943)) (node (node (lf 1548437) (lf 1135023662652096528) (lf 1548437) (lf 1548437)) (node (lf 963880284776317062) (lf 1008918473160114252) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040960235) (lf 9076689879462610255894) (lf 16040960235) (lf 16040960235)) (lf 3195235)) (node (node (lf 11068316684945203691532) (lf 9150593953745941037086) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 61028197556295) (lf 1130504670935449612) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880275) (lf 1108019656671527016) (lf 16577880275) (lf 16577880275)) (lf 900806791725080606))) (node (node (node (lf 1105927) (lf 1135014321366990912) (lf 1105927) (lf 1105927)) (node (lf 101717107859607) (lf 9298276001523035996206) (lf 101717107859607) (lf 101717107859607)) (node (lf 991329) (lf 936823496263729160) (lf 991329) (lf 991329)) (lf 991329)) (node (node (lf 1225023080250851340) (lf 900806791724777488) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 4362592311) (lf 9150485886046581620800) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 7674674275065304383502) (lf 1892547) (lf 1892547)) (lf 3424565)) (node (node (lf 1581215) (lf 7822203200455068467230) (lf 1581215) (lf 1581215)) (node (lf 4899512329) (lf 1080980466318344270) (lf 4899512329) (lf 4899512329)) (node (lf 132507057823949) (lf 8781478931584518651940) (lf 132507057823949) (lf 132507057823949)) (lf 3277175)) (node (node (lf 11745452199) (lf 7896071249239915102252) (lf 11745452199) (lf 11745452199)) (node (lf 62127843434513) (lf 1071946878649925659) (lf 62127843434513) (lf 62127843434513)) (lf 139104664461525) (lf 1135014319085289502))) (node (node (node (lf 13355835527) (lf 1008918477656555596) (lf 13355835527) (lf 13355835527)) (node (lf 4362543159) (lf 1008905279020580916) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 6789077436038792790028) (lf 1728715) (lf 1728715)) (lf 3449251)) (node (node (lf 14295670933) (lf 864790088797028368) (lf 14295670933) (lf 14295670933)) (node (lf 12953575609) (lf 8265096213702441074752) (lf 12953575609) (lf 12953575609)) (node (lf 6778560549) (lf 9076861011850404134926) (lf 6778560549) (lf 6778560549)) (lf 3178821)) (node (node (lf 10773348927598900822020) (lf 7527136360068471586846) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 8855446078252865290324) (lf 1663051) (lf 1663051)) (node (lf 62129856700463) (lf 9076734923155465437220) (lf 62129856700463) (lf 62129856700463)) (lf 86865915133968)) (node (node (lf 131954281660588) (lf 8855401020266358947884) (lf 131954281660588) (lf 131954281660588)) (node (lf 7718232147) (lf 1130538758749208632) (lf 7718232147) (lf 7718232147)) (lf 136905775538359) (lf 1008901980485607470)))) (node (node (node (node (lf 1597573) (lf 1008906383028650038) (lf 1597573) (lf 1597573)) (node (lf 93091568025198314593337364) (lf 7896071250339426730030) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990909030104334484) (lf 6789068426640514777096) (lf 990909030104334484) (lf 990909030104334484)) (lf 66528306077753)) (node (node (lf 1155085) (lf 138551552344142) (lf 1155085) (lf 1155085)) (node (lf 417819) (lf 900819986267308086) (lf 417819) (lf 417819)) (node (lf 1826911) (lf 6051198666989325418510) (lf 1826911) (lf 1826911)) (lf 3424537)) (node (node (lf 3825393673) (lf 1008916274136809488) (lf 3825393673) (lf 3825393673)) (node (lf 117111747289221) (lf 8265096218100487585864) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 7305649325995941199894) (lf 16577781959) (lf 16577781959)) (lf 3375445)) (node (node (lf 1351817) (lf 1116979577060179998) (lf 1351817) (lf 1351817)) (node (lf 130306155323589) (lf 1130485978969063432) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584161873) (lf 9076689904751377694788) (lf 7584161873) (lf 7584161873)) (lf 136350381572112))) (node (node (node (lf 4630618117) (lf 1008911876090232867) (lf 4630618117) (lf 4630618117)) (node (lf 65424767508519) (lf 1135002771931119662) (lf 65424767508519) (lf 65424767508519)) (node (lf 999917328870719638) (lf 7674674271766769500168) (lf 999917328870719638) (lf 999917328870719638)) (lf 1139548161054703836)) (node (node (lf 81605370651179753903570950) (lf 1117015860944044099) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 4094074925) (lf 8855401025763917086774) (lf 4094074925) (lf 4094074925)) (node (lf 15101305041) (lf 6125057700878335901710) (lf 15101305041) (lf 15101305041)) (lf 3375405)) (node (node (lf 120958896734348) (lf 1135024762163740688) (lf 120958896734348) (lf 120958896734348)) (node (lf 1646665) (lf 8855392030659290234956) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 1107967979624923158) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211625)) (node (node (lf 15906218155) (lf 9298275992726942973982) (lf 15906218155) (lf 15906218155)) (node (lf 100949364581849158054887438) (lf 1130494776001740822) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 68727329169461) (lf 954849988058832926))) (node (node (node (lf 4764803079) (lf 963880277192015939) (lf 4764803079) (lf 4764803079)) (node (lf 135802505322647) (lf 7527136372163099492404) (lf 135802505322647) (lf 135802505322647)) (node (lf 778267) (lf 9076861008551869251592) (lf 778267) (lf 778267)) (lf 794689)) (node (node (lf 82814444134824463330082835) (lf 1080950779503951888) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228309023) (lf 7896125303430559924288) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 9002839848374808018958) (lf 1925283) (lf 1925283)) (lf 3506487)) (node (node (lf 15033958558) (lf 9150368773764572102686) (lf 15033958558) (lf 15033958558)) (node (lf 57729796874249) (lf 1080981565829988430) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127590605) (lf 7674728330355460833316) (lf 139104127590605) (lf 139104127590605)) (lf 3219847)) (node (node (lf 16040452239) (lf 9298023798844391161900) (lf 16040452239) (lf 16040452239)) (node (lf 62127843385361) (lf 1130534359494672422) (lf 62127843385361) (lf 62127843385361)) (lf 9150688575524852891828) (lf 1008900885470511148))) (node (node (node (lf 1122313) (lf 1080976068271767619) (lf 1122313) (lf 1122313)) (node (lf 66524816023605) (lf 8265096207105371308084) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810525) (lf 7231862344203410636812) (lf 1810525) (lf 1810525)) (lf 3424519)) (node (node (lf 3691241495) (lf 864791188308672528) (lf 3691241495) (lf 3691241495)) (node (lf 581699) (lf 8265105220901695832128) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 6125057704176870785044) (lf 16443547845) (lf 16443547845)) (lf 3162439)) (node (node (lf 1368103) (lf 8855301933377975222302) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 9298239993616737894484) (lf 15772262603) (lf 15772262603)) (node (lf 7449731119) (lf 9076626837863919976486) (lf 7449731119) (lf 7449731119)) (lf 109962102112272)) (node (node (lf 7717953587) (lf 9150593961442522431532) (lf 7717953587) (lf 7717953587)) (node (lf 16309215443) (lf 138001997692998) (lf 16309215443) (lf 16309215443)) (lf 135805189939383) (lf 1135002774548742190)))) (node (node (node (node (lf 1597575) (lf 900825483422728227) (lf 1597575) (lf 1597575)) (node (lf 101716973625493) (lf 9298023799943902789678) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839052823) (lf 6789077433839769534472) (lf 5839052823) (lf 5839052823)) (lf 8121032761)) (node (node (lf 9887797105876965343236) (lf 1080980469741125716) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1548467) (lf 8855337975369133785142) (lf 1548467) (lf 1548467)) (node (lf 778327) (lf 7674512145478718750734) (lf 778327) (lf 778327)) (lf 3473695)) (node (node (lf 172041) (lf 1135019264605519888) (lf 172041) (lf 172041)) (node (lf 8412670170696942895236) (lf 9150548940839411433544) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205487820872) (lf 7305658333195195957270) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3359067)) (node (node (lf 3154485291) (lf 8855392005370522796062) (lf 3154485291) (lf 3154485291)) (node (lf 121509793800333) (lf 1130512367248523272) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177937) (lf 936857581124190278) (lf 16175177937) (lf 16175177937)) (lf 138546787147792))) (node (node (node (lf 9463472261) (lf 1080969474624847936) (lf 9463472261) (lf 9463472261)) (node (lf 93696104730989123407855654) (lf 8265105211006091182126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 712789) (lf 7305793433487435923464) (lf 712789) (lf 712789)) (lf 9335178535360133824700)) (node (node (lf 95668115988618) (lf 1135030264486920288) (lf 95668115988618) (lf 95668115988618)) (node (lf 16980123837) (lf 9150666024534118629430) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 7674584203072756809742) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506477)) (node (node (lf 10551960982613777399830) (lf 1117024657037197328) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5436416071) (lf 9298122895628379537484) (lf 5436416071) (lf 5436416071)) (node (lf 68727060930605) (lf 7305658340891777351716) (lf 68727060930605) (lf 68727060930605)) (lf 3285391)) (node (node (lf 15906218125) (lf 7896017206044386557996) (lf 15906218125) (lf 15906218125)) (node (lf 1712209) (lf 1130517865746268182) (lf 1712209) (lf 1712209)) (lf 136905641320629) (lf 1080953531370700830))) (node (node (node (lf 2617434119) (lf 1080973874818842696) (lf 2617434119) (lf 2617434119)) (node (lf 9076653869361651925142) (lf 9298023803242437673012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955020955674) (lf 7231763265011608305676) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 8121098337)) (node (node (lf 12013723795) (lf 963864884028997648) (lf 12013723795) (lf 12013723795)) (node (lf 516127) (lf 9298077853035035983936) (lf 516127) (lf 516127)) (node (lf 1876069) (lf 9076689875064563744782) (lf 1876069) (lf 1876069)) (lf 3506491)) (node (node (lf 1351843) (lf 8264952079822667284510) (lf 1351843) (lf 1351843)) (node (lf 114912455614601) (lf 1117015860944044110) (lf 114912455614601) (lf 114912455614601)) (node (lf 9298240007368016167084) (lf 891802893152731172) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3473789)) (node (node (lf 16174669997) (lf 9298059827641410191404) (lf 16174669997) (lf 16174669997)) (node (lf 132506252353741) (lf 1130517868027969592) (lf 132506252353741) (lf 132506252353741)) (lf 8121147447) (lf 1116987276527599660))) (node (node (node (lf 13490004103) (lf 1117004870861127756) (lf 13490004103) (lf 13490004103)) (node (lf 136901614297269) (lf 8855446060660679245876) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389369941) (lf 6789149493632830849036) (lf 8389369941) (lf 8389369941)) (lf 3326217)) (node (node (lf 47832447049751) (lf 1135007169977434128) (lf 47832447049751) (lf 47832447049751)) (node (lf 1630403) (lf 8855446067257749012544) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 7674584206371291693076) (lf 7449944167) (lf 7449944167)) (lf 3342663)) (node (node (lf 10847144907794593103878) (lf 8855337962174994251806) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928820162629) (lf 9298167937122211463254) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080995317913796782) (lf 7674728341350577111096) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 112163272884240)) (node (node (lf 16308936883) (lf 9298276000423524368428) (lf 16308936883) (lf 16308936883)) (node (lf 7852433477) (lf 130849266532379) (lf 7852433477) (lf 7852433477)) (lf 9150697582724241866934) (lf 98966985883700)))) (node (node (node (node (lf 1335443) (lf 918839888039215168) (lf 1335443) (lf 1335443)) (node (lf 6936804533563976614036) (lf 7822338317239982850094) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 9076473698983914684424) (lf 65426780905495) (lf 65426780905495)) (lf 16712122552)) (node (node (lf 13758472325) (lf 1080981565829988419) (lf 13758472325) (lf 13758472325)) (node (lf 1564843) (lf 8855355989767643299894) (lf 1564843) (lf 1564843)) (node (lf 778271) (lf 6051207674188580175886) (lf 778271) (lf 778271)) (lf 3195173)) (node (node (lf 253979) (lf 138546787237904) (lf 253979) (lf 253979)) (node (lf 98531217785703672605851654) (lf 9150666034429723279432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860044872) (lf 8707691947592964833302) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3539291)) (node (node (lf 15772016811) (lf 8855401012569777553438) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898132620) (lf 1130534357481406472) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13651122103080490516530) (lf 9076861042636729712710) (lf 13651122103080490516530) (lf 13651122103080490516530)) (lf 810734798842003486))) (node (node (node (lf 13221601413) (lf 1116998268757762112) (lf 13221601413) (lf 13221601413)) (node (lf 101717107957911) (lf 9150593962542034059310) (lf 101717107957911) (lf 101717107957911)) (node (lf 794709) (lf 9076680864566774104072) (lf 794709) (lf 794709)) (lf 1024113)) (node (node (lf 44531361898505) (lf 1135039058432458864) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548461) (lf 7822320312737077985344) (lf 1548461) (lf 1548461)) (node (lf 1876163) (lf 9076536752677232869390) (lf 1876163) (lf 1876163)) (lf 3506479)) (node (node (lf 12819095703) (lf 7895981169550786134046) (lf 12819095703) (lf 12819095703)) (node (lf 57729259986953) (lf 9150666036628746534988) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057873101) (lf 7305739405685070168100) (lf 132507057873101) (lf 132507057873101)) (lf 3424627)) (node (node (lf 61027123585063) (lf 8264961094718503436332) (lf 61027123585063) (lf 61027123585063)) (node (lf 62127843434569) (lf 1130537656955863062) (lf 62127843434569) (lf 62127843434569)) (lf 139104933028053) (lf 1116979577060089886))) (node (node (node (lf 9597689991) (lf 112161125417036) (lf 9597689991) (lf 9597689991)) (node (lf 1515577) (lf 7896125296833490157620) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 9002650696090946486284) (lf 2056413) (lf 2056413)) (lf 3162371)) (node (node (lf 3556941843) (lf 963865983540641808) (lf 3556941843) (lf 3556941843)) (node (lf 12819226783) (lf 1080969471202017344) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 9076734911060837531662) (lf 7047258149) (lf 7047258149)) (lf 3440961)) (node (node (lf 1351717) (lf 819741998834958366) (lf 1351717) (lf 1351717)) (node (lf 936859236700815496) (lf 1135043453861691470) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9298240007367613317292) (lf 936838889426518052) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3441023)) (node (node (lf 1581229) (lf 1116987273641574444) (lf 1581229) (lf 1581229)) (node (lf 131956429430988) (lf 1130533261190987832) (lf 131956429430988) (lf 131956429430988)) (lf 7986798647) (lf 864786796906020910))) (node (node (node (lf 1006739467) (lf 117653516173379) (lf 1006739467) (lf 1006739467)) (node (lf 136902151184565) (lf 9298239976024551850036) (lf 136902151184565) (lf 136902151184565)) (node (lf 16980386013) (lf 828739304229896204) (lf 16980386013) (lf 16980386013)) (lf 3375377)) (node (node (lf 819742003734659206) (lf 954868679756480528) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 97926681079912863791333380) (lf 9298239982621621616704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 828743702276407316) (lf 7449927751) (lf 7449927751)) (lf 3457357)) (node (node (lf 12282290311) (lf 8265060166213724373022) (lf 12282290311) (lf 12282290311)) (node (lf 100344827885064449117683724) (lf 9150666047623862812768) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131407344877742) (lf 9076689898154307928120) (lf 131407344877742) (lf 131407344877742)) (lf 116559171977232)) (node (node (lf 1482805) (lf 9150395804158429397038) (lf 1482805) (lf 1482805)) (node (lf 102762974726246480931749908) (lf 9076428662987640897544) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 66528440393833) (lf 1008905283517022260))))) (node (node (node (node (node (lf 1138821) (lf 1135006073083625524) (lf 1138821) (lf 1138821)) (node (lf 31339638464533) (lf 7379562416274619760686) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 9002650693891923230728) (lf 121510330671253) (lf 121510330671253)) (lf 8121131113)) (node (node (lf 13624270987) (lf 136352529055822) (lf 13624270987) (lf 13624270987)) (node (lf 516147) (lf 8855301946572114755638) (lf 516147) (lf 516147)) (node (lf 16980353229) (lf 9076734909961325903884) (lf 16980353229) (lf 16980353229)) (lf 3391763)) (node (node (lf 7896026205551422750854) (lf 1135012667535654928) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125908377215173) (lf 1080973869248528456) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577847527) (lf 6125057705276382412822) (lf 16577847527) (lf 16577847527)) (lf 3457359)) (node (node (lf 1368201) (lf 963857187447881758) (lf 1368201) (lf 1368201)) (node (lf 130305886871749) (lf 1130480481410842632) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211025) (lf 9076870042139403075640) (lf 7584211025) (lf 7584211025)) (lf 123158389325840))) (node (node (node (lf 2483101701) (lf 954868679756505152) (lf 2483101701) (lf 2483101701)) (node (lf 1499191) (lf 1008901980485697582) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 9076545756577952743432) (lf 122609976533143) (lf 122609976533143)) (lf 2072701)) (node (node (lf 43432789811215) (lf 1080987066810892384) (lf 43432789811215) (lf 43432789811215)) (node (lf 1126004373065187498) (lf 8265096208204882935862) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510321745) (lf 675618016410648590) (lf 6510321745) (lf 6510321745)) (lf 3260711)) (node (node (lf 1810581) (lf 1008923970718318608) (lf 1810581) (lf 1810581)) (node (lf 1035937878814244998) (lf 1117004865827618892) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726091) (lf 936831192845123606) (lf 15906726091) (lf 15906726091)) (lf 3309923)) (node (node (lf 11068532865973856059428) (lf 9298167906335885885470) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 61028197523471) (lf 1130504671069667342) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880243) (lf 9076870070726705397868) (lf 16577880243) (lf 16577880243)) (lf 918821190502998046))) (node (node (node (lf 1006706695) (lf 918844280247222339) (lf 1006706695) (lf 1006706695)) (node (lf 135802102669463) (lf 8264961099116549947444) (lf 135802102669463) (lf 135802102669463)) (node (lf 991305) (lf 9076734907762302648328) (lf 991305) (lf 991305)) (lf 991297)) (node (node (lf 1225023080250851336) (lf 954849988058529808) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 4362592303) (lf 9298059838636526469184) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 828740403741523982) (lf 1892515) (lf 1892515)) (lf 3473717)) (node (node (lf 1843359) (lf 7895990176750040891422) (lf 1843359) (lf 1843359)) (node (lf 57729259970569) (lf 1117009263874179150) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091597) (lf 9002839860469435924516) (lf 139104396091597) (lf 139104396091597)) (lf 3342711)) (node (node (lf 16040452267) (lf 8265006130714777223212) (lf 16040452267) (lf 16040452267)) (node (lf 44535388905489) (lf 1130504672680280102) (lf 44535388905489) (lf 44535388905489)) (lf 139104664330421) (lf 810742501865848876))) (node (node (node (lf 11208417415) (lf 1008918473160097859) (lf 11208417415) (lf 11208417415)) (node (lf 66524816023607) (lf 1080962874132250676) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056403) (lf 7674521151578461880332) (lf 2056403) (lf 2056403)) (lf 3482023)) (node (node (lf 954862087049461892) (lf 1008905279020367888) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1581247) (lf 8855392024062220468288) (lf 1581247) (lf 1581247)) (node (lf 16443613413) (lf 6789077440436839301140) (lf 16443613413) (lf 16443613413)) (lf 3195205)) (node (node (lf 12148121765) (lf 864777995108745246) (lf 12148121765) (lf 12148121765)) (node (lf 5302231115) (lf 9150593983432754987092) (lf 5302231115) (lf 5302231115)) (node (lf 7449960495) (lf 1071946878650482724) (lf 7449960495) (lf 7449960495)) (lf 98966985670672)) (node (node (lf 1466419) (lf 9150548925446248644652) (lf 1466419) (lf 1466419)) (node (lf 5839151123) (lf 1130512371275055172) (lf 5839151123) (lf 5839151123)) (lf 136905775440087) (lf 1008913530592428078)))) (node (node (node (node (lf 1138823) (lf 1080971125167358006) (lf 1138823) (lf 1138823)) (node (lf 134702591025331) (lf 8265006131814288850990) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098999269653364884) (lf 7674512142180183867400) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 991337)) (node (node (lf 24740152582155) (lf 963886874261880899) (lf 24740152582155) (lf 24740152582155)) (node (lf 352283) (lf 7822320307239519846454) (lf 352283) (lf 352283)) (node (lf 794719) (lf 6124985643284297842702) (lf 794719) (lf 794719)) (lf 3359007)) (node (node (lf 188425) (lf 1080973869248479248) (lf 188425) (lf 188425)) (node (lf 8412670172896167502018) (lf 8855392028460266979400) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 7674584207470803320854) (lf 16577781927) (lf 16577781927)) (lf 3391829)) (node (node (lf 1515657) (lf 1134993975838097438) (lf 1515657) (lf 1515657)) (node (lf 114912724033677) (lf 1130494775062216712) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992464) (lf 936856481612562500) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 136347495456784))) (node (node (node (lf 2483200005) (lf 1008911880586788928) (lf 2483200005) (lf 2483200005)) (node (lf 30239992635415) (lf 8265096203806836424750) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951382) (lf 828737105206640648) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1139548161054703804)) (node (node (lf 783713206178758790) (lf 1117015865977405536) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8389107765) (lf 8855446061760190873654) (lf 8389107765) (lf 8389107765)) (node (lf 123709958095056) (lf 6789140487533087719438) (lf 123709958095056) (lf 123709958095056)) (lf 3391789)) (node (node (lf 1302559) (lf 1080987063388209168) (lf 1302559) (lf 1302559)) (node (lf 4899528773) (lf 8265105227498765598796) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 9076861016248450646038) (lf 1941613) (lf 1941613)) (lf 3309929)) (node (node (lf 130303739125901) (lf 783720898397323308) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465358) (lf 1130504671606538262) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 112434528969722038816768052) (lf 963857187447791646))) (node (node (node (lf 1543626759) (lf 963880284506996808) (lf 1543626759) (lf 1543626759)) (node (lf 135801968320663) (lf 864790089736650804) (lf 135801968320663) (lf 135801968320663)) (node (lf 680011) (lf 5460875833932270125068) (lf 680011) (lf 680011)) (lf 8389599329)) (node (node (lf 10134659219) (lf 1116979577059786768) (lf 10134659219) (lf 10134659219)) (node (lf 516151) (lf 8265060184905422045248) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 7674737325460087685134) (lf 1990851) (lf 1990851)) (lf 3359035)) (node (node (lf 303139) (lf 9297942726354516951070) (lf 303139) (lf 303139)) (node (lf 7047028745) (lf 1117010363385823310) (lf 7047028745) (lf 7047028745)) (node (lf 139104127590573) (lf 882795693897973796) (lf 139104127590573) (lf 139104127590573)) (lf 3391869)) (node (node (lf 8781505959233624260750) (lf 8265042159511796252716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192721) (lf 1130511270958104632) (lf 62128917192721) (lf 62128917192721)) (lf 9298262528114529304756) (lf 1008900880973979692))) (node (node (node (lf 1140924423) (lf 1080976073842098252) (lf 1140924423) (lf 1140924423)) (node (lf 8120639541) (lf 8855392017465150701620) (lf 8120639541) (lf 8120639541)) (node (lf 6510321749) (lf 7305649320498383061004) (lf 6510321749) (lf 6510321749)) (lf 3178761)) (node (node (lf 5838725143) (lf 900819985864507408) (lf 5838725143) (lf 5838725143)) (node (lf 614467) (lf 8855401031261475225664) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 6789140490831622602772) (lf 16443547813) (lf 16443547813)) (lf 3211591)) (node (node (lf 30239724199943) (lf 9150449838557864919070) (lf 30239724199943) (lf 30239724199943)) (node (lf 13758980235) (lf 9298276022413756923988) (lf 13758980235) (lf 13758980235)) (node (lf 132507192090799) (lf 8781587019075087368230) (lf 132507192090799) (lf 132507192090799)) (lf 109955995164688)) (node (node (lf 7717969971) (lf 9298167914032467279916) (lf 7717969971) (lf 7717969971)) (node (lf 14430134419) (lf 1130533262130511942) (lf 14430134419) (lf 14430134419)) (lf 1117028513516142806) (lf 1135014320159031342)))) (node (node (node (node (lf 1204363) (lf 900825489529700416) (lf 1204363) (lf 1204363)) (node (lf 134702591025301) (lf 8265042160611307880494) (lf 134702591025301) (lf 134702591025301)) (node (lf 7986667543) (lf 7305586267904576503816) (lf 7986667543) (lf 7986667543)) (lf 136905775554745)) (node (node (lf 11610988683) (lf 1080980466318344259) (lf 11610988683) (lf 11610988683)) (node (lf 1548459) (lf 9150485880549023481910) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 666610817155891214) (lf 6376054815) (lf 6376054815)) (lf 3490079)) (node (node (lf 466965) (lf 117653516173328) (lf 466965) (lf 466965)) (node (lf 8412670172895966150788) (lf 9298122893429356281928) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282196226605860044900) (lf 7231952421693516349462) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3391835)) (node (node (lf 11745468587) (lf 9150539910550412492830) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 137997836943368) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507124990160) (lf 8781587036667273412678) (lf 132507124990160) (lf 132507124990160)) (lf 138551552344080))) (node (node (node (lf 10000343173) (lf 1080969471201927232) (lf 10000343173) (lf 10000343173)) (node (lf 93696104730989123407855638) (lf 8855401021365870575662) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794711) (lf 7674728314962298044424) (lf 794711) (lf 794711)) (lf 974959)) (node (node (lf 95668115988614) (lf 1117024659922944112) (lf 95668115988614) (lf 95668115988614)) (node (lf 12685058221) (lf 9298239977124063477814) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 738668411193950222) (lf 1892581) (lf 1892581)) (lf 3359023)) (node (node (lf 10551960982613777399822) (lf 1135039055815114768) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874311) (lf 8855446073854818779212) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792429613) (lf 7674593222366639472676) (lf 68726792429613) (lf 68726792429613)) (lf 3457393)) (node (node (lf 8707709974640019669132) (lf 8264952087519248678956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523156041) (lf 137998776467478) (lf 44535523156041) (lf 44535523156041)) (lf 139104664576213) (lf 1080950779504255006))) (node (node (node (lf 4764917767) (lf 1117002666804314179) (lf 4764917767) (lf 4764917767)) (node (lf 9076626847213796245654) (lf 900818886755680308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 7674485122781442850828) (lf 1827037) (lf 1827037)) (lf 8121098305)) (node (node (lf 14161207443) (lf 1008900880973791248) (lf 14161207443) (lf 14161207443)) (node (lf 12953575607) (lf 954868679756595264) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 936826794798612494) (lf 7315726437) (lf 7315726437)) (lf 3350935)) (node (node (lf 1368227) (lf 8855247890182446678046) (lf 1368227) (lf 1368227)) (node (lf 114912455598217) (lf 1135030259721961550) (lf 114912455598217) (lf 114912455598217)) (node (lf 8855504637150434525356) (lf 8707755005684329529380) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3359103)) (node (node (lf 1581231) (lf 8265060173910305767468) (lf 1581231) (lf 1581231)) (node (lf 132506252353737) (lf 101162049536027) (lf 132506252353737) (lf 132506252353737)) (lf 7986896983) (lf 1116999921515298860))) (node (node (node (lf 13490004101) (lf 1135019269370642508) (lf 13490004101) (lf 13490004101)) (node (lf 12953526455) (lf 9150593965840568942644) (lf 12953526455) (lf 12953526455)) (node (lf 8389369933) (lf 7231952416195958210572) (lf 8389369933) (lf 8389369933)) (lf 3244301)) (node (node (lf 118208171532435) (lf 900825483422728208) (lf 118208171532435) (lf 118208171532435)) (node (lf 1663171) (lf 9150593972437638709312) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 738671709728833556) (lf 7986815079) (lf 7986815079)) (lf 3375437)) (node (node (lf 10847144912192639614982) (lf 9150485867354883948574) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388872717) (lf 9150666042126304673878) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080995317913796782) (lf 882806689014251576) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 10939383824)) (node (node (lf 12282388627) (lf 7084360467899201519662) (lf 12282388627) (lf 12282388627)) (node (lf 5704818709) (lf 138005219033192) (lf 5704818709) (lf 5704818709)) (lf 1117028512710705334) (lf 98961281540148)))) (node (node (node (node (lf 1597587) (lf 918839882200670272) (lf 1597587) (lf 1597587)) (node (lf 9002857885867424759972) (lf 9150503890549486485550) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 7674584199774221926408) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16712106168)) (node (node (lf 13758734477) (lf 1117010363385823299) (lf 13758734477) (lf 13758734477)) (node (lf 2056383) (lf 963870381587415094) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 6124994650483552600078) (lf 15101321431) (lf 15101321431)) (lf 3260709)) (node (node (lf 221203) (lf 963886874261880848) (lf 221203) (lf 221203)) (node (lf 98531217821732469624815622) (lf 9298239987019668127816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196226605860028488) (lf 9076626829067826954262) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3318163)) (node (node (lf 8633859947400709554314) (lf 9150548917749667250206) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028331806791) (lf 1130537656016338952) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577896691) (lf 1107999865462128720) (lf 16577896691) (lf 16577896691)) (lf 864780749256523806))) (node (node (node (lf 11074183301) (lf 1116999922857476160) (lf 11074183301) (lf 11074183301)) (node (lf 135802102669491) (lf 9298167915131978907694) (lf 135802102669491) (lf 135802102669491)) (node (lf 696393) (lf 7674737322161552801800) (lf 696393) (lf 696393)) (lf 1024097)) (node (node (lf 44531361882121) (lf 1135039060579942512) (lf 44531361882121) (lf 44531361882121)) (node (lf 16980091053) (lf 7896107289032050409536) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 6789149494732342476814) (lf 1876131) (lf 1876131)) (lf 3522863)) (node (node (lf 14966579351) (lf 8264916051025648255006) (lf 14966579351) (lf 14966579351)) (node (lf 5436416069) (lf 9298239989218691383372) (lf 5436416069) (lf 5436416069)) (node (lf 139104127639757) (lf 7674674287159932289060) (lf 139104127639757) (lf 139104127639757)) (lf 3277173)) (node (node (lf 61026049777679) (lf 7379562415175108132908) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523123217) (lf 1130538756467507222) (lf 44535523123217) (lf 44535523123217)) (lf 139104933028021) (lf 1116999920575774750))) (node (node (node (lf 10134560903) (lf 112155421147203) (lf 10134560903) (lf 10134560903)) (node (lf 35737953558581) (lf 8265060178308352278580) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 9076437672385918910476) (lf 1827027) (lf 1827027)) (lf 3187075)) (node (node (lf 5704687637) (lf 1008901980485435408) (lf 5704687637) (lf 5704687637)) (node (lf 864796144030826654) (lf 1116998268757852224) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7315693605) (lf 1071934784022577166) (lf 7315693605) (lf 7315693605)) (lf 3473729)) (node (node (lf 29140078338053) (lf 8264961087021922041886) (lf 29140078338053) (lf 29140078338053)) (node (lf 110514207752328) (lf 8265105231896812109908) (lf 110514207752328) (lf 110514207752328)) (node (lf 1957999) (lf 8707800041680603316260) (lf 1957999) (lf 1957999)) (lf 3473791)) (node (node (lf 1974445) (lf 8265096202707324796972) (lf 1974445) (lf 1974445)) (node (lf 131956429430984) (lf 1071957873766367259) (lf 131956429430984) (lf 131956429430984)) (lf 7986667575) (lf 900815593925050414))) (node (node (node (lf 9597722763) (lf 123151745400899) (lf 9597722763) (lf 9597722763)) (node (lf 16711622837) (lf 7379562420672666271798) (lf 16711622837) (lf 16711622837)) (node (lf 1843421) (lf 8707691942095406694412) (lf 1843421) (lf 1843421)) (lf 3408145)) (node (node (lf 963857191810515078) (lf 963875879145439248) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97926681115941660810297348) (lf 9298276011418640646208) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 9076680871163843870740) (lf 7449927719) (lf 7449927719)) (lf 3490125)) (node (node (lf 15503646887) (lf 8855355976573503766558) (lf 15503646887) (lf 15503646887)) (node (lf 100344827939109294114947084) (lf 9298240000213807661152) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1974385) (lf 936849884542795832) (lf 1974385) (lf 1974385)) (lf 116553870237712)) (node (node (lf 31339638579237) (lf 9297969756748374245422) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470319301) (lf 5460875831733246869512) (lf 134704470319301) (lf 134704470319301)) (lf 991351) (lf 1008905279020490804))))))
set_option maxRecDepth 524288 in
private def p20981 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x110417f424b808235745e1851b1cb6135426c8d5f1ac6102418b83930495019e60f8d5d1d3e3ac473680671aca13dc18e80cf0a0201a40c28deb1a6e089c0a8804b02ee1aac36b87311be5140618e8d5d00ce359427b8e6d1d623a7c60f8d5306c2013428084130de6213c58a871f04f21cbc6f58e150a36181c0028d4d09aa0c546b1431d9cd2307a033ce6d1d623a7c60f82471d7233d46f5804500d2019c0318d531a6e32d418e80269d73045460f4e9b821e307a728c2ed1d35101e70b846b01ae0fc2200c407080119d66ae851b1cb613646af8d631ca214942bace011ac10c760a88d5d09f20bb433a86730dae1c7c37a87310d520c7472d851d02ea357c2bf81b90ae93ade17582fe9d6b160c28c4eb382a205da747c15109f63a3a74ec2bb054d39be0a88e9d037e39ba2bac5651ac2141c2ba4027824631c4013824f817201ca0c0c06702ae093c0c04dff89f605440bb86ab0dae1cc43a38dfe9d63183c6ae4df39c2a146c6a684d91ac6085c6f94eaf80ca3722303c4d90c0e390a741c59f09da3a0a6e3c06b1b8d068e0d18674884310942104ead8d5612d436b87289d530bd47544eab85ea01a42148328862b102418a4ea9865a0c9a753c32d00f13a9609d80fe9d47353401c80788d9f1d6436782909cdb39b460f4ea18b3e17ba74fcd3f0232307a74ec4fd074e1cfa74dc415063d3a662f582569d2f045c67a8e95806e01e2746c0591d193a4e17983149d2300d403c4107820e02ba747c22b02ed3a1e179803d1d0d3a362808e611c5305447144e8b87de10ba744c2ed046239347388e619cc21bca743c39706250e561ca838908d51086210846a9d0b06e4059424b870e11aa124c24904960a9a392c74d0e4a12d23a0c74b0e813a0e20482170b993a0603f80b29cff05440258e298a0638a273ec5250aad39ee2088e79844e040a73bc59f0be139d601483f49ce70544281823102ed39c60a8850502ed39be3798e6102e939b60878d0e8a030bb42808413063d39ae307851a9c9f393c3554e69822a33d20d9c151015205d20d5c1b303560a9a733c0f1063d399638386ee9cc7085c0734e618e3e1aa272fc461073139760da83970141396e26b851a9cb3141c2fc8e57899215f272ac51b0e7e10ce70f872a87eb0bac27083f505fd10c6218845f086537460358dd09ca70fa42174e518b3e13b426943f787ee0bfa2bdc2f30af51576118855c9c9f1b5c3988516804f009c0128c709c9b140420e831e9c9704fc71c4e498e3e19ca12cc50d00c20ca212bc257053609622fbc0350bed081e0a782068abb05442ae474382a208b40bb8e210a3919ee3a1867a9c8f002400280fc9c8b001407f455d89f601540bb43238b3e185c2fa422585ea0c8a111c065064d04161128295044504060828011020115662ae84b90ab11d563aa86b38e721aca721c4f90a3539060ca81c29c7f13c40b54401880211aa2bac5250ae938f6121823f054d38ee16c82509c73033c07f4e37878a02a42b28cd89c6b0f141e783cb1649068e36b873082c7053c01581a302c538ce06780e69c6301fc05745f780fe02822f9c5f3098617da0c0c50f030138be179847908f60c5a716c2370eba1b2e3a486ca9c5701fc0584e29845a05da713c5050e7f0bb418e469f8d3e1cd439f4e2583e20a9a711c5790cdd38862bc872a9bf700446fd47118e921c422d2c4d30c46169423542fd85d60bf270fc74b0dd938760a781629c37017c03c4e178c46385a70cc2eb09b60d0417e4e178b4211aa103c20709ba00bc0b24e1589b60d0c28d4e138b8e18c2708c3c901890e6e24083010735383e08e82cd01da04d22e2c11d05a202ac09b43838b8a16dc269437d86fa11241c14e0d8c7a18ec5be4e0b8c7a268a704ce0915ea18f457c4e098c9619045bf4633890e18ca703c6210c6218cc2cf84e709a538160208310865701a4195468d8e921a32195c2f50852143419544058b2602da1ffc3ff080a11aa701c50f0c39380627a85830a3937fe2f084b30a3537f609d80ff1bf7005c0584df988fe05326fbc1f104a537be09d8def015d37d602080e69be701046f8c40901cd37be00b80fe9bdb1d2c3954deb819e040a6f4c3e908d50e4e2748393062d379e1a88dda9bcb13c402183128dd71c7c3754de3827603f400b80ae8d3b1d3434e4de1827602d26efc03f0436039a6e9c13b1ba53776235829902590c9617a83249bb70bd41934dd185ea37426ecc6490c7e27ca083c017020d375e1d58dd58cce1a526e9c0b1002e03f26e8c511064d373e06780fc81c7038c07080209b9b12042064dcb8a1a372617a832a9b8f0bd4288832a9b8b055c28881808cef1d0c33b47038eb21c0a389c6210c651c1e3a686e68ccf199c38346af8ea21aba332c6650e25370e140861c9b83146c6dfc6e70e9a1cb23a9c6c50e921d4a6dec4c3099215ca6ddc4b7097215ca6dcc5070be11cde33387369b6f0a840e74db582b2056c1534db38d461d2c37246858cce1a0c06246698cd21a12391c20d0db61b0e3a886c28dc30bdc17c846a8af713b418a45798e961a8a05bc579098215ea05ac0b5001e02da335c66b0dc11afe33586be8cbf197c39184b49b63070c3af86bb8e721aea35bc7590d6d36be1f4840e8e9f1d443a74dad8db21a3e3ac868e8d2f1c8434b47578eb21d5a6d5c36d0731) (ReplayFast.packedGroup 6 0x343c6aa8d351a7a13ec747822b0af21cac1e080bb078a1d6463743c1921623bc0778257118a141c16d8251028607e425085ef121a17ec1e0851c8213063c3988023004e242469f8b0301e203bc546897305b609440a181f10942295c58283cf160e078c55d812304d604243398d3092e725cc0788123021219cc6ae8d30821334f40848cf29a7f02ec3748c6f1a7e31aa6b0c18f004e34346888d071a120e8437386731c3e1cac1348d5f8b1a14726aec10919d9356627d85051aa91cc601386050e61354e01c8e209a9b185428e4d3f845619ca69bcd3b19de350430084269a27117c2574d0b9cca0c7a5e1c4f90742014c0168bc30e89147e6888d091a16344c68384db00a2140228ec51f0962147228ac72b0a29343e1d183a11ab133d6204857a8c0b018419246018c0a35243008d408e4f180c393408b86de022a399cbc108d5025633086a88047386c01a80390046002402f80270206089c67a8095196e32cc6288cb10e8a1b942bc86ab030e32b204accf5004e017c70d8039006a002408182270e6602541d0867312121ba605d818718d119de63483771a6502560118d5518de352c05d807d06ee1d143748677012933d602f8324996b36fc3a54733864a1cca638c67b01591d6628c874b09ae352c7338d568ea313e439f474d89f605d23a5c4db0a311d2628483288ce719cc73086aa8e8b0ddc70c47438c3e167c30e473d822e33ca39dc4e90625181630286151ad11ce66de85ee8e6b0e841cf8cba8e670cfc19a8d4a8e630d2419a8d548e53144419444078dc2101a393c4fb0e85140627d85008e4313f4737471f80c6378a38ec0631bdd1c6e0318dd28c0f0ce4303470980b23a22371c2ed1c9905963108e12826304740984137823a04da0a7c14f02c904e608e8138826b047409a4133823a04ca18fc2ed063d05d60a8817482e705440b9431d86860c72066c6e301991a6637186988dff1c8438446d78e421bfa331c6d70cc5198638f86608de71c7c37946fd8e721bf2341c7390d051c5e3a4871680b71d2402d46c58e921b12291c7510a451a263a886888cdb1d44336465d8ea2197237cc7510df116763ac859c8da31d6436846c98eb21b2238cc7350e89000e3a580028b3b1cec2ce47178e7a1672291c7330a4512d639484b48e2b1c9c25a44558e3a115236ac71908a91b4e38d84548da31c5422a46898e2e1152148c6d505211a1e36982908cdb1b4414840cd8d12033232ec6870199016e336805a8007197400146618cc2000a331c66300051b9e282805907421cfa355c0591ce1096617a825884470bd411146a382aa38fa0b1c4df02c519ce02c8e268c67188431945c58936171231ac2f31c0916a631185a8833f05640cf437185ee0dc20b5c15502d50c461798310862f0bcc18b452d8c4a14b2318c6210c6118be310862e8c5b1884316432985ea0ca20fdc15b03f50fc617c83f08847188431a431385e60c4a187c2f3061d0fd62868eaa864f01ac6e242ff85e6379214ec05300b232b210cc2a1053a094a013c2ff1aa6086402c8d3700a632d401383f500be0c9c6e980fb07ef05e405a4327804e0bfc6a9821900a632d421183f486470fa421542ff8646009c0c38d5d004e0bfc1a98d4d1a6e13ec70a872b0e961a8c1fb8d5d004e0d4c6a684db065a13ec0a883f506563594116850102e601440dc8de119690bfe69b82f5004e0fd402f8327098e14246b087311a7e357427d82f5004e0fd402f86ab196a357c6a683431c2a19cc3968cf50e9a00dc06786e705fe0082398c02707ea017c74b46ab804e0fd46ae84fb02a2017c02881bf02ea1aac36b87311c2a3a8a213c3430ce50c8e1fa8d5d0c2a18043058d3f1aca358c214850d048e0c8a0bbc4fb02a2109c0bb43f5804e063c68742ff804e00dc6ae84db05d6005c03f8c71005a0bfc1fa83f31cc6358a710c06100f1343e68781111a7d0c76018831c9bfb14246ed4ded89ee109c2ae42199d6208625e1ce650e7d15d6097814c8433009c10c8cf5022e0fde0c78d3e8433009c1fb8d0f00be35746a983391c4213e45e18037019e37b426c84db1ac6353420482f301ce085c10c8d3f1d1a37f46b2874b0e5639a46da85749cd3093409e80fc9bdb0fdc68780cf004e017c6ae8d5306723884376c4f91bfa37b472143f79aba354c19c8e21021604443768e8919ea34fc26c84db1aca358c1fb8d4c9ccf13a474346ed82a213e41768e430e561d2c35186ed1cce05da710cd37030e009a6ffc1fd01cd19d636b86aa8aeb357419c84f90cea141c2ba4dfd82a20bb435186ed02ee39ec18f4df3806e386a6afc027183f00e458ac05d00f1213e00380b28e1f388428c46ef8b3e17e2339c0311c2a36fc18e45018c0638a4213ce210a35108e02f8dfc872710cc28c43158c22390a013cc1f1aba0d3c013424b80d6376a033c7510e1d009e60f83931a6e012c6ae83931a6e13ec18a82f500ce104460f8eb11d7233d474d8d0f084610a421380691aca37fc1138dcf0a023534013824a8a03357470a80278e5e1c7c339813b004e32d21fbc6171d050e4e0c28e9e863b0bac26d83f6862b3a7c0338411183e35746a9836105da13e4026831f0dde1bcc3a6871f0dce1cbc30381151ac633d418e8e431c2a13546a682f300820c5218ec11519ea35742fd86011aca3a0c6a684db0052)) (q (ReplayFast.packedGroup 6 0x35c46c28d6b0c2a1374376425980be000c0c380791ae20cb41a986771b4500ce0c781111b09000e6d186a51b260d0c35486a51b2606346b58da30066322401584dd04b2063c6c28187000619e42c580371b4215fc68282070d421bac17e837307b51aa63528d93065a01dc00146a5831a35ac6d184dd04b2063c6c281871ae2017460f832d06a6367430a86a500b205dc395822b0c0234bc00b86ec84b313ec374400380ba01e40c38da31ae200cc00184fb1912005c352872d0e561c1c30082591b3a0d546d04003806632240c38d7109f6000c6d082590e0e1cb43524003806632240c3818f031a35ac01584dd1ae213ec6c2805d00f20d546ce80590dca000c30a86ed1a5d17de34e872d0c22146a2c5c02b09ba35c427d8d850b161d2c6d0872d0e561c1c34e8eb7040e053c1f98d0503fa00dc2fb867b802e039a2fbc03700ba18046ce835500f100ce01a807f0bee368433d8187031a35c46b584fb0d52364c1a080328d53017475384dd09f6017428c872b0c0236741a980788bef017401a86a900f100ce01984dd0a321cb4383869d05fa38741b981a10bed1aa603f805d0d52369c27a832d06aa367437286010dd3061c6b846e58e561a92354c1cd01651a960c7818d1b0a35ac30a84dd0a3519ee02e85851b4e07347404679806a32242c6858a8cef01dc6c98ce500a2136c27d818f1b0a18543a484270a3608ac682872d1a5e1c1c34e80cf031a35ac303c0331d6e053c1f98dfe81e715e430086ab002e39e2001c50500b2054417685791c3e1804355831f00f603cc00146018a0a01642bc8e8502e9162e65a82588a5716c426941af835e147e294808089c307c410e44b1833a134a1e0c4170bc1008e0c380228747102418b43a189f2136c72a43878a560206040819e86eb141c39c431d86ea386214ec4a1095d049e4c380ed153d035e02f8e38815b14246e4404f80aa3a3a013c4790819008e0568023031e04446a04023815a063c011832d004e32b4657805509f63a3c11586a90de61d1419684db19620d4c7288cb2804f02b40118027009e063c0888d30809f063c19684fb053a013c69d8127063a34f406b86e6863b01d46e58600824f063c69d84db09f601d4196851b1bda1cac6a48e1f0dce372c69e404f809e0cb4093429d809e063c1968353053a34f41d087090dce1c843398d491c3e351411385070e56181c6a3859f0bea17ec6af429d809e049e74785790e560c72056c18f0046009c0568c9d195a32dc657812719660a740c78caf024e32cc03a832d0c2a3a3465e83870206033c08b8c8c870f089c33981770e6a135c2838cb90a4a16442b9412789f60d4c6588615084e3854646872d0e0e09640918c50815b063c011832d004e02b46888d071a12049c68686e71c3e1cac196831d8c2a357a093c18f00ea0cb41a98dcb0a3d02b6011831d015a0d6206bce1f0e5616343a540ad863a02b40c78023065a009c06b8d551a7235041d080531d1a1b9c3908d590ce635a437a8d67044e19d40ba81b91cb1035e0c7807500ee0cb401380d71a7a34c41d084f90dce19cc70f82270e56040c00b8e5d070e350a06bc32d004e035c69a83a100a613e439f8615024d035e6ac80d6870f135c2c5851881af01d419680270c2a0e1c11380d702050e1e028838681af185403b832d004e005c06a80d71cba0e8c113810107821b9c093ce1f024d0f065e0813d027e06ac050812b07121cca1d1c05102ee3acc26b86a91aae1bcc373431d815a063c0118075065a0d4c1d18d3100a2048c6a084fb1a7633bc69b831d084e143437285fb0c1615e46a38eb30b3e089c2fa43a3804e0e8c08b812319ed0e8e1d18117024633b21d1c0510c2a045c1d184db07821d221d1c3a319e2089c6f543c18a02089c08180cf065633e21d1c4fb070f3acc2bc81278e56357a056c18f004601d4196802707460f04258812709c202b469a8bc31a6502b60a880ad070e0bac6a544e198de31a463686e709b6387c3958314870f01f40288d59015a352c01684e0824f0cb41e0807500ee185408b812718de31a463083a1019e39e43394127817601f40938d3519da0e8402984f90e7e38e4378812f18e1049e02880ad17821cf40678e4b0206089c0bb84d509b2135c6ad8d570812049c18b8387080d12c669e8d31015a31aa1e0cd551a7231cc056c05100fa02ec1d086e70ce61bc4113867b020204bc05643a3831e008c03a832d004e0d4c1e08731019e38e4081812f044e0e8c6988d4118d6014427d82591b663aca1d1c677074602ec3ac86e88747231469c8c7300a201f401684b1015a0e8c6e485091acd12c633c867b0e0e1a9417e84b11d65231630a8909118a31a2484c4db04b21c1c396851b09e63722398c731022e33b46308cf709f6096426d86151b810f0669d811719e2033c71c8103025e089c1e048c580a21d2233bc67706ee1d660288c730e93136c3a2c61502ed0f066a78d3318da014427d8eb3017601f4352867b078202b2398cd311a8213ec1958d3689c30964372857900063acc0658e7887830e8c6e485091aa1008e0c3802284b300b43a2410989c23ada011c109196e008c3988027193a32b412c8cb309f601540c78caf1d1e1aa43798e5084b3015403082590e9232f465d85850e4e063c65741098c0a1cc40118027031e358402781090742) (q (ReplayFast.packedGroup 6 0x47c066465d823e197233fc2bb0cfd081e02c820682130d1473a403180620422109c2b10e79015e02b86e281a3084c06843a389da0e8a484c2b512111ca62458bc28d4701ac394404380861a8a699c621070a11aa110c1f101ca0882698c5e50bd214f2697c47b07aa12ba68ac2ab05c5309618784891849344607285c3081d343e09b8215018d343624b80ef0269342e1b3847308a919fe2df862e8bef031433e867f0d1e1be42fb81368aa315443194d09894a0532143c229038108ee27c802909b608ec72184410876342c75b423b80521cb439587071c3e3adc21a8cae847308ec14382388267126c6eb813281a3034412243158e0e1a7418a43a380820e8a683c5251969341627b85fd0a3533e602c839299ef00146ed4cf586020d8a387c70f02e933ce11581768e4301643904cad89b60bf21a8c351195933c61c682fe99df2b743238b5899db19145ac4ce5893a04da65ec4d70a3132ee65d89010c8e24c265dc64d197319144824c9d8d661b7a4a3c9470152261a1abc4e900720d5c64e4cb79672191c56742758b6218c2110c275044131ae01f8c6a996b14242b94cb18992156a657c04d063d32b62748c9d871a0c4a646c5bd0c6132264f9864113911516077813282cb120c15d81648a7b14f42a284d298e7128c2f580fb085d31c6160848b17861c4c2d88c6898df179c190857102f6144a07cc0f701f20082636c3d30a8e121c1f48301189a102c6d5838298d7086c5814c698a8614ec2694c61898612dc2e64c4d86420d62612c4ed0d523a4c04e812c983f12142de8bc2982f149c1b84bc3858218c239dc48b0e752f061558a9e960713bc0b54a9f832a06a252bc17904ad25ce055890b8ada070a484c47d0e2523162b68db10c711d6615a87128ea71164217474d811a06922d1c1c30b460eba3a4c1c30e8b1a5c35e473f89de13ac211473d8a7211dc315473b85821c4a39ac6af0d861cd239cc36706fd1cd60d4828b04191cce2df86308e63139c73e471b8cc21c52369c2bf0da51bce230839c8de313a474946ed88ca0e72375c47d0c611ba636586928da711f434346bf893602ac09c416782ce087a350c3e908591a6e1b383ae8d0f1524389467980d2373a33bcdd5075d19c628385ee8cdf1434112441b8156126c2b683af0e0a1c2c33386890d321d7c09c841b0c71182e2ea85df16ed181e3a9820c8bef112c1bf45a38d7e1c2a2bbc0410e750fee0348324849f024c05281371c22085634186948093012410a805900ae304a10ac049184a015460b40498092012c0268d14840f14140ba41cd8b9a17240f88e9c83931b4438683fc827706e411384110065041e06881fa806704ec0318106800707240198003189a073405a813b0dd1068e0e186bb0d0d06160328dfc82130fec08440478cce1b4a019c5a30aee000c6268ce5008e068c6c98029049e01cc724872f0cde15e40c28d71040e3acc1138da309b6146c2fd803305d20a0a019c5a30aee000c6268ce5008e068c6c98029049e01cc338869d0cf207f410a8032840f06141038d708b4736142bb8003189a339402381a31b2600a412780731c921cbc0c28d711b46161627d86151c29093e6728003189a02e41274577800631340d1869a89eb1b3c35681a88347068c127c5f71911068e33c8041030a35c46728003189a368c27d84f519ea36a426c834f0c16093c0d1851a8a17164c2bb44f5830a35c40018c4d1b4613ec672832d049e19bc2bc80471d663924397850b09ea3612285c1851ae213ec33c804104561854697851b019e137426c8d6b1b52086c6f844f5830a35c40018c4d19ca368c27d824f1c921cbc73584dd031635aa272c4f10dd90c56272860684970a9c122c5a303f5072e307851c830b368c0e4850b19ca000c62681cb030a0cb419e824b1b3906160018c4d049e32240c286a11b09072e0e581831ad5072e0e4850b09ba06146c282451b3a01ac75481851b0a392439781cb0afe35320e5c1c903960c52069c0d307e10c5605b81c8848b39243978003189a0cf418a41c989ea161469786eb0bee32240018c4d0e5e39241278ce500c6072402582451ae107260018c4d0bee3224375872f1c92093c67281c90e5513d66d386eb1b4619dc6b584dd09ea3ad2127c025008e093a33bc5851a5e000c6268da7030635c402586eb0bee322433b8ce50de219bc2bc8da30e9a06e46f046f18b0a34bc0018c4d0de2011402580471ae23394122c13b0006313408a81191a0a36141228dce8de31bac0018c4d0bee32240128da31b4e01cc05c8ce503921cac3078e00839316146978da71b4613d42bc871b1bc2089c0e48eb31ae11bb60218e928dd7368c001834f18991ba60878d2e8dcb06fc3a645858006043c626439389ea16141cf83928d53010467a46a586fe1bf4369469b868a364a2fbc5f70d3519de27f8025017219da350c1130d37048c68246798bee341233bc1bf00e6388c0ba45f780060454626439387261cfa2c5c4b71bb509663958e1f01e6104418f420789f6368a001c0030dd100ce0a78d6a8007063c6c28003006634140c68da31ad613ec10384dd0bed000e196800319ca01440198d051b460ce427d8d9d00c2063c0c68d851ad6081c34d857902ea06fc6fe8da6806700dc0018ce5006634bc02f80cf04b236740298079065a061c0c7818d1b46) (ReplayFast.packedGroup 6 0x350e24e82d50269339616a8ce48883350c5868441163138ae29c8b369c4f378c04281d91c11386619083609c1b0b141714de9814204b26f1c1d7010905c670681709ba71a343494dcd860237326dfc4e70aa917d628785f49b5b19044174d698c8220ca69bc3bf0a29017602e8e2a96ff13ac2aa4b058bbe18e2434c2cd1a891d2615d8732868312046f4431586821d2c18a872c8b8737b4582427b88822d7a042c86916fe06543a482d304f6170c24582bb010a097439d87290a5e085c096808d1b5a2bdc71f8e1896ff09ec3a48e6490d3021413d8a0f04fe398213dc27b010919a63348dd28b87170c0a2874910d22c166df8af890d3170c0a28ded0e9309fc04245c3810a09ec0a645b987de11aa203c86510d200820e6c5c3090a1d220bfc9490bb228020a9c3bb078e2c1209fc5ab0c3d02165bf87290b7e054c6e08d3705722dfc6d1815305961ca42df873b0a5e05942458de3010a398473181951a2a1b6436d86b70d5e242c5e080931649021629d85b90b7e139c3108e271ad20b6c0e68db5033e31a4042808902fe3974703813f080d054e39485bf02a62bdc70c81531bc6283c4e38195057238fe6d18e0b959e36867268ada96ff054c71f8af91b7e054c71f8da105a6378c5bf819516ae02a47054e4d85a602a42b6849907760d9c2d14e3f82a638fc6f6c6411bd938fe6f181531b422dfc0ca86411b0b0b4c6c28adb1c17126473388c49b4328fc0a98641141d34fe1488d4e9a6f054c0a64b7f938e269632089ee8acb06542b24755877634fa0a9c1530e5216fc0a281e3134a378c5bf81e302a61ca42df81651a6e0b4c0ca87550c8638fa3aac0a50eaa1d146a74d3793d6190c4f64b7f82a61ca42df8165145e110451e415383c605146f18e5102a628fc4d3874d96fe087e0ca81ef85a602940f74153828a078c70582b903c6054c3a682d31bc639440ca82b1023a34dc6a786910d5e19b410f8da09a6f06546a786950d7639d23a6c1e31bfd1d260728dae82a7078c0a28153050f382c4d341539bc6078c7288e4d032a0b4c05282e702a62dfc0f7c7491a9d054e05282d31bc639440ca811d05720ac40a981f11a9e1a4434a86bb038205b4129863d0e9a18ec072875516ca17ac21a8b7082a7394415880a505a6065408e8d4f1be21a4434a80ed050e19b435d81e702a607bc73884e71a6e1552738c19505a6070c0e084ff1ce21c7c66485351ceb242c5a94e719a3a14d429b85311c1a22a439285fb1a3639be396851685231a5c1484e6d89322312735c6930d1a046a734c7610c71399e2e8861c8daf0b546a246b5835213d435a84530dae0dfa2fbc0a50bed1c6e0b6825282e32e043218b7e82df05c40b7871a9c3b370470e4e659bc6271c731c64713d939863238a3c92170b4c054890a8eab2df416985630385084e15882130eaa34ca72ec4a301f6050a2b2c5651ab9395628785f09ca327bc31e89ea850f1a4434a866d0d760a1a726cdff147d388e169868f1a9d378e6f18e230e5138fe2208b649c4f09c44574e239bc6389c2df8e231b81389e0ee8e2315ea378c2df864315ed388e6d58de29c3b2bdc70cc64315e9384e1ee8e369c23190c51e49a5934616d632189a483eb0fb42f185b503e916a605385a895572ac42e98aaa9c0f07c41284e0581da09a46504dff8c7a28ea6f8c63d155d19a633486bc9bdf15b45a94ded8c762bda6f1c1dd1bc537ae0388ac09bcb066426985e502fe094a6f1c1df1c11378607682369a87111c21f8b668bbb12146a145d9893a383a28ac5d90bba197c28a4dd38152373e1df80c68d3f029c24d8d0e8b5f1a7c2d747498ac61d226e2c2bb1b453706323864b16f936fe3238b809b7b16fc3944db1878a36c26d9c3bb16a536c66a280a70d0917de1e584730bed36b668a8c9d993a2f026d5c5490e7536a63708e069b4f1a3c6a24da38a8e18ca0f9c2c91a89056e0ad81f28de7115c37941998c4a06641534d4f893a353a3a6c2b90d5e19b469981e70e9a2cda6d0c535032a069a6b3cd671475356604f8d588e9b0874244815d0e9a04b2342c6850d2936766ce831b089e107a6cec3bf06360eaa6c9c2d1026d36160548ada9ae302941688d3c9ac7358c26981950fcd35ae21a8b669ad309c41328ab09a8311dc29c8d409acf02944d14d658606351a2d4c3c5018d07d60fa85a89ac71f343e884d29ac3229c45584d293af14d44eb4d5f9a8e355c18b41f383e600826aec5c505a21d226adc195056211dc29c80931a661ad436b8d5a8dfb1bf46adc73915b53566244812c9aaf351c00280391b920d826aac03d06c512c66da84b1054d354617982f506b1353e05281369313262451380a71291262605280a9131135366d682e29a9700f418b4d4786c60d640308dc89a8b029c24d81369a8703940964d4181261ce61dd87389a6714e46994d3f8126031269ec497026d31fe36c82e2825704ac63f4d3b8d32342a69cc0f5092e04d2108c211036d34de3128d358a520a9a2f2c5e50bd2134a699c0930351344636b86b4843f05740f3821e9a0b070c35b86d8849f0b441274cf9890e34ca11dc33104750cde19b8cf8997b13ec65e4393866e0e4a1d0c331074108862e18220984b13b46124bc3890a344226cc4d91a09151624b854482cf0adc0b3473d80c63a92372c04b0dc91b8e01e8e5c819b)))) (q (q (ReplayFast.packedGroup 6 0x2143258e9e8243021439485b10b7616ac1608c8d0e76122c310827905960b8473e8e9b0c96053415488a716ca0b6c17180df0db61b0c10681e7054e379429481c2823f021409581e3040204fc0ec8a8515ee17541318a5103d20b3c418882d141e170c16087290e76368c2d5852f0a922b3c4e382ad0126065427a81a9089a114408f81210d5a1ac42ce87570d921b1431c8235041608342b3802f02c205ba09fc0850256078c5288201150a07a409f825d03460b04394873b191a368c2d5852f0a922b9456789c708e6037c1568093041a1bf436341a3825607640d142878c0e05fa0ffc5d10c31068e09581e315f2080409f8a8503fe02145288a8503d22be42af8a0f055e0b3c0ef818f0b26271c0ca8adb0152126448581a30d7a114c37f85a307660efc18c83611581084e2d5861883ff283c0428a51055e17ec418882d0afe077c0c7818b138e07fc2cb852f15b606540f482cf015215b424c890b03462e6c5e28bf5118a1ae4229807102c2148c28a41ff941e271c0ca81ff1c1504fe0ec813e83f31b0c06f820c827f283c10981df141e271c0ca808514a22be415785fb150a07a41678831105a15fc09f8e71159e07fc0fc855f0b222b6c0548499034623145ed8bd717a614dc2988d3683f3294457c82af03d20b3c0fc421f8a1a1692100c12b03c608040ec8a0f0b86084e160873b1b46152456789c7032a3682100c12b03b2080209fca0f138e065409f41ff941e271c0ca81fe827f04fc1094205878e0322100c12b03be078c4e38279141e06546c241ff87a62b6c5608deb0cd2242a0fccadb015215b45ef81a283df17642ea81ad8d261b2c0d641ed832a0ab433641ad83d209846f041a78ada37ba0bfc2af0c5505062618e5682570114095814d03ba05020b8c5e71b8505060eb817f02821ca42d5848b1cf605c40d381ad1c2216d40f781ec82ff050439d87290582122c310808505ae09dc0eb81f902fe080470841f989ce173426481f903fd08062da81ef83de065474b417f810a28ec6b38a7516fa09bc5a941418e761ca4160848b0c42075c64681411cf60a042d5808502e2069c0d6817f0ac607b4173893f1326257c156819501be098410686c10d9e2eac5ef80d10a4a07fe0e182a682ff28044d88a2f02fe0ab406f82610d221b0c10641ed83de353c14281950d22277c4de86c301be098410641c784c238b20e1c51f033e04b40dac0070cf506b614581e912be07bc5004171810a29d455781e902e1050616082d70e520a040eb873b09ce05042ab8525144e262405a83dd1b6633620d3c085136e255410f89f882e302144f58a3b1ace29d44d182ad032a0b4c672811d052105063108db50b62139c29f8141098a1ecc3f388ab1ac607ba0a0c6211b6a05c2095c0450256069c0a281d1141e1cec394848b0aa22bd41608621036a06b409680d1054e050405b8e1315b5069e022814502561cec39484e71c3a1504417883304f205c62f2861c825701140a28e1d02e207940a28af5105e188439d872909ce0b046468adb078a158416e808514a22a140f482cf15ca271c15688330b5639c406f8e2d041a04ac57686c10a56128c0bd85e70386069c15341c3848a035474541a78326071c3678bf10a260c841ef4171828a2bd4417873b0e52139c1608c8d010a2b6c2b08ae51066294406f809102572bd456d83c5138e2b3c2ab83dd0126149468081231909024613c82c11d3a1872022ce2b1c1207740eb82871ca201143a68a3e808b18f404889d70ab205c40eb8dff05a639440ca82b1010a389c1408287023a2cdc0228093042604ac10084f48123122431e8044811f1a4434a866d0d76079c38d81c0808b0a1c159817103ae37fc05282d31ca2065415880851c4e0a042fd811d114a22a46a786910d2a1abc33686bb03ce07a40f681eb038607046f8856b0ace05b416b825104a617ac38e82051cca07fc0468091011e069c09685371c7212d40228662840b07b40f382b1174e0a9c32f8cc9034e14a41028dbf1999197e29b865f0e56145c6634e2b828a38224ebce2b0a66275a715ce2b13d509d615f82749d7313b42e6426d8032004c05740b3802e0044059423784c208da133c4b90b95098e1318a5104ce291a131c26304ce09b2131caf704c62a1275ac1e9041538b61678b050bbe03c471646ef8c3a1bbc30f4eb1898e13342b94b05892a2c12755c25f1565154615f85509d5317ac30e4e9f9d3e29d2646c483191937be1b383bb075d289e6f78a3b0ac2289a6f7c5631bdd099e12f826714ed0256176809484db09b45584ea7878a0ea273cc68f1cf13a963238a769d13121c7444ea384be2aba74fc26b15e93a762f4852a9d3720cc32588aa9d2f190c4f6864b0b7a271c747c2b50c613a262a685bb0c5914ae24386330c6214fc2a6852a9d0f09ac1714e858b7a18b2741c005016539f6528864b14e9397616d8e5c9cf70b4c1678a00812b016404a82069cf31b6468a4e75814e1512738c26104d62a12733c2c51a29399614581ff034907160e2821896a702d405b8b530ada332a731cdcd08ca0e6a69cc2cd1a71398625b85ca8dd303d424b82370dd204d271ac6c50d25389e31e8a748b8317042694aab955617542ef8b729bc731ec61680b9198902160428e271bc6076439485bf1c3936ce71a8db3166d38fe00780050141) (ReplayFast.packedGroup 6 0x3a345d08507173a06f4390851d17121cac2bc8e1f0d5605d409d831e809706340148b950e9a14245ce846309e20554179845d0c4a11a410f8637174100a608c80258092063414f82a302aa2e445e3804b00522f3c3a6802517a20424284825317b22f840bb874d0a122f845ec84f3009604345ec834f039500965ec8029179e1d34279818d17222f1c0258049067a05a402b8bd503961cac39785791c3e39240ba86e703722e9c0318e81174a009405f807280af0cf4312862100ae32f45ee81b10b2a2dfa02bc33d00961cac2bc8e1f02ea0c7c0dc8411080a2f8439080f3174d00a65e3818d1722012402b8bd10a0a0ccc5ec802917c21c845d3822b00c60ccc282804b04b100a626d818d17220ccc2828029009605a428c870f0e5a1cac39781b90e0e387c7248cad0ea201cc1dd840517a905a62bf81bb0b122f7202bcbd9178e0554024818d1722012c0848be50a060a8c14f825305ea0d1c02b850917c205a4115c74b02ef15fc2c081bb17b905a6025810d8e5615e40ba86e503721c7a02bc4db0a0606345c8802905d6012c0a886250c46055426984eb09de05a45ee8be300ae166c396872b0e4a1c1c2bc8521063a05d45f08bd50372142a084c2f50c4a11a4311846308ba0fd4214850d043e0cb42fc85ef09aa089c2fd817717b101260c680491059015e311862109b60d1c28d84d90bf6148c5f140498092042411580490c6e012408485550782015c0258727069a04345dd859317690f0602b81bb0782135c0868bb88783180c27b85170e5615e41e08e7f08ce2f321e0c5550096140202bc60309ee15fc0dd843317962eb45e684d708ce146c3958e1f00ae0f02233c33d07830f045e444338afe06ec30184f7009638a42bc872b021a2eec5dc8e5b067a0f045d941bb8c4a18840dd43c18c4a32d2084c18d172e2e3c5c6860302120f040de8b9d0a122e5419c8708878315742bc872b0d4e1c64116860309f6145c25983c0837b1894310857f0b022e640ddc1b116fd04262ae85790e5613ec0c686250c4605543a68b9309b61cd428b8b950afe0bd426984eb173216042b98b9c80930a8c14f8251031a188c0248109172e2e3c5c68ba109f6013c28685790e9a17c43958b930bf63852084c555021214340de410980960bd4312862302aa1d3426984d509de06ec1158433021217e2219cbbf17f61834679410989f6012c311846308ce10bc2f885fb19e6146c5d88bbd02121cb2115c10d176d0426383810883770d3c1a28be880930a8c14f8251031a06ec3a687e70092188c21984f9172e2e3c5d08b93045617c426d85fb02ed13e608684338c462edc5df8bb3176213e42fc85f1082217ec18f84330e6906ee0c681bb171e15560868bac837706340dd8507174206f60868bbe8377063402482a3053e094428981bb045604645c641bb88c6119c21684f31d6615e439584b7031a189431085f30bf622940de81bb03a207642aa810d172e2e745cc84d70b02145a452c18d176604345ca41bb8be617ec2798eb30af21cac0c681bd037615fc452810d06722e5a452c18d0a3a22aa0dec5fb171a2edc5dd833d1c0106ee45281bb021a2e720ddc1bf037606f445348ab821a2e5a453c5631cda2a8a452c621140618f4502482d9722043c5d747e78fce2e4c19d8be68fcf0cbc1a28b948f67099457d47578a1a10a42fc471f8e3e2e9a3a6c6250c46055417984f109a513e627c84fb1791184630887348d7b13b435e473589b60cc4721473389f6146a387c4fb0e1d1cc624e82d30b8a15b434b8e688acb02ac2b2471d857611f43994425884a19ba37fc5eb01f91bf623c8d1308151206240840a8dd311ec72f84ae8d9f11fc09646bd88f236ba303c5bf0c0d1ae62a3854e8d630ad46d146ad815619da0a9c3c902a519ee31f8dec847719346e0404d809a08ea1efc2bf07bd088615c822081e7018c079466d855a1cd220dc2d50835095614982548cd313b418b46638592343232fc0a51b2516ce16f82a6872f0e5c2d946078576108a2eec017001202822e6c2b90bb9172e21e88fc8b9317542ef8af08b8310f421b8ae28b6b12ec65845b389d2352a2d2c4db066d168e27685c88b3b111421e8443162115ae21b8445087a2d8a2b3c5b30b81153e2418e848a6f1ca4398873a8a6307a40f641ad859a06b2291c4ef0b95147e309860f198d010e021816b09d60e6228accdf0b12338a25aceab14f1114e242840c88a3001c741444d800e001405843df8a9e16ec31743dd83d20a4616686e8834f126405481a68517120c2054263857a3562098c11b1ba604c211ac2cf1609082e0528d0e83870b4c6a7416f9baa37ba09fc4a31ca504ae167849d01da04867358134823f0ad46464045808a3704095409185520832022c11f010a02440b780450122048408f87290b560b04646864b03a20b2c0428a75155e2d944f582a903d2070c68a4091823e0b8409f809084030aa415589b68123047c32580450242047c0428a7505520b2c17186db010a0b6431082c11b6a1ca40e8873b191a27ac5b288ab14ea14bc2d5809101be2cdc049873483f3054475681728243047c042812103f205be325816e83f3011439485ab05823234090811f0c960b2c0428a75155e2d9415481e905c6070e0fc86da834727e412f8a0082df3a8c53a4121823e011409082e1027f)) (q (ReplayFast.packedGroup 6 0xaa413583e305c510161e08641150d0f061e0814b155d0fd6336869087830acc1e0843d15510f0631f864507822ada07bc3ef01ee10ba1f2c4910cbd0f8e36c8da715450f066468ab4874f1ab42e243a5808a1e0a13ac2bf04ea0f7c389854105e90e8603283248267029c1b383bb02650c8e24f8322807b00f41cb831709da108a0adc52701060dc2006c00d02b50e26006856687070034295434d801a12c21a3c00d1a610cf600685e481f3003407c431f801a31c218ec00d18d10bf60068c6c85f3003429e40e3801a038a17bc00d07050bd600684d28043003401042999bb613041b8422980720c42107c1bf00a21c3a0e9c1ed0db506ee25b85ee830b0fa42054173825a1034207803d09da0e2418940cd872e3ae4211407b80123912013c6450c9a2b4a00ac7110df50036013807b002a06ec14c81850582368c006401f8a5e1cea00dc5eb03dd0056013807b003e006c0b981d30029007e0f0801b819a007c013807b0036083c1e984430451083e00d802700f60bdc0a2848f03b618fc17a417585aa34320b4c11d05aa34fa066c02702d1007e6a8802700f6078c066820e8037009c0ba400d803e003400d82c1091636f46d58c8d01ce37a217bc63f0f2d0bd63f788770fb6093c3e242f38e520b046de82e5891616f4152c0e702590a8e6a6866285331934322883e845318fc42d41bb8c9a06ea107c64910a907be13c8a5682d3075c00a408f857e1c4a019c2cd03dd00560f1807b02d215440a2808f002a00cc10786550fd5083e00d84cb0aa2067c1608621003e133c107403382d21544047801b0996067c1608621003e133c019820f9b7a07ec057c2e7054d00ce0f181690aa201ec0a2808f002a00cc32a87d68067078c0b4855100f6051404780150532078c0b4855100f6051404780150aca08a200ac015003602bc265819f0066123400f87b9101e1e2c3f487d3023a0b3405281370d220a8c6de820f01fa381445d42a3901e14c4402408f8036078c39d807b02d205142658551033e14bc019848b0582188400f800d05ae09dc15381e703e2023c08f80e7025a023415187b90fd21f4c402811d05a2065415684f48547192403d408f8036132c0cf82a703e2089c2468015001a023c0368079030e0cb415182e500da12341e786550fd61efc105c2d104150a8e00a801b015e0bd43dc878b0fd2201445d82d1014a09bc6878cbf19860f0c339408f801a12f400d84cb033e0a9c0f8816b091a064412482a3054a1ee43c587d3100a047416880a5032a0ab4047813685cb19543c842a58caa1f5c3df8565110d0a8e3f586550fd10a6632a87be84531954443420f8e520b04310820f05ca0a9a0b4c1e30e76132c25e81dd0aad05462a3873a80f7054403d81e3106501ee03d8229058200340fe801f091605446d1801b0e761524050812d01ce3234457826f0f0e005420387d101261ca42d5852f02d20b2c68a828b8cda1b6a12cc2bf0d0d08b60ca80ab1ab908a61148d69116908a60f18150843f15243ac416981b601ec06f81691125072e24d811d07c634ec331416985e60be42294109858204b204ac4870e91014e241840c8067188424586e0804f132c26284bd05ea0bcc0b4835907a20254013877b0f16042431085730aa600cc2b08bf8804f0bcc17a816906be063c0a38169012a132c25e82f305ea0d641e881090c42154c262857300020a9414c82a3002a133c00d80b100a608a40e581b70246009c10e85cf0c3e18ec10f4229899612f42a984c50ae608a20b4c0cd02d2052c40d4169819a192c42a80cd003e003400d86410c8e216c42c847d0da61c740b482c101ce368c6f4422b8b9e187a114c7c5117e22342b080a70a29087e45d853310e9072e0e5886f0a721f4a0e5c5330a6a1f2a029c2f505e62ea45f78beb17e62fe45ee8053074e18541d041bd893e10b20ddc63f1089009e17982f9004d06c623e813b893e12ba066c13b065a03320c2c6490c9a20e209dc13b05e60bd40c1c33b069e0d146c541698b7a05a209dc2f3027605de1978339187104ee17a82f3027505d626584c5097a133c0b98d610c7a22d20b9c6490c7e22fa0b4c2f305f20a2a0a8c0450f0d04ee61a810d86863102084c2f705f212b4255846a81e703cc61a8335186d03ce19f832f187d033600a800d00f1025617a82f307ae0d6203dc787010a2002039c0351aa9018e25b84c10aad016623e8e8e80af2db43208ae680972e842098b9480930d4c30240338f2e14cc3ba403182a20252000c183000100b62b68a0c8053188c28785ee8003062c00040259bf61cf2000c029000206345cb4001804a01240c6829f0546012c0148b8f172613ec26d802d172a00c4000805117120cac1298ba10c0608b401987330a2e0cb40de8185173900ce0c68ba109b613ec31186210e5a1cac38385790e8205cc0dc8033082217842cd8343084e2e7c75b8b8b09de015a018c18d005a2e5427d86230b0a1cac2bc8e291d662e841138756805b063430884db066201642808ba105d613ec0a88b8501d21cb4395872f0e0e15e470f81751d660c7c3a881b9044e08a420884931cb22e7439083a50ad22e2439280631d0218041f28b8700f600b43308eb705fa11cc68586d5019a00c438b405787e6086c2e7404b804a0464025818d004a01245c78059031a1d3427983390c2a) (q (ReplayFast.packedGroup 6 0x55e0ca8d411a22055a14dc40714b1082614d8db6829f08242d7814e84eb139c29382e68017002c13a433d80160e22194c00b0705074e00581d2863f002c1a3431d80160cf207cc00b01f10c56005831e85fb002c18e42f980160bf217bc00b05f1038e00580e285eb002c17b42e780160bd2010c00b0041015602a8e7285cb15b411642c388fe12ba058c49f1b91006624f8d2e801702c40ec800b0032075c058c0b103ba0b0c00580188587077c058c00b05ce02c40a581e3008a18fc32488bc81630b9c00583150fda1f640ca87ed05860b9405886950d76242c444431585ce002c1618dad062a19043e48147032a1e7c0e186950d76242c41043158c821f72173c00b0f260b9c320876885cf002c3c9863f02961e0a172c147116102c63c987ed03861f02005c00b01621e3425882e70c8e1da2058c00b09620b9c3b480b109dd0b0e32684d8835706ac05042b18812377a136c5bd0c31093e23b836708a908be1f48c7283ff0b043174103801200140814177867605da09dc479027503de25180f6830b11e40c2415b8716056a0e9c6211b5106de08e841a82af0ac4699415585a639b2048c3eb081900660ff81b68027097c0f480908017188400582bf1b6a0b9c00580131b56055a005c00b0032055425882e7014204a40098da302af08bc022415582aa004c0ab81510749055e0ab815502a208ba0abc2e7096105563108155056a0b9c6da415582aa004c0a6415583a6055c0aa84b10582042416d81910e52085c1728282845f1934324883483a7004c0ab806d031e093c13680850f9a1ff404984b105860b9c417814d04d60b6c09e82dd18ca31d45d18d15101a1f8c11781d284db0f2418a80c90d061b7c009848b09620b0416182e7029a0b6c13683290c8a20ec21e8c8d10490ca668a84f30e9212ca18ac09309620b9c136c64d0f91093e0098865099a12fc127855710d6195424582c110e2108c30382e4849f004c43281e30c9a207200ec491049d004e23e80b109620b04161801d04da1b4c2698da3025a1ca439d8147062a0b641d185950652063c2578013093e392c2344329898e055c00981550322097410b84af06c6136c24f832905c603cc36c87df1c461e8a18ac26d0da6051c00e84b101620b0c279864710221eec3ea8e790bb109b627b801d858211f4394873b029613142bf86d309a6368c2c885950f9204b440e81470746024c0ec879f02ae002c00e81550fba09b40528c5b18a231646298c5518ae13fc18a44c5829602c4262883a89f311f425744f789ee02c638e80b089ef191c32588b689eb0f94052868489e709c4132881089e31d4c257443384e610ca277c64d0f05136e15482ab0f8d136631f884089a30ae436744c58c8620d2084c48b021112ce25987f104d62022172c00b003a0b92233c6911a850a7e2d5872885230a0430f41ff8c8213620dbc4d1108105662ef82908163052c0a384f303fe13140588641113102c6233849f1bf2131427784af07d2127c26684c7097e055c0ac801302aa006426d84f1081a048c09280b11bb60f442a98371036e11ac14f8eb1039e0792279c467093e07fc2628841104a11e4257814709de1344278c4c700260f5c6ed44ef893e004c00e86a10dfe0c8a26dc4c70026379a25ecdcd02460e6a233c147098a119c25e84c5028e119c00e801301fe055c26d879f105203bc16a8d430d2a1a4c34b86670d9619943b084eb101213bc2e8827904ad13be3cf82d51052125c3b484c70026006431c863d106a13bc05888211b92029c651839f194913be24b83d71042205c0538d9c89d7177c11b44db828e13143208467900e119c42087c111420a8e15482c905450f762ef83dc89b3192c45e44d18c7a20d225ec6410fe507fe26c800b003a0fcc07384bf09a213142e78013028e12f40ff88410f3e16b426d84ef19d613ac07f44ef82ae03a4077882904f23a6226dc79f0026007407e84db101107fe32087c1059207fc4098435114213ae2f5861883ff03b42ec86930d9607fc11b44db81da33aa25ec4c50979136626280df097b12f43f944d588f212ba262c4b10586307c39d87290582131423e800b003a039c0a3814b025a02341cb84d309aa13643cf88350ed202346d8882089b3136432587b489b302342d5847d0c421364257849f09b6192c44044db8026131c6e482c30016351c03c80f30eda36c442844d984d6037c154808d0a5e0b0c2668019076a12ac1c8837108d60f8426c84eb0122136c4358db110b913ae36186db05c5136e23982c303d2135c405888105b217dc3f044d7823a135a26cc11d0ee21ddc23984d786ce126c35244d58f561df444a8db110f1134e00580190da6368c05044cf87a212ba265ce791a8913162628c1f0ff11316262800b003a1ca426585bd01cd132e23e849f095e051c3cd800b00320b04258873b025a0b0c04683910ece028436988031b621fd2262c4350ff512f632088068967098413287f2896318841608db488d3131c0ab84d10bde095a233c80704d62102128c29304a108de0f4823687bb097c1ee445d87721a6a219c1791bed109e49885d511e1101e042890c81e7060c079440582ee30d21f1c4750d110c6e24983bf06360ec21e0c3e3155e0f043268a8687c70f8c5248405156e1c7455a83c10c8e2a1a1f1c3c1150e051c4b082c911e6) (ReplayFast.packedGroup 6 0x15242a387cf0126219a00ac1350716224417582f105de192c394873b115216ac297854710ce11bc1c0801507f90bb613582c90995050e1c5813508e220c43c281450f6221fc0a181d70fc9050e053849b05da0bbc23440f9894603e40a14471871604d460f84ee871718fc23884d309b610f41c584a7091e1eb416a84b0891f10f41c5846f02a2225c0a2864b092d0e2e21e848f0c9a125c0a287ad023a0e2c34886d710f5136e21e889a89a711c421e877e892f10f441341ff858207fc61284f70211027604c809d004111c6238863f183e134c3e18145092d134e16a812f09a511c631f8471088a2302238c50b0c8a110c42b848f05d60bc4177850510e611c432684a90e7620f4297814506f61ef426d86f68a0b0be4282450b888a10dc44f45058c9222e20ffc0410d521bc40ff450182b61cea269c4d30f2913fe31d88b2826f04dc43f44f7872e07fa277c6411165039624583e90b8e039420744db823a1b42237c13508de2244239886688df11bc238886089a7222c1e184d2807b0b04245803d021201041d1831709d207fa267c78502a2011224bc64d1085108e3ff829d826a02143c241c98566368c0228784826b072414e81350296206421c882a83930a7409a814b1032072440f8423078e1daa211c14b053a1dac0a5829d028e1e8424b882283930a740a5849f039234bc41b41c982960a743b5882308461c2c34c86d703910ba61748190898f1624737449785aa125a20fc49f1ca50a760a384c7053a04d420f876f0ee634bc24f84390f01107e14e813505e20bb417784cf108e1e944248d2f059212746a280a7093e1a54349884d0cce199407783b30c6e107a267c29d09b60efc26787a71a5e127c21c87ae89b70a7442f8d2f093e10e443e44c78c961e2409a8853098e0efc44144c78f120b2c4418497028e1eda259c225064a12dc002831287c701a46ed429d89b60a741f184c706e604d432384f310ae1ef444284b3076e13ba279c479095e117c2de854f0dfa15dc207429d898e11e414e44db828e0ed41f184c709b613bc60f86470f1d13be1658497183e191c44244db983e191c3de43e387c6051c09a84db0f4a21241658137814e0eec09b44db878e0b2c32084d38f86125c44544cf8592125a266c311061e00142c544c7828e0b2c26382ef05e2133408e8473093a1a243488135087e1dbc36b8848899b04d421f87a4898f1eb409a884b0efe0f1c258c87b092f029c09b43e38c821e521d4c1b502110a6624e86d0800f0a640038312826b051c1f183d7026a1edc32583a887c70ea409a82eb0962133423e84c707c61d943d382cb0f520eec32587b70da61e6439d82ab012614bc1be86470e02125c335874905c609ac3ce43e3826a12c41f184cd828e1f0a263c47b075204d425784a10c960b046d187b6898b063c1b144b18c820ea224bc1470f79108e24c82ed05de158475343e3894213e21d4c14b026a07260a387a0826f0bb4177849b1bae04da09ac135093a0bb417781c9076a0f4442f84cf0ee507261f1847d026a12bc24f83a9039210d443141c9875207241f1847d095e127c21a887d02a2127416a82ed05de029c6a286950cce0eac1e2843511390ea60e483e308fa12bc24f846108be04d424e82d505da0bbc21180a71a8a1a5434986670cca0eac1e283a9097a054444b442390be12f443d43a9893a0bc4176886310c203bc21d841f10e6174413641c987c604d43b9814b0ed6192c0a88788826b0f8c23e81c9095e127c09a41c98962190c2bf83e30392127431382eb05de0ed43bc84970f1e24241d484230a5e1c1423986f906f504d61f181c9026912c61f181c9096212ce23e84af093e04d624e82d505e20bb43c080ef1a1a04d434984730cca1dfc20f8c1f0bfe1e3a258c3d70f11125e3b5864b0f1107261f1847d03920f5c257849f092e029c43e849d05aa03bc09a84730961125e24e811d19ca1a4434a838b0cce11cc24b887d096321ec60f843b1109125e17682ef07760eaa0e4c373093a0bb417784cd092e12cc0e44497814e0726441849d07c611f408e82eb05e20bbc32586431046221402c8749023e16ac3fb887b01be11cc0e443e3892e0f8c1da83d107ae12742588641098d12c631e886c87c7115424b811d05e20bbc24e84b101de131444783e30d2233943c080a710f9131622a84b101de127416a8497023a0bc423c84af10fa117c23084d3049e13143c044b1893a125c16a813508ee11b4257845f08c212c40a584bd0c82207a269c4bd10c512c624b849d05aa04d423a814b0961115624f82c2826b047417882ef08aa1a6409a4497892e228c24f84d30585136624e863889a70bb417783b511161e5424d84cf814e12ce1d5870b0d32339224bc0ef092e0bc417682ef05aa343434a86930cce199420f8637111612cc1d944cd899a133c43683c50ee5133e1dd83b90f11133642f888307961de2263c11d05d60bc417784770da21bdc1bd8533029620da262c6991a8912fe23d84ce8967029c3ca43a985da0bbc1d483ab014e15843c444b18c82209a234c5c50d2a199c2b683b288471e5408f877e8837128c35041c582f209e416c81c5039d101e20380a9014a262a203ca29014e252a1e4c5c30c9a170c31f864515fd0e96042893287170bbc1788688871314fc173438387a60d8a1a3c1951c99))))) (q (q (q (ReplayFast.packedGroup 6 0xf0c1e7858b8c7e2d6a2c4c35906c200e43344585814e28b22c0c0a9130915de21e84430c7e2c4a2b9c63f129d08ae3a1822a8ad3077415f4137826e18722b3c0a9014a26322aeca150c9e284a2aac63f15a90afe0ef82be8aa7193431f854f887a2baa2a5c63f14a915261a78343186d151e3268546857f193429e864d0a920afc2a345498c9a192421e8ae68a8f18fc3248afc8a7b19143248afa8a4f14f429389668a7b029c05489428a6b0d6401c83608a6714341b0452b87d210ac0348e528a4f02945044523827e12062f384808a431924491451b887a265228cc8db0b8a23ea28bc0a5014e288a28acc87188e02e466e450b864e0642282c43d12490846150821089df0dbc071433789ba0cda152c45907de0a9226dcdf5006e0d7a269c3ed085d12061f4833d026e0c2c24044cf806e042204dc333109e039a04bc097013512c6222843d168d125e31f86491355123e31f86451271113e31f864513590ff631f8649126d0dfe326863f120d0cce008800501cd0bd610a81e3042a052c0168299008a0bd408f843d0c922d8217ac6450c922dda13dc0930cd909b62b5827b16e5085601683fd02a200b413683fd0da60a6410a82f5028e0ccc1bf844f0c8e0df4599444f8c8e2d3a1bfc64713cd0cce323899e85eb085413683fd005a307c0a3871d0e5216ac39d852f0da60a6416582f506660dfc13582ed1a2a2c8c5a186db0757024c06f866c86ff2974531837d812613da199c2cb096213fc4da42f592f6261c49e89531322024c1b383bb04d611cc17a837e842b00b413683fd0e7614bc3698299159a27140498ad906ce0eec0a3896b0936029c36b82150d221a5403686f90cce0df41d582fb06320ccc24743fd889e0a64016826d09b60ff424b899d169a0b24269868f0db2133c5bb82711a2a15444f244cf8e3a154453982ed13c9113e32583fd95de136c136802d0532133c1608aef0e52307c0a386330b562b8c4b5852f093a0b5456c83c5014e36c46a285611a1e023434886950212019c333873701b60ec41d7858f0892113c026c04d07f9136e26d84ef0a0a191c5bb44ef89b600b413682990a0a2d3438e8a730552051c4ce82c91a8a1a3c27745058c96136a27fc68f055213be1358c7e857f0afc64644db85322bbc566849712d62b640b7c0a709361b5c2b0816e899f190c5784497828e09b624b802d02a209b45768497005a0a645978b4b099e02145388dab13c6024c16582a9183e1cec5af852f08e61ce4380866b1d0d133e3238b7284db1934016864515e2307c2e0409b813600820afc15f02c209b2265c5dd02110fae1608dbd191a039a070c3eb01c1125e24b8aed0c962dc224bc64d0c922bba23ac5c915050e0e28785f8850b182c55642498492169c2fa426d8996133a0f0c475128d00b601681e104da07645bc426d805a13bc3258af283c300b451c829903c20b1c13689a10386191c34a868f16f61aec36c8b510e62242c2e8828505c6097430e426d805a07841c182ef094234bc3258b7883c300b451c8af3092e26841368b5105ca07844f4426d805a2bcc24b89a114720a640e186950d0602941c182ef16f22d4405a80b704da38dc1e88b16870700b414c84ef15e62cd41c189a109b628e43258b7916a213dc04981d513d1136e016838313420a6426d8b3489ef0eec053847089df052c17744db83861a5433381a716a112c6258893c89a72d346a2899c84db01c46e741f984da3a4a00ac01503f1133e00a871489970054330402d8c8200b2258c6d713b5129e0498a9e892f0524177420580e20812247cabf07ae0d72016c2ef029600b223ac0a5014e289210acce50187085406144718d0a3392016c38b03b200b2237c0db025500b6177838b005a0f541c1896b141a2b64697846905ca2712234c54b013e1bca016c38b05320e0c4b58acd005a0b5456c8d450d221be46a081d5138900b65668299070625ac50680a515b2171424d86950cce00b46f7442386b214346a3438b8c7a2bba1c1c14705dd0c16180838285df0c145ba82ef0c822bb2182c63f06090e0604685cc860b0bbc3268af285e30b1c0ca8d051a290bbe0a2814d05320bbc17881e100890bc617881e105df0bbc0eb89e3133628d41728b4a85df0bbc178c6490c7e2de2177c1db0c7e26844f48a3905ca2d42175c5950e75087e245821e85330a64177892d05d61b4c494864b029623fa175c29911aa0bac47f864b1252051c46482f103b2237217ac2ab0e0219ac17142f185ca245a177c64111fe0bae0a58299924e0a6449686451256193447f811f087a247a14ec3670b8a02ac2b68676853318fc49341ad835a383a136c00907e103860708dcc83a70c141b141c989060bd431641438a9e09b42a1853b026f179c2f182e6826b074c23585270e2500561c58135002a22b409b87b1028a050a09bc38b026a005445681370287191c4184137826a0e2c00a88ad09fe04d41c5814310ce1e1409a838b05aa04da0a1c38b026a072200ac38b026a0a7445980150f62050c448842308ea0bac17880df0b5a0ff414c870c853b0e2c09a84cf028611bc1c5813510ce00543d88891053a0a6608e82f105de0a6214ec73b0a5e1ca42d582eb05e20bbc37b870d07020ff404680db0211005609a838b028622440a2829d10621e143ff80df0c8222cc00a873b008a) (ReplayFast.packedGroup 6 0x5dc00d823b0ae500a601482088037006c324816d050217ec0b481e3004e15cc14a81fd05e905b60f180270b2105a60f185e5004f009c0bb84a504fa151c1608c8d087a009c0bb864d0701009e013816d023e05a42b98551087a11120b4c16d004e047c0bb814502d2192428d41698c9210f4013816d03ae0a0439d85730a7e05c439484e7023e05dc22181c30e8a05a20b8c16d004e047c21e834c82db05dc0b685691bb105b60bb83fd078605dc0138281028a125c15981d70b820b441fe83e50d2a1aec0528195038205b40d084910ae6122410584f500da0234096819118d60a42013c1d702ee14c4013814502e1009e0bb80270ae615442e2864905ca33b20b4c0a505a60ab40ca816903ce07a41e081c105ae0c7438d444582ee19244f0444382ee1924518434d82ee1482061c0a7018621a212fc25f069905de32781e30aa615cc220844302ed11061e98305060203841ac8061013a0e6c2778e6286ff0dfc47144378b022512202ccdd0826333a07fc05f01fd0d361548e0c852b10d41a64255852a09521d3c3071a8d0bde17b86f287031924573423b847617d21b6c64714a508ee243823a829f126c1d340298052053a15dc6b909e509b62b5826c85431674220427d847638720a1c14313f1092626d80e6829f0a84124402f805e053a0fec2b51d1218cc0e6c53f026d066e312836d0841060e69484151b31036625b8d64801b003406c401b857607f400d84a503ae05320bbc64d099d0436202818302ee0432072c4590dd9022e0cd808a812b12ec25b85f8803710dc17a81cd088a050c04a81430a96006c35880e5091e12a41c084f481cb02d400d86b10a0a006c358858504fa12a400d86b1092215dc05282d107a6331408c8d0e812b15a404a8dd905ca162a04ac01b012a039432d82e5096107362a5844f0c7e006c04a81cd087a2662227c4450a9605c42a5801b0d62113a07cc32701f10dfe05580a5123901fe03f802082870dfc300857306fe050c358865486ff11141bf81e30c5e1702222c54b1a110dfe1bf85310ae61ac42c9437f8aba11141bf455d8ae637142ae86590ca5198629388da8cab19244fd46018c7e27fa0a1c64d13ee15cc3008095028519162618e608b2319242c845e58c9218fc53e454b8c9a0aec0a285f50ae605442a544758ada179216ec2dd08e9153e2ef8a86890f151c243865485df0cac30e42bb828a15cc17782bb090e368c32a864485df1934177863f094a0f240e6854e8c8b19142b9465b8576154404a8da30b8919563a485468ca7194c522464f82a215ca322cda3047518be3a484870ae5152616886be89c718bc2a484e28c5f0cfc1a4834b1871188e6228339187d186e02083128c2b355c334450780d203fa173c50705cd09b6136843b1ad5094614a82508c23176471a8012853b127414e460d85a625ca303c7451c81092e13587230b7100ee160848b0e7e00ea0d7c1af0495180e23c840e846b08d469c45c9889a2c520acc1e902b1138e6c78345188910160c1840483130624701414f89c6053a2dfc435165916e613582a905c5165615582c705c516463228a7a8b1719242c54573803610dc17a42ef894a10dc17742358d2e1d8411a434d94de047c53d42dd8b92174c54441fb8b221cea00ec94d0ada263200dc4a50b2a180c2b985f10c4215a4251801d05ba181c394873b09160b042dd85bf0b62018c1a682750b72006c0fd46078c0615cc11d442988521862301c1d9003917de2e88dc2803703ec00d45c58c8a19244f84595894a05342b9c1d7003914f60bc819088cb0b64712423b894a08ec29e41718c8a1652013c6450c7e19245c1401d803a009c23281710c7e288408f843d143905c6232801d004e15cc0b8811f0c9210f4518417188ca15cc01381710629170631f8649148515ce013801d0c7e238c2b489b3012605142b984f71459119600e84650a6319142e0401d804e18fc3248645003a119459f8b3d023e10f4596401d804e051401384650a6215a42e2811f0c92146c21e8521003a27822e2c6450c9217144f8801d135114c62b486490c7e0ff44f9801d028a125a232c1e3004d07d62df81f50cfe09f417e85e70c3510ae1698530856f05144c140f981f210aa0b9c46502e5084615b821089d70b3c27545f18a8e38222e5c3531aa510ce16c843282e7116c0b944eb81e213aa2aac2c70592252a267c63f158d111632c865b14810dfe2f88a12804f193401342bf82ca27f2013c027057e18fc57042bf804e155415f802706fe18fc50a83471399050e31f8a14804f0b040a18027191a10f45654143857e17dc2228143099e10f456b44cf899e10f450544cf887a172c1a389c2888b133c22286018c8a284a222c2bf197211141a389ca8bef0afc0f245f58c92294a2f8c65514210a2e06f828a8bcb158c56e44cf8c8a2b7a01fc0351c4100ee0b5803f0076042201ac035099d123e0e6848e8a0b18fc28245c791c202ac48d45c58c8a192449a45c380720c5a289c3210bce144a2e0c649148116be5ac856d1481165632489a88b27111431f8a448acf159c51580a712991616322863f087a2dba152c4310856391c1f482a4879f1c4c317848318c1014e1f48052806f0fa401b83cf00f100de01c803708190f3e02f80610d4103e60c0842c816702942c24009802e002405980f88787)) (q (ReplayFast.packedGroup 6 0x16ac39d852f055a09840f4810901b6083436386b3153e075c353414388da15d40df849d0d6204740ed81f5028605dc7078691043e06b42a386ab085615ca0d6c21f0d621b842bb870d0b0105de356865b0cda19940e186910d5e36ac39d85310a5e05da0a1c1f5093a050c3568573084e06b20a1c1db03ea1274358811d0466383c3488143094a154c215821f09e5050e01985d502861cc424842338cb619b40e186950cce069c26d41f583b604bc0b280850c9210d414c81f5084e0d320dfc1d70c9e03b416684a9010a152c0f482610bb21a4c3658233093a06b42e880330d0e187424e86a10c9e03b416682810d0e175411b86cd0d961a5c3ae8139037e18e2109c49d035a17441098610858f0b1c2b4446d83821a6a1bfc0df03d2098410686c10e061b42143c4850c02164c34280850ad216b406f846d0e1e19540f482af04c208342448591050e14e428286c10e0617c40ea837e8e1f0f2438785c508b231cc6fc470f890a182e21a860086ff1b4425342f18a421a84254859306fe13bc054856d05e112ee3058ab481e303bc078895c837712ec0dd470d89220d1c0a147098d36192c38447058d361c1432589048e1718ec56a47098c7a241a383c6430c962b12227c45d089e2b1a382c6430d35169663c8c7518ee31ec64085a518f91bf6132826b0cc90b4e16582d3094d153637e858a871315341c4470187ca141237fc6ff1aea0d246bb46ff86860cfc6bf46fd8c820db237bc0850ad11bd668c810f18591bb63208b5a8c47188c1a58349066a3102311c623069e0cec6ca44e98c962c7214dc4e905351b9e32089aa8b7f158451544978b7e2b440a584968b7f1b9c59886410c8e2cfc59e8c1f0b7d1b9e3768647167a307c37346ed8dda191c59e46ed8dce125c596871d0186037c24b871d01861ca42d5814712fe18442478a9c8dcf190459f45bd87d216f427c8cf903091a6e34d86e7028e2332373c69b0dce1bd2073c3e907de039a373c6e70c8224da373c6ed0dfa24d416086f705321b9c48187290b56307c49180df0c22123c47946fd8dda191c48146f78dda240c21a8923191a191c49a46f58296240a373c0c30dda1b9c48146ed82961a6a373c69b0c82191c49b871d1269181e13f861c89fb13f4303814b1391181e4f28607086a2782303cc1f0c8227ca0fec1d703c6052c0fe42d185a202943038d708dcb1b9408c811718151b9660a811519cd1b5607780f112c1079e0e081e6896305142ca86ad0ae61b5425886e1893a17dc0d646d5828a00cc2ca428784c207a42d6828681370b6c72e800901351b460d384ce8d7f136c13084908abb242c26742b38aba09c413782b28abb16141358553010a12c413886848537010418b40c38aba030c0a389568037006c14d44278036109a35cc01b196d068e00d81a28d5b006c47846ab8036237a353c01b12911a8600d8a3e8d37006c497468780362e02342c01b120119fe00d8b248ce7006c59c466d80362802332c01b148d196e00d8a9a8cb3006c549465580362a12329c01b1561193e00d8ab28c9b006c58646498036248231fc01b165518ce00d89928c5f006c553460180362b922fac01b145d179600d8b668bbf006c5b445c580362bb22e0c01b12f916ce00d895e8b3b006c4aa45958036232a2c9c01b15f1164600d8ace8b17006c560458580362bda2c0c01b136d15de00d8a5e8ae7006c473456b803629b22b4c01b14a1157600d8a748aa7006c53b454b803629e22a3c01b11ad14c600d89bc8a43006c4f7451b803624fa282c01b138d13f600d89ea89eb006c4ef44f3803627b2277c01b16ad136e00d8aa0899f006c56d44b580362462258c01b126112a600d8932894f006c50744a5803628f224bc01b166d124600d8a6488eb006c5aa446f8036269a1b6c01b163508e600d8b18840f006c48641338036285a095c01b139d030e00d80c314f629d40a5836c8187006c474849d14ea11fc23a8411093e12bc0a583b514a6124452480ed04ca176434a86930d1e199c36586d91cce26e415e8a67014e11bc19683d114c204cc0d38def09fa030c65786f50cea081c31b82388187030c095808d01b61b3a237c01b11d229d423f84750296294c2488a4904ca176434786d91cce26e424f84af14b60f6c038846f04c5124623a848f8bd6121e13c861c88eb29cc23a8a530c8229f41608c8d086a29ba23ac01b029629d222ec6470c822c82227c63b15890a5658f86411585096614a863b04b1111634b849d1cd1110e4b8863d12d90e2e1c58af2801711f4005404786ce011c22e443d8cde187221bc01b16762d5c1a38a3e87fb006c320893287cb006c4d243c38036271c57c8acf1ab6283a041c3ff01060282100c01b04010e9664e85948703006c3238b1886ff006c25a434d8036237c465873112310bf624580458036011214ac2950c8218f457d42959706192c57f42598c86191c57e41e78036079a0adc48b0e521cec630815b0529011612c804485af006c1d242c780363a92042c01b01090ace00d8901010a294214ace1705f90a4600d8aaa84fb0b1c6a68d70847711cc39c41fd8036011446f41e78c9624ba0e0c01b008903d607a85df1955041e08385b282ef0ab4253417188ea28442b08a0882db10dc463402791a2009c4a7416981660dfa013c0a9014a263a00dc64d004e) (q (ReplayFast.packedGroup 6 0x23dc55d812b0d2e1d8424c80e30c72174c06e8235019a175c2ed86930d2a199c35d86910b1603bc0538815003612241d883b3076a0f141b2836b06d22b0c21a8d2f02ee2af42348bc3137e292c7208081140e07bc1fd807b004a010c659815f02c201bc00a805a81c702944b1858b11ee022417a80ef1576029c00d85610c6e2b0c1ea80e3073e04cc65583a11a4904ce1fd802519a9038e66e80251a510226052801b011226fc2a88ac70c7a038a044c0a500360224071c0e3158504ae05286d712c5038e05280190b1502260d080a50b16127c55d849911ee006c24483c50ac218f43838ac7058206c438e81470e260ca401d89630722179c36b80a70aca0b5434a8a071a1e199c03683b102f60c640c882790549006e07180a502662ae400d8abb06ce029447b83bb140e15b40a7812a803704cc05280891586006c0ea89be803702940998abb11ee038c0448ac3157211fc049813512c61b5c34886f91a822b1c08382c10e26006c297823b157904d60a380e28267052c071c0a50b1602240f1846c8113038c044412b828e258a071c14b014a051c4b188f7157205bc55d40a58c820294095897901c627540998a1905ca2c2a099c0a50c96076458f40e3814a192c17081df0529029605280e30256192c05282e102a2154448789d112ea191c06e81a305da2c1a095c1470149038e071864701b90296170854d0106041c1c040338c12183c2ff8da48037006c0a58032803700cc00d80dd0c8e190c22789bf0da62b0a019c01b01ba04ac0d782070906011200dc49d01ba006c3488033040e191c32f858b03ae04ca019c01b0d2204d40da401b86e6037431d81bf0342059400d82070c8e024c2c5826f006603340a981091c7e04bc00d82ad040e1abc16a811d04ee075c0998e31014a06540f681a5040632420a9c0dd06e6059400d86470b1600cc066826f040e024c09183d902a609dc63d41658296037431d81bf02ca191c3578a4b11ee0ab404987070e762b0c2978a9f03b2281a0dfc36d036b052c22741af8c760db209ac2c10c42350c074848502ea176417a80cd093e0fa420f85ed026903760d780dd158906be0a5823881bb08e406e814712ed0376274845d02a2037448840e38c96041c07141a38e3a041c061864b149505de22c8d1282e7127c2784155984e105c60941438a66355a083c6270afe050c00986d30e3a054439d8729028e307c0a5853b0b620764160862105be055408481b5033e041a0aac5dd035d050e39d85430a760c74243413d8c2a351a075c2790c3d039e13c810081c70b8460f8b0f086a08541ed81b081bb2c0411c82e109d2113c36989d3012613dc58440cd819a29fc0a5865881a30d9c0a740cd81a203344ad40d1828e1962066c0cd0c8e034454b40cd81c6037406640e38c962a5206ec65907aa1b4c5458a8d11de0df44dd40d18cb2192c3208a9515320aec0d88a8f086a2a42066c641153100be1fc802e81830c4c35e83108153190400940898afe020e0e08206809f393c027408181d607ac06e83e70cb901ce0fe85650969019603280ac80a719045b7403f8cf6004a01ac64709e5004e23680810286004c65d86851b7a1ca46d582010b561a1435682c5197636f460f857300a61922009c143010200d4245804508da004c37b85050caa0ab401f831502a21ca460f85910b56180421a837f087e08542538c6f0b1500fe282803f03b2129a01fc6550b0a17540ca8155099d004e236803f010a080423682cb002601cc0f48089011a042406d8082811316e436f868301820454041c29f049501ce323865280270b2c2dc86db04d6054439d8729183e14bc2d580130a62196c1d5862e80271ca42d5873b0a5e307c0a88315059616e436f86830db61b0c35786d90d92021400980db01be042427a863f011a08142758bc100e6085463785f4807f02142c0866504ca399c36f8683007e0c540a88c1f0aee15ac01e8093040a10d4062801b042a0ed46264035828611b46d58034807f021416340358286020423687290b56053404282eb006a0c540a88c1f007a020c01f81d90d7e06b405481a280e719342c5801b0cb20b2c0394083898a07640c782d309c619342c5801b0cb201ce100805383d205da01fc03d0c3a179c28682150dfe162421a864c806b11b40fd82eb010a00ec1598283006a0a442f98d491b06360426e80bd1866061c6b680511b0e083c1c9832d007e35f201ac46d010a00d408484a308da0bac39482c109160224039808300a6056a041c621010619a406683ed0729020e31082f9010502261608621011207fc0b983fe8113014c15040358946021414182b305d61ca4160848b0146188409180d1006a0a8435480370b6e02246f18db91cee395428680bb0b4900d606884a30582122c31080e3006a039c09e8c4d1cee0224719842e827b039c20485cb1c6610b2071ce1906c639dc20480f71be9022625183e90a5611ac21780e3027a022415341ad899e02a4253417781be092a0a1c08108da076416b81df05e102060a18081028a11ba040c143010202140a28594810311b410f8080815f1c0c0d34081828602bc04081450b6502be0a2851a8103050c0bb846d09621ac4057808082ef05142ce40af812605142e040818286051423686b1056a188439d87290a7605dc2ee824503b6020405741778e52) (ReplayFast.packedGroup 6 0x1c0c23a801b0b0a19040d3868702a21ae204dc01b03b2070203fc647008a0f2400d81c102a207641084045828a016c0ec805b020e01fc380801b05a60114021809b1a2a1b6435b81070c8209ec350404580b6076416981d9094e011411785c5092a121c2e881950d761d7c0db8638813709ac0b3407f83be016a022c05b028a00260218009008a152c08382c6808b010c17c80098086053410682db008a056c083828704f20764136821501f639742f58e990012026c228825502fa01fc096426d808a182a0cac1d9094e006c0ef8505032a15720adc043029a0b3c1e4810904da128c0ad42cf841a010c0a6826d03b2026a108c2fd062501161088641008a041c0ec82cf05a60b8c0ef83e485c7006c13582a905c61b6435b827b832a242c277404581be09ac154801b0792054424582c1008a18c439d85ab0a5e0b2c32382e309e619cc13d86da859f041c0ec86a0842319042ef8107042108362bf80130c8215fc00982af00860bfc00d86010caa16b416781e901be083436084cf0d6e076425381ad0ada39040ef85048423191c2f240d38806034a0b3c6410a950416082821102cd0cb63148938865301ec70d431b95d22dbc3288b6a862b1084337430b8c36100406ec4b701ba003c6ed42bb8656371c12942b38c961b9a142c4b7074d03ce32180f281c30aec14240dd89720c2c1b8408b83c60702043c3d1060203841ac810d00c201dc04e80210736021c045403587ae0f4c0ef81e301ba0f2400d831505661cec29781d905960c6c01a8d150db206541d286b70126242c33f431b8c8e129218ac01b03b20c4e26785910a0a0d1c25340dd820e0f5c1e9801b03be078c06e81d9078503761e983d70036077c320810701ba148217fc6fd0caa09842b442fb8932029c33b86d685f319042b442f19936045460441838306105c2098d2285db14cc757808885d7333c20a8ca485cf312c11b8c3c85c330ec11b8c4885bf2b7c053896e85af0b5c66b81ef19a10b5e0ee81f5199d0b362d385ee858b07d40f58d90858718f424b42bb8ba612ea15ac21706650a9624f8340846305dc0de405589f608c42fe859b0bc21d1c33a805485430eec1dc869a853f001474942959a56161c6934291845a1a6a0b4c38b0c9605a2141c14b003509de0ca85490e8a1832125c1190746043211ac0bb017e300a107c20f12d2052c319420f8c8e265c3258995020e19044cc41b78ada133a0bfc01b093e0a640bf824b11fa06dc220820083930f441cd41b785221c120bfc8f90036127c14c88fb0942230c13b824b11fa0a0c1488107120e0a5447282af02fe0ed410781750d221d3c0db85ab039218aa0dbc29511ca006c24f8299049623f425088c302ea1a4c36584eb11da118c22b845f0816180c30f8619060e08d4092831d1c7a14a42cb417f84ee0a440838907052a239447c824b11fa0a0c00d88fb06ce127c14c84a1118606dc46d80ef053e05fc233429f8a7207544694295849623f422f8bc282ff1d3c37c845708be0dec0bf82fb0b56102a148c7090496307c47e428388ee307c4834277920a006c24f843b0531072629781c90b2d093e100829884970fcc00d849f053210d447e41c98036127c14c855f0942230c16a848d0392092c2e886390ec21a5c0ba41c980361284461849f053223ec48285d30e62236c2b7857103920292125c01b0942230c47d8107120e093c46d824b0e61093e2b78571067a1862125c01b0942230c08e849f053223ec246855f11b6146405586950d32199c12588f90dd20c04100424b86ce093c20c83b2846b006c125849f0532157c0a388c3046a23b424682d502ea1a5c3b086390ba62414137c5d1090d092e161801a848b167c173423b990610546334239865a147200ac345002908de1a1801484670f1c00a422d877e005210fc3bd0029083e1db8014840f111c00a4205879a0052101c34b0029080621c801483fb0cec00a41f5867200520f7c335002907b6198801483d70cbc00a41e7869e00520eec3490029013e27d804e81b30f4c06c41db8552092a0dfc6470c822d020dac1bf036a070e3238641148906fe323864116b906d632386410ada26b411689f4835f181408641698c822de208fc215023e00b2013c169004d069619f801483470ec422583ac81c7038c37a41a1887e00520b2c2150eb200b20b0c5e309a5057e1af808907a20e8a038c0710029054e18d80148163346c0878c2e80d7144403580b0829f159c2e388ce826b32440858ca08233046408886e48267158c2df41198dca042c0878c0c81c70464071412b8256042c08a8c18825733a40878c0e821b138c1b1801481e7192c4b740e382223062000c00105fe13941c2834081bb076421b40cd887610d457440a5814a24e43238906814b18ec3208904807f15fc01f408986c2188c00a408380d202b2040c4090e5101ce1ae80f3002901be086801480b7070400d4043810a006e00d868507fa006c3428cbb020e079a00dc1dd03c6151c236814500e6165200ac01503c6020c0a58015814a162c0a3808905ea029455d84990b1623dc00d896302560b5434986970d961d8400a85d10c7210d42af8561157a2b0c1ea8151089e34bc22f8bc3149613ac066831f0b2d005605288f7157604ac34b876112c60b5404482f50932038c31c8413014a022417a896305aa)))) (q (q (ReplayFast.packedGroup 6 0x25601a84c5009d00be0178035010900be01a8095084600bc0cd82110506170c0a18316805f396401a859703c6108c04a8107009e185c2fd8101016a08fc0c780890a6617e46e484c90b32003c00886e3046209bc182827f031637d40958291005e08d4628429197fe02fc627426f83be156a027c1070bf600d42bf861d0e8604ec17c814b005a1bbc72c8383033614cc28681e3020202d40c68023047e0bac1378291082a334466084dd009d0a4620a8cc284df328c6548ca7066e327a11fc23f004d090e0858d1a82b319040ac88ea8137026c6d580a4847f190429342338c8226b2112c3bb014906a60d4820d8a2a02ec05f8c0883532ff408a8c628327191c0bf4045876a04ec17c81b305ea12541da813b02da011456488fb046604440838147029605dc570896708c611dc0ba82d50d221a4c34b874f0d961d840c98bc3050a293c27582af150209bc31c855f0b2e14bc31585ab0c3e1864207823f04860c740928d34832710d456b411188762b7a022c2f502da0b2c088820d0cc61a4434786af0db2191c48d8b270c822d743108dab05821cec4ee852f01260aac68a8bc1035216e40228a2b03261194534420d8c8e07f60a3898c822305b40838147022206c6320898e822305b417a83b502ee06c45e18107022207be13582a28363041c21a8641169105b60b681e103de06cc16981b1169a191c17f8c1f086a2d120d8c16d076a06c20f7c1b30c960b4a0f0c2a1052203ea0b6c16d054207840d986ed05a507860b682a10796247432881b305a505b624b80fb078a18f45944169804e1904293817e82cb365420a8d2682c718f457040ed8daa2ab4076899c81bb03740b441458c822342088c64114d50376077805a8183145c0b6400783c20a62002c425002a143433780071bb60014060401581f20e1418a4007861618d2001c325044a12dc14f40018402000400180151b3607bc16280071b3d00560fa823703ba36346cc800780720d5c03c805f086200b409081648007000c62181f51895000e0fe81e71b3500061038201000201b403881e7022a00540878311053234b46818d91028a010435483510c5a10a46d2832d0005000610380dd038204441888c4b05ce001c000838d071e30846e8800317fa137c0b18c270d3a13ec263411180c2172c74a820d022e063c08882371b050836681823719fd03763028201005a085410686a306220b9c67882e8800f07045d082e7062606b41f4852b08d603740034313899a0b9a188c3111b3e079c623431183ba080c62541119af2044408b8d211be633fa022c04515be09a4540430f8c4211aa0e5ca111452252c51b81cb14610bde323898c85c7190c56f41eb83d60b8a004c07900be00220f6c1ed01ee12ca0f6c30f04520c4425b8cf7011100de0e081ad006d07ae0f681eb1aed07b618c81ed05ed0b8e1718d7a861b101c34d42ff8d36125c1dd8b5885c708dc6b9417d82fa125a16dc45b029506960d281dd05b5069617181ef034a362a171c2e31b1d05f631e817c85fb2ad43258a8885f307040a542f783ea35ca171c1eb1b290b6e0fa82371b110a461e28496843f087c14842d385a603ec24b83c515910b4e169869b077223ea169c3cb07762b72167c1c101f2052a118cc5d19b602fc603400984620022043c087001106f60de80088393072400442a5854a0022035c06b0011057e0af80088033006400442c78c060022159c6eb00110a1e25f800882ef05dc00440c1818200220b9c17300110a0e26a8008836306c4004427b8b7a0022136c4f90011002e005800884bf107c004425589a20022117c323001106160c2800880b3016400442278d9e0022108cd2f00110836484800883ab38bc00441c1893e00220d6c4790011066e2508008828f051c0044149829200220aec3d5001105361e88008829712bc0044145895a002209fc4ab001104ee23f8008824311f400440f988f6002207bc13b001102a65f6841317ed02764b7863b12e1022e0048d2f07aa0bda042c455001101be100821480b70acc221404386be01ba01fc4170216304200dc06d0241002600d808b029a016c0048043007d004e211861c8013016c2bf814d0086004c042809d0caa133c0048568813b053402d857f008602a2004c05b020e051404e86d90012016c0ec81df04be0f0a004c09d0cfa016c0a28009088201c4116864103b2052a04ec6c90e06016c0a2822705fe13ac04e86fb0c8203dc2c881a71a82129c0ea850481ef016c0a28009088201c411686810dba016c0ec825f0295027602d81450012041c01683e909460abc24282270d8a04fc06d840f081a16ac75a815d03361104186803703b203e40c8861701ee14ac010809d06de37720cdc05b028a041c0cd413f8d1a016c0a28009020e00b409f819b83b2077c32083c2827f12142208071023603a4291813f0336106a0a5c1ad018d00a61ba80288117052c04541b38296078c02d405180a206ca0dbcad70c0215440db8147041d06de47e8acb0c021b4c0b78ae6832b01c4687417d8c962b520b3c1bf0e162b4a099c1330b5d03ee07d82830c8e23e207dc283122603ec48a81070d36192c47c415b8c961a6a07dc641050623e204dc8d90506191c469407f91c20a7448d404584ca09c45524043828a011403f85850036010c2a982cb0382026c25285b90db2) (ReplayFast.packedGroup 6 0xb407640398012085201ac147012900b61e28044801310d402b4001850201bc000802d0112069401c8008805b063c14080010086022c1c6873b004e038c0008043070a00b430b820100b20a943128480800b173c1f8830e800301dc0e08001000a024403081771d223a5401a40918002047c00082ce800b070416d8001804e0f6c07c82790382051c00083e9000a097c29580fd0cf202441c7838500690016000802707b6185c24081850c4a0012000c281004e000430b872901c500060e0818f020609fc1408619019a036c19986a91bfa039414080010c960322072c02700021a6a06dc02707b603e406d839102521c4c071c1a100ad036e01383db01f23744096810905260a5c2e784b71b76088c0e740cd804e0a040f28619004e0f6c0e0810304fe154407b400180e2000431b82e08193068447e405780ae192c31e8aea80ef0a04037402180ee01d401040c1806e2b72029c4350876014c06640af815e2ad41388a86817f10846e540bd8bf602f432b82e2817b191c56e40a9840a087c5ac404b80d238e2016c22f005a012c0d68089004e010c09f80a9017a0e141ed40a98112009c30c81b304b1012e05481e7009502f670b84ed08d60ffc0fc40798a4a01e205dc0f31352191c0604059842a01640164029829a0b3a00ac2571c7609440144007800e005463280bb1a3102ce28a820d18be02f45fe40b1836602160b38085003205f2042c0b10402021410a40b1804e05f401380b1092e18f415b40b1816202cc24e82d501f6009c24b8b290ac2351434b87610bee18e2059c027058502c601384970c8618f45a040af84d21eca03cc4e7048901562648266808b03c40934037806e17ec013813b03660be410a8647022100de01b8107004e04ec0a58115006e00641004003882200640228003004e006404480390af6063c30f40458032009c0d781a4806f00dc0d98ade806f07f4097864116ba36ac4ee891b02a22c9c022809308e207642b34015886a036c08d868b0d1e151400a820e800f001c0a68054802b005401b800680ab005421a800701de083c01bc19b050d005621a801501de051c107401581b610d468c81470366048c1078c65002a03ec56580bb017e0b2c098401586ee0de468b829b1a39001e00380370116001c00a803781c6080c0ee8c2e802b001c08c8201016207d40f38237185630545c88c291ba200543548c230002015461840078342081c0578039000e00dc2bd81b300f207640ff861f063501e60d980af0b9600e40038145006e15ec37881bd0382063403c80b302460ccc0728105004e0792059c26304220792003c20100722c5410a802d0292075c02c86a9000e04d2057c0af046e090c057823703d6018474a8cfc815f345c0858cfb1d2a01840f5408b87b6009e0a3802680ff26b4320896e806b04ec6ee402783b206cc01a815d0116009c4a1896500fe149c0598071076a031c057867c804f0324013813d8c8e053a013c1070c82009a064c07f02ba02cc045803500e20ed4063867d0e0603243238981034e2532064c1070cfa1c0c3208983034e253a059c08b12ce0bdc04581070361022e0f182d500fe00d41da849d011606546d585270c8202ca045c07f027a12740f182d502ba00d403883b50416065433089af1436190404980b30192041c341808b0dbe34520abc20105e904f601a8071076a0b5434f407f80fe04f40d988c2827b04f403fc15d01f6078c0aa83b50c8e01fc083815d01f60ed432088e3053a24720aac3b511b60a7447d4145806e08a20a1c6470366149a09ec1450c8e041c467411f821a07b40444115838200b207bc0f70b9d040e26183e302c103de25b8ddb0666098a060c0f312d902566fc82f88117053c1388526809f25bc1688a128033078c00c808b01d600d414184410032088407b811f050a066c2468019020e00d413c861d0ba217a421181d903be355c1d1804f160603041258353030e0252060c5d103361234195818101120256011809502d203040818117198a32fc66383371985040e64a8c97191e0cdc64940c19932045c66540958abe025401780c101b2259c4b2893b02ae250a06cc2d5088a05d2060c97115c21cc450a40958abe0b2c32086390ec21d8c34b866b02ea16e44ac408b803200d413c861f0c3a3aa42f4808b0336084409e408b820e09e4754861d0bd21d0c30f80351bf202540a580d903be076418f808b08c608ac2cb812302520e1c0f8821d054e06341268118812b00d46fc82f9027901460e08d5e807f01ac6e4806904b500be09d81b302fe052a00cc1b3003200d409d814b02fe041c0bb814705f200b432088f511a2099421a81591786249200cc1d9020e00d40178619012a13b401f8051003203dc30385cf03be05042da8596807f00d404a802f0c3213b40278173007d013e05a8451009d01460818101009f07540cd814a807f041c01a802f012a1864276803f1aae0c2426186070b9d00fe01a802f0c32025427681d50296066c083802d009e063c0f1827f007e014420b823f19c1014660d8ca7017a349a01fc107005a00d4027802f012a063c04483270c3213b42fd857f04721cac2bc803f060a173c26181411b92165c19983970352105c0958435022a0304600403f874604ac01f811502aa3074600850300a2011208ac115017a322a01fc10f007d)) (q (ReplayFast.packedGroup 6 0x7645098a33038607bc15f4007801e001c28f4011801e00240038003038208540cd8011020217cc00980f505fa03bc3098ca08027000c0048013014e1c12009c0bd003100460088019002200240018705014e02f2008c01100120b5400180150d2e1d8426c80130266191c0b8401380120b5400880150d2e1d840e08215000610d426c855f04b21c1434a8683001e001c22b82d9002605e40e78209052e08640ce819705761c4c0dd8557001e00240038003027e147c04482d7010e01b45a385a916d5004e0e082150012000c00880ef04b2003c0038cab0026143c7508728802b002416a81c11a7a0852009c1c100290046007800905aa001c00181c1042a066c24685d10ba6004403582570106141c06781f704a60b64099814f199632640f2870504b2044c2a8816d1a1d00460e082150ba6174400482d50006123400880e9002e007409c80130d2a157c333870500422bec0f78433018500860e082150ba6174400780090006192c17183c502de054c569814d080900760e082150ba60066004800303361c1405382df0c9633ba009c637001e07040098214802f070410a85d3001e000c0cd80b70266053c009c41319a500460e082150ba6174400780070006066c52b80b70266053c008841d19a500460cd80b70266053c654400f800e07040cd80b5004a003c0098a570021004e0cd81d90169004600781c1033600940518009000e000c10a8ce50d2e1d8400886d501c202bc68f401180120b5400181c10c960b74171856109b1003e0e0819b004a113405a8007000617cc0dd82d903b2003c71d82511c0e0b340e8816b0a7a172402e84c108c209641e782b30aae0724630400f8382000c2f9819b07ed002600481930012191c00780370006066c04e8dab02a224ec4b2834703b2250a007c003033602ea004c003033602ec001819b12de08cc001819b119e26346d58151128226041a381d91299001e0e081570006003c12c813f0012001c00181c10e52063c04484c5072e042410b82b518c23722007c13f000e003c0a8803d0989003e00380030382014c10a40098012053422b8461073a027c1cc80030e7609640038003038208540cd81d90b2e05042af85a30ce200cc05281b5001b013c4e54009800e000c09f873b04b207642cb818f011214242be84b900a1001e0c7813f021a001c180806e800f04340038003001205b4095808104b100260448009000e000c0e0800d00ca142405681d9006e070410a819b0afa077c0fd8e3f0b9a0154019814f001e03bc03f400d806e04340cd81d9016a00442048035001a18dc1784011833602d40e0821500661ca40a7800d001e03bc00e400f80823292006cc05021e32a2004c0030382118c230845708be17cc09f8089017e14340078ea10bde0b1c2648009024a38f40ec81df033d00260e080030112143475080030011001e0e0800d000e0c041fd8058801b001c0cd81c10202091c11e8241000600342048059007e00441398644802307040cd8507002e040411e824100f601dc084400d8382066c001845f058e38e40348089004e00263948258800f07040cd845708be10340258042800707040cd800301ce000c09f802e8007001c0e080030c0a01241aa80128007000c00382ef0c3e0464204813f0219000e00380090006070409f806b08c6118422b800d017e0cac21186170022018408c82b10321003630e81c10336039c09f809080130704000843c80071ca40e082150006070401c4007827e07040ab8073012a167c00c858906b213b429a808900ae117c0038123072e026439d85cf00ea0034010400780e602542cf8019038216241ac84ed0a6a022430b821500ae066c00186f300f200246de85510076042429f82f307120c740658dfb0312008c0f281b9000e1a6c325817e800f02240368007014200b40b2823b05d6160c015807d1b2e00c46b7402d8382066c01680448143030c13083c08013070410a80190006002204ac057012300bc30e407380ae01ca00cc1c1042a08040cd81c1042a015c09f8c1f08c2117c00c84bd02da060c06e80730c2e0d6468c8409022e33a2039c02f0c3d015e09f809100ae07040cd807b06b202540398668812b07040cd80eb020101ce0e0819b00e6024402b83590606040413c81c10336035c30e8743063a02542e7853f0e75025615c818d09c101ce04880570382066c080807b00e602240a686690c32091c30f40738122015c09f835a80af07040cd807b0652015c09f807280af15ec02b4091812201be0e0806e8123307c0cd81c1020201ec10a845f0032016406b80ff04f23734229801701aa0c1c30e85d1049a0c7404a809100b502561138199014102462308297057a1564296855f01b101de23181aa80b304fc04440578002187a020c22502cd00d60a781430c8e230c0558660805f06cc0c78147006a085402c802f0002043400c812b0082048c03b80dd1832319c05c8435194a015c17684090c3101de39483eb0c2e37ec05984171832329405c8c66805f000400c869b0c9600ba02cc18f000200d4044801902da33d401c873b1a0e016434d85870b1a01140878c4880b3063c0a38001006a00640b681d319ea00e4086873b072e04241f58dfb0e52185c6de80b304f21cec0448d07042a00b421a820f008a0f0406183dd0a9d01162c68294805b) (q (ReplayFast.packedGroup 6 0x1c02e86950d06013c03c802e8013001c2a881d1010e00bc03b836700f900063238000800f00040d9801c800b190c00040038bf600060a38003036600840d98003011e001c1b381b300120004249813b004e00141da80650d2a1a0c33383af00c6000c0184007800204ec013800b000e00ba005c1b30276009c32580048013000c027808e800b000c000896f000a2b4c003c14d040100160018adf00c600e2001c009000e36f409d8005036600042088729183e1cec2dd85b1000610d40db4009800a004432580088007188402c8275006a000c00684ca8013001c6de8001082200dc0a38729183e1cec2d5852f04d600240e8801903de012c10782cb002d00260038dbd006e09ac15481b3000210440448075086a083a003c0070c820022003c0090c9606cc00380050162020c0a3805b009e019414e8695009200b2004c1b3000e0014058814700b60024031802a801306cc00380010926051c02d804f000a02c41b3808300d61a5433383af00ee1a4437c841100aa074431e8018800f001c3258012800f2b8431e80c0800b0004208802502ad00060038009004a00040028e89036608540e6873a8013002400780150015005e14585b8802b001c0d9848f0429003e00380050366085439485ab001236f40a38c1f001e123c1658015041e037c0ed81e90c96011a00ac4ff00c9003e32580368017192c0038005028e307c6de8037008e005c00a80df0425002600281b3001200bc00580330366030404083b5028e0744020803b00ee0342005c009005e001c0d98005183e011423980c101020ed431081210096051c39d8023008214bc01a83e109ad0026002801f001215840038005028e06cc10a8081011600242af8077007a002c0bd85128013001c0028081011606cc10a8c1f1b7a00a45278ad7007e003c2a0800b07be0c842f3813708620974074814712ce037c00482d5093a006c021403f828e06cc014803d9382001c0d9821512ce1274564804b000a307c56b8dbd149e1ca42d580df091e2a0413083f51c1d00a600380050102022c0d98215183e36f401483ef007a002c19085e70862092400481090086017c04b403d80520f84003800501020ed40d98c1f1b7a051c24c803d149a2b2c4b2804f00ba0b5403e80530d221a5422480670cce1cdc0d1858f0e5216ac06f804c807b1264031836712a2083c49d847300960ab4352828f05120a3435a4029800a188409080350047001c0028c1f1b7a1cec28083a9182d0016014803d0046051c0d9805b007e009403882d5000900fe0d9805b00c602c201ec64b005306cc0148013007a0094038814700b60b24002403d836600a4009803f028e00f201fc04f007d00f60d9805b007a02c40418ce50d2a012634180490096074403d403d810600a400381b3042a04ec0a3802700b60184034808b19ca1a5434786830db2012402885b9011a01b401b825504fe123c30f815f0436142a014c1b3018200a404180b1007a00ec14e803f828e016a01ec029016206cc01580c1028e016c02e86910df201540e88032805306cc0608025028e06cc042849900b6013c16a807e804706cc0b140138c82004a003c1b3042a051c003402180460082008c64b005d001e01e8011007200fc24d804f0592015c014800700fd015e01c801100ca1a543338683009e126c0178057006301cc0e88079006100f601e808f0046018c3258ad2807b00a4003808f05aa008c24d804f00fd008e32582e28013307c01e40058012008a001c0030009001e00380a90045023e00380ba8113001c0e54087800e0782042c007043d020e003816c8103000c136405b800e016a03fc195004501f617d802280f7001c644407180e2008a03cc755004501de003817080eb09f40114073800e04ca037c00704b101ae73a802280d3001c2aa406583e6008a031c16f00450186003830c80bb1b5c0114059800e018a02bcdef004501566a0802280a7343c0114051818e008a027c0a70045012e0498022809303140114047800e0f02022c00715cd0106003896c807f001c4d4403b800e284201cc00715f500de00380c2806b000c2354033800e2722018c00713e100be0038496805b001c521402b800e2bf2013c0030295008e01381b30046051c4614023800e000c01381b30e0a1c2413686210242008c07d869b023a0b5424e8c1f0e521cec47e85b108e623ec0aa83670ac2074429b806304ea11ac1f080471a161a2405186990eb6176431c88ed0ba20712011c023004f001c0ad40238006008c143824e804700a401181b3004e00047544027800e1c12011c1b3004a032400380030366008c47688fb0d3615843848dbd04f6239414c81e9038d009600182868047001c0d98704804300dc677401d806e02f200cc00709f9005e01b898a802b00dc5a24013806e2d6a008c03716b1003e090808e801b16840694009845a1a7a003c0030276009c0a540038366000c0ec8010800700240088037000e029c0bf8003033604f2003c011006e00240018007001a076447082e501350036004800719ca1a543338011006e009c00181c1042a066c246800f1bde004c00a808508d207640064015806e009c32081bf03b211a40e182e513e9004e004800719ca12340e082150006004401b800f0d2a199c6f780ef1b5605444ec827703b2287a007c56d086a) (ReplayFast.packedGroup 1 0x1b3000600040a3808e800306cc00280010006001c027849b00de0b54004800b004a021403f400b8066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20981 : (runProg 6 (evenMask 217) (s20981,get4 s20981 0) p20981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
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
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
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
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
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
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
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
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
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
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 54] [12] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [12] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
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
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s20981 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4452,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1311,Z5527,Z1311,Z1311⟩,⟨Z2171,Z6732,Z2171,Z2171⟩,(R u44 Z3060 44)⟩,⟨⟨(R u65 Z226 65),(R Z4634 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1457 84),(R Z5655 u103 103),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2360 109),Z6988,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3394⟩,⟨⟨(R Z561 u76 76),(R Z4854 u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1749,Z5758,Z1749,Z1749⟩,⟨(R u49 Z2589 49),Z7268,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3679⟩,⟨⟨Z988,Z5282,Z988,Z988⟩,⟨Z1949,Z5866,Z1949,Z1949⟩,⟨Z2841,Z7710,Z2841,Z2841⟩,(R Z4027 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4522 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1356,Z5557,Z1356,Z1356⟩,⟨Z2229,Z6804,Z2229,Z2229⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z296 u72 72),Z4686,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1493 93),(R Z5682 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2412 109),Z7057,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3495⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4884 u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1799,Z5786,Z1799,Z1799⟩,⟨(R u49 Z2682 49),Z7360,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3763⟩,⟨⟨Z1095,Z5301,Z1095,Z1095⟩,⟨Z1984,Z6024,Z1984,Z1984⟩,⟨(R u113 Z2927 113),Z7810,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4546,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1392,Z5581,Z1392,Z1392⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z6850 u116 116),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4723,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5712,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2511 113),Z7098,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3563⟩,⟨⟨(R u80 Z758 80),Z5219,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1830,Z5814,Z1830,Z1830⟩,⟨Z2769,(R Z7516 u116 116),Z2769,Z2769⟩,Z3850⟩,⟨⟨(R Z1169 u24 24),(R Z5456 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2038,Z6368,Z2038,Z2038⟩,Z2986,Z4246⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4595,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u12 Z1416 12),Z5621,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2319 109),Z6903,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3325⟩,⟨⟨(R u78 Z492 78),(R Z4823 u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1606,(R Z5730 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2530 49),(R Z7161 u116 116),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3619⟩,⟨⟨Z901,Z5254,Z901,Z901⟩,⟨(R (R Z1869 u108 108) u116 116),Z5839,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u63 Z2795 63),Z7542,(R u63 Z2795 63),(R u63 Z2795 63)⟩,Z3885⟩,⟨⟨(R u88 Z1242 88),Z5490,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2083,Z6520,Z2083,Z2083⟩,Z3023,(R Z4390 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4470,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1327,(R Z5534 u103 103),Z1327,Z1327⟩,⟨Z2182,Z6746,Z2182,Z2182⟩,(R u64 (R u44 Z3064 44) 64)⟩,⟨⟨(R u65 Z239 65),(R Z4642 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1475 29),Z5660,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7029,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3410⟩,⟨⟨(R u12 Z568 12),(R (R Z4860 u72 72) u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1753,(R Z5765 u103 103),Z1753,Z1753⟩,⟨(R u113 Z2613 113),Z7309,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3686⟩,⟨⟨(R u84 Z1023 84),(R Z5287 u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1957,Z5960,Z1957,Z1957⟩,⟨(R u64 Z2851 64),Z7733,(R u64 Z2851 64),(R u64 Z2851 64)⟩,(R Z4035 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4530,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1362,(R Z5562 u103 103),Z1362,Z1362⟩,⟨Z2235,Z6829,Z2235,Z2235⟩,(R u64 Z3169 64)⟩,⟨⟨Z310,Z4695,Z310,Z310⟩,⟨(R u29 Z1501 29),Z5689,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z7064,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,Z3505⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4890 u72 72),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1815,(R Z5794 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2714 113),Z7375,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3774⟩,⟨⟨(R Z1119 u24 24),Z5307,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1998,Z6152,Z1998,Z1998⟩,⟨Z2942,Z7846,Z2942,Z2942⟩,(R Z4223 u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4559 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1401,Z5594,Z1401,Z1401⟩,⟨(R u45 Z2299 45),(R Z6870 u116 116),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4778 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1556 29),(R Z5717 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),Z7123,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3572⟩,⟨⟨(R u80 Z813 80),Z5230,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u44 Z1835 44),(R Z5821 u103 103),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2775,Z7520,Z2775,Z2775⟩,Z3861⟩,⟨⟨(R u88 Z1180 88),Z5460,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2045,Z6416,Z2045,Z2045⟩,Z2993,Z4326⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4604,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u12 Z1423 12),(R Z5629 u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2325 109),Z6946,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3337⟩,⟨⟨Z512,(R Z4834 u72 72),Z512,Z512⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5735,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2554 113),Z7180,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3635⟩,⟨⟨(R u84 Z924 84),Z5261,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u45 Z1885 45),Z5845,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2803,(R Z7555 u116 116),Z2803,Z2803⟩,(R Z4006 u72 72)⟩,⟨⟨(R u29 Z1255 29),Z5497,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),(R Z6548 u116 116),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3034,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4502,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1341,Z5538,Z1341,Z1341⟩,⟨Z2189,Z6762,Z2189,Z2189⟩,(R u64 Z3070 64)⟩,⟨⟨Z259,Z4655,Z259,Z259⟩,⟨(R (R u29 Z1483 29) u61 61),Z5666,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2386 45),Z7042,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3462⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R Z4865 u72 72),(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨Z1760,Z5771,Z1760,Z1760⟩,⟨(R u113 Z2617 113),(R Z7314 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3710⟩,⟨⟨(R (R u84 Z1039 84) u116 116),Z5292,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1966,Z5988,Z1966,Z1966⟩,⟨(R u88 Z2870 88),(R Z7757 u116 116),(R u88 Z2870 88),(R u88 Z2870 88)⟩,(R Z4040 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4535,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1380,Z5568,Z1380,Z1380⟩,⟨(R Z2239 u108 108),Z6836,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4702,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1509 29),Z5699,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),Z7085,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3530⟩,⟨⟨(R Z745 u16 16),(R Z4895 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1821,Z5803,Z1821,Z1821⟩,⟨Z2743,Z7490,Z2743,Z2743⟩,Z3800⟩,⟨⟨(R u88 Z1134 88),Z5426,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2002,Z6256,Z2002,Z2002⟩,Z2973,Z4235⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4574,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1407,Z5603,Z1407,Z1407⟩,⟨(R u45 Z2308 45),Z6887,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u64 Z3279 64)⟩,⟨⟨(R u65 Z440 65),(R Z4782 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1567 29),Z5721,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2519 113),(R Z7139 u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5236,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1845,(R Z5826 u103 103),Z1845,Z1845⟩,⟨Z2780,Z7527,Z2780,Z2780⟩,Z3875⟩,⟨⟨(R u88 (R u84 Z1228 84) 88),Z5469,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z2067,Z6500,Z2067,Z2067⟩,Z2999,Z4352⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4610,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u12 Z1432 12),Z5638,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2331 45),Z6951,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3352⟩,⟨⟨(R u12 Z522 12),(R Z4844 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5740,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),Z7205,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3645⟩,⟨⟨Z954,Z5266,Z954,Z954⟩,⟨(R Z1920 u103 103),Z5853,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2820,Z7625,Z2820,Z2820⟩,(R Z4014 u72 72)⟩,⟨⟨(R u93 Z1281 93),Z5503,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,Z6613,Z2133,Z2133⟩,(R Z3047 u127 127),Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4515,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1352,Z5549,Z1352,Z1352⟩,⟨Z2203,Z6771,Z2203,Z2203⟩,(R (R (R Z3099 u108 108) u116 116) u128 128)⟩,⟨⟨(R u78 Z282 78),Z4666,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 Z1488 93),Z5670,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z7049,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3467⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R Z4878 u72 72) u103 103),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1765,Z5780,Z1765,Z1765⟩,⟨(R Z2651 u20 20),Z7345,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3737⟩,⟨⟨(R u93 Z1077 93),Z5296,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1971,Z6012,Z1971,Z1971⟩,⟨Z2893,Z7774,Z2893,Z2893⟩,Z4195⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4540,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1384,Z5575,Z1384,Z1384⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z6842 u116 116),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z354,Z4711,Z354,Z354⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5708,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2507 113),Z7090,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3538⟩,⟨⟨Z750,(R Z4901 u72 72),Z750,Z750⟩,⟨(R u44 Z1826 44),Z5808,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2754,(R Z7495 u116 116),Z2754,Z2754⟩,Z3830⟩,⟨⟨Z1148,Z5439,Z1148,Z1148⟩,⟨Z2033,Z6276,Z2033,Z2033⟩,Z2979,Z4240⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4580,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1411,Z5612,Z1411,Z1411⟩,⟨(R u109 Z2314 109),(R Z6895 u116 116),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 Z3283 64)⟩,⟨⟨(R Z455 u77 77),(R Z4810 u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1590 93),(R Z5726 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),Z7148,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5245,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5832 u103 103),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2784,Z7535,Z2784,Z2784⟩,Z3881⟩,⟨⟨(R u88 (R u84 Z1234 84) 88),Z5478,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6512 u116 116),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u63 Z3012 63),Z4362⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4622 u103 103),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u84 Z1448 84),Z5645,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2356 109),Z6983,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3384⟩,⟨⟨Z556,(R Z4850 u72 72),Z556,Z556⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5745,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),Z7213,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3672⟩,⟨⟨(R u84 Z967 84),Z5275,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1940,Z5858,Z1940,Z1940⟩,⟨(R (R Z2837 u103 103) u127 127),Z7695,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,(R (R Z4019 u72 72) u103 103)⟩,⟨⟨(R u93 Z1293 93),Z5516,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2152 44),Z6676,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R Z3051 u127 127),Z4442⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4454,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1315,Z5528,Z1315,Z1315⟩,⟨Z2172,Z6734,Z2172,Z2172⟩,Z3061⟩,⟨⟨(R u65 Z227 65),(R Z4635 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1462 u76 76),Z5657,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2361 109),Z7001,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3395⟩,⟨⟨(R Z562 u76 76),(R Z4855 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1750,(R Z5762 u103 103),Z1750,Z1750⟩,⟨(R u49 Z2590 49),(R Z7281 u116 116),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3680⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z5283,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1950,Z5869,Z1950,Z1950⟩,⟨(R u64 Z2845 64),(R Z7721 u116 116),(R u64 Z2845 64),(R u64 Z2845 64)⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨Z35,(R Z4523 u103 103),Z35,Z35⟩,⟨Z1357,(R Z5559 u103 103),Z1357,Z1357⟩,⟨Z2230,Z6807,Z2230,Z2230⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z300,Z4687,Z300,Z300⟩,⟨(R u93 Z1495 93),(R Z5683 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),Z7059,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3498⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4885 u72 72),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R Z1812 u103 103),(R Z5790 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2705 u61 61),Z7362,(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3765⟩,⟨⟨Z1114,Z5303,Z1114,Z1114⟩,⟨Z1987,Z6057,Z1987,Z1987⟩,⟨(R u113 Z2928 113),(R Z7835 u116 116),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4214⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4547,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1393,Z5582,Z1393,Z1393⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6854,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨(R Z375 u16 16),(R Z4773 u72 72),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1553,Z5713,Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z7119,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3564⟩,⟨⟨(R Z776 u77 77),Z5224,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u44 Z1832 44),(R Z5817 u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2771,Z7517,Z2771,Z2771⟩,Z3854⟩,⟨⟨(R Z1172 u24 24),Z5457,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2039,Z6372,Z2039,Z2039⟩,Z2988,Z4247⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4599,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1417,(R Z5626 u103 103),Z1417,Z1417⟩,⟨(R u109 Z2320 109),Z6915,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3327⟩,⟨⟨(R u78 Z503 78),(R Z4824 u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5732,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2531 49),Z7163,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3620⟩,⟨⟨(R Z906 u20 20),Z5258,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5840,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u63 Z2796 63),Z7543,(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z3886⟩,⟨⟨(R u88 (R u84 Z1245 84) 88),Z5494,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨(R u45 Z2084 45),Z6524,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3028,Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4482 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1329,Z5535,Z1329,Z1329⟩,⟨(R Z2183 u108 108),Z6748,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u44 Z3066 44)⟩,⟨⟨(R Z244 u77 77),(R Z4643 u103 103),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1477 29),Z5663,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7037,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3432⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4862 u72 72),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨Z1755,(R Z5766 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2614 113),Z7310,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3688⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R Z5288 u103 103),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1960,Z5964,Z1960,Z1960⟩,⟨Z2852,(R Z7735 u116 116),Z2852,Z2852⟩,(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4531,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1368,(R Z5563 u103 103),Z1368,Z1368⟩,⟨(R Z2236 u108 108),Z6830,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3183 u61 61)⟩,⟨⟨Z320,Z4696,Z320,Z320⟩,⟨(R u29 Z1502 29),Z5693,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2470 80),Z7066,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3506⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4891 u72 72),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R Z1817 u103 103),Z5797,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2720 113),(R Z7384 u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3793⟩,⟨⟨(R u88 Z1124 88),Z5308,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1999,Z6189,Z1999,Z1999⟩,Z2946,Z4226⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4563,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1404,Z5598,Z1404,Z1404⟩,⟨(R u45 Z2303 45),(R Z6872 u116 116),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨Z406,(R Z4779 u72 72),Z406,Z406⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5718,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2516 113),Z7124,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3575⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z5231,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u44 Z1836 44),(R Z5823 u103 103),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2776,Z7522,Z2776,Z2776⟩,Z3866⟩,⟨⟨(R u88 Z1181 88),Z5461,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2046,Z6432,Z2046,Z2046⟩,Z2994,Z4336⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4606,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u12 Z1425 12),(R Z5630 u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6948,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3339⟩,⟨⟨(R u12 Z516 12),(R Z4836 u72 72),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5736,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),Z7185,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3639⟩,⟨⟨Z934,Z5262,Z934,Z934⟩,⟨(R u45 Z1886 45),Z5847,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u63 Z2805 63),Z7559,(R u63 Z2805 63),(R u63 Z2805 63)⟩,(R Z4007 u72 72)⟩,⟨⟨(R u29 Z1260 29),Z5499,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2116 109),Z6552,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3035,Z4412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4506,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1343,Z5539,Z1343,Z1343⟩,⟨(R u44 Z2197 44),Z6766,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u64 (R u44 Z3071 44) 64)⟩,⟨⟨Z263,Z4656,Z263,Z263⟩,⟨(R u93 Z1484 93),Z5667,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2393 45),Z7044,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3463⟩,⟨⟨(R u12 Z579 12),(R Z4873 u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1761,Z5772,Z1761,Z1761⟩,⟨(R Z2626 u116 116),Z7318,(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3719⟩,⟨⟨Z1042,Z5293,Z1042,Z1042⟩,⟨Z1967,Z5992,Z1967,Z1967⟩,⟨(R u88 Z2876 88),Z7761,(R u88 Z2876 88),(R u88 Z2876 88)⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4536,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1381,Z5569,Z1381,Z1381⟩,⟨(R Z2240 u108 108),Z6837,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4703,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5700,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u49 Z2492 49),Z7086,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3531⟩,⟨⟨(R Z746 u16 16),(R Z4896 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1822,Z5804,Z1822,Z1822⟩,⟨Z2748,Z7491,Z2748,Z2748⟩,Z3803⟩,⟨⟨(R u88 Z1135 88),Z5429,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2003,Z6260,Z2003,Z2003⟩,Z2975,Z4236⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4575,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1408,Z5604,Z1408,Z1408⟩,⟨(R u45 Z2310 45),Z6888,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u65 Z441 65),(R Z4802 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5722,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2521 113),Z7141,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3594⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5241,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1848,(R Z5828 u103 103),Z1848,Z1848⟩,⟨Z2781,Z7531,Z2781,Z2781⟩,Z3876⟩,⟨⟨(R u88 Z1229 88),Z5470,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2068,Z6501,Z2068,Z2068⟩,(R u63 Z3005 63),Z4356⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4611,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1441 84),Z5639,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2334 45),(R Z6953 u116 116),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3357⟩,⟨⟨Z528,(R Z4845 u72 72),Z528,Z528⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5741,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,Z7206,Z2575,Z2575⟩,Z3649⟩,⟨⟨(R Z958 u20 20),Z5271,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1924,Z5854,Z1924,Z1924⟩,⟨(R (R Z2834 u103 103) u127 127),Z7688,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,(R Z4015 u72 72)⟩,⟨⟨(R u93 Z1286 93),Z5504,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,(R Z6656 u116 116),Z2136,Z2136⟩,(R Z3048 u127 127),Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4516,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1353,(R Z5551 u103 103),Z1353,Z1353⟩,⟨Z2205,(R Z6773 u116 116),Z2205,Z2205⟩,(R (R Z3100 u116 116) u128 128)⟩,⟨⟨(R u78 Z290 78),Z4667,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 Z1489 93),Z5675,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2397 45),Z7051,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3488⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4880 u72 72) u103 103),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1770,Z5781,Z1770,Z1770⟩,⟨(R Z2652 u20 20),(R Z7347 u116 116),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3738⟩,⟨⟨(R u93 Z1082 93),Z5298,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1972,Z6013,Z1972,Z1972⟩,⟨(R u49 Z2895 49),(R Z7785 u116 116),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4202⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4542,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1385,Z5577,Z1385,Z1385⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6844,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨Z357,Z4712,Z357,Z357⟩,⟨(R u93 Z1533 93),(R Z5709 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),Z7091,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3540⟩,⟨⟨(R u80 Z755 80),Z5211,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u44 Z1827 44),Z5809,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2762,Z7512,Z2762,Z2762⟩,Z3833⟩,⟨⟨Z1161,Z5444,Z1161,Z1161⟩,⟨Z2034,Z6280,Z2034,Z2034⟩,Z2983,Z4242⟩⟩,⟨⟨⟨Z113,Z4584,Z113,Z113⟩,⟨Z1412,Z5613,Z1412,Z1412⟩,⟨(R u109 Z2315 109),Z6897,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 Z3284 64)⟩,⟨⟨Z459,(R Z4815 u72 72),Z459,Z459⟩,⟨(R u93 Z1591 93),(R Z5727 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),Z7149,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5248,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1866 u108 108),(R Z5833 u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2785,Z7536,Z2785,Z2785⟩,Z3882⟩,⟨⟨(R u88 Z1236 88),(R Z5482 u103 103),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6513,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R u63 Z3016 63),Z4364⟩⟩,⟨⟨⟨Z194,(R Z4623 u103 103),Z194,Z194⟩,⟨(R u84 Z1450 84),Z5647,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2357 109),Z6984,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3385⟩,⟨⟨Z557,(R (R Z4851 u72 72) u103 103),Z557,Z557⟩,⟨Z1712,Z5747,Z1712,Z1712⟩,⟨(R u49 Z2579 49),Z7238,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3674⟩,⟨⟨(R u84 Z969 84),Z5279,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1945,Z5860,Z1945,Z1945⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7699 u116 116),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,(R (R Z4020 u72 72) u103 103)⟩,⟨⟨Z1304,Z5517,Z1304,Z1304⟩,⟨Z2156,Z6704,Z2156,Z2156⟩,Z3052,Z4446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4456,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1316,Z5530,Z1316,Z1316⟩,⟨Z2179,Z6744,Z2179,Z2179⟩,(R u44 Z3062 44)⟩,⟨⟨(R u65 Z232 65),(R Z4639 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1470 29),Z5658,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7012,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3397⟩,⟨⟨(R Z563 u76 76),(R Z4856 u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1751,(R Z5763 u103 103),Z1751,Z1751⟩,⟨(R u49 Z2591 49),Z7285,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3682⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R Z5285 u103 103),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1951,Z5874,Z1951,Z1951⟩,⟨Z2846,Z7725,Z2846,Z2846⟩,(R Z4031 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4526,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1359,(R Z5560 u103 103),Z1359,Z1359⟩,⟨Z2232,Z6809,Z2232,Z2232⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z308,Z4693,Z308,Z308⟩,⟨(R u93 Z1497 93),(R Z5684 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,Z7060,Z2435,Z2435⟩,Z3501⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4887 u72 72),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R Z1813 u103 103),(R Z5791 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2708 113),Z7368,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3767⟩,⟨⟨(R Z1116 u24 24),Z5304,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1989,Z6060,Z1989,Z1989⟩,⟨(R u113 Z2933 113),(R Z7840 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4215⟩⟩,⟨⟨⟨Z88,Z4548,Z88,Z88⟩,⟨Z1394,Z5584,Z1394,Z1394⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z6857 u116 116),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4774 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1554 29),Z5714,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z7120,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3566⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z5228,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u44 Z1833 44),(R Z5819 u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2772,Z7518,Z2772,Z2772⟩,Z3855⟩,⟨⟨(R u88 Z1175 88),Z5458,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2040,Z6385,Z2040,Z2040⟩,Z2989,Z4248⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4602,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u12 Z1419 12),(R Z5627 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2322 109),Z6921,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3333⟩,⟨⟨(R u78 Z504 78),(R Z4827 u72 72),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u80 Z1638 80),Z5733,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2532 49),Z7165,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3632⟩,⟨⟨(R Z907 u20 20),Z5259,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1871,Z5843,Z1871,Z1871⟩,⟨Z2797,Z7544,Z2797,Z2797⟩,(R Z3983 u72 72)⟩,⟨⟨(R u88 (R Z1251 u72 72) 88),Z5495,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u45 Z2095 45),Z6528,(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3029,Z4403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4494,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1330,Z5536,Z1330,Z1330⟩,⟨(R Z2184 u108 108),Z6753,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3067⟩,⟨⟨Z247,(R Z4644 u103 103),Z247,Z247⟩,⟨(R u29 Z1478 29),(R Z5664 u103 103),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2382,Z7039,Z2382,Z2382⟩,Z3434⟩,⟨⟨(R u12 Z573 12),(R Z4863 u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1756,Z5769,Z1756,Z1756⟩,⟨(R u113 Z2615 113),Z7311,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3707⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R Z5289 u103 103),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1962,Z5968,Z1962,Z1962⟩,⟨(R u64 Z2857 64),Z7739,(R u64 Z2857 64),(R u64 Z2857 64)⟩,(R Z4038 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4533,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1369,(R Z5564 u103 103),Z1369,Z1369⟩,⟨(R Z2237 u108 108),Z6831,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z3205 u128 128)⟩,⟨⟨Z322,Z4699,Z322,Z322⟩,⟨(R u29 Z1505 29),Z5694,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2476 80),Z7082,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3527⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4892 u72 72),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1818,Z5798,Z1818,Z1818⟩,⟨Z2731,(R Z7386 u116 116),Z2731,Z2731⟩,Z3794⟩,⟨⟨(R u88 Z1125 88),Z5310,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2000,Z6244,Z2000,Z2000⟩,Z2965,Z4227⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4567,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1405,Z5599,Z1405,Z1405⟩,⟨(R u45 Z2305 45),Z6876,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨Z429,(R Z4780 u72 72),Z429,Z429⟩,⟨(R u29 Z1565 29),Z5719,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),Z7125,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3578⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5232,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1837,(R Z5824 u103 103),Z1837,Z1837⟩,⟨Z2777,Z7523,Z2777,Z2777⟩,Z3868⟩,⟨⟨(R u88 Z1184 88),Z5462,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2049,Z6436,Z2049,Z2049⟩,Z2996,Z4350⟩⟩,⟨⟨⟨Z141,Z4607,Z141,Z141⟩,⟨Z1426,Z5633,Z1426,Z1426⟩,⟨Z2329,Z6949,Z2329,Z2329⟩,Z3343⟩,⟨⟨(R u12 Z518 12),(R Z4838 u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5738,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),Z7202,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3642⟩,⟨⟨Z936,Z5264,Z936,Z936⟩,⟨(R u109 Z1905 109),Z5848,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 Z2807 63),Z7586,(R u63 Z2807 63),(R u63 Z2807 63)⟩,(R Z4010 u72 72)⟩,⟨⟨(R u29 Z1261 29),Z5500,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2121 109),(R Z6580 u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3045,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4513,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1347,Z5540,Z1347,Z1347⟩,⟨(R u44 Z2198 44),Z6768,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u44 Z3072 44)⟩,⟨⟨(R Z269 u14 14),Z4658,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u93 Z1485 93),Z5668,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7045,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3464⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z4874 u72 72),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1762,Z5776,Z1762,Z1762⟩,⟨Z2649,Z7323,Z2649,Z2649⟩,Z3733⟩,⟨⟨(R u29 Z1044 29),Z5294,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1968,Z5996,Z1968,Z1968⟩,⟨(R u88 Z2882 88),(R Z7770 u116 116),(R u88 Z2882 88),(R u88 Z2882 88)⟩,(R Z4043 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4538,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1382,Z5572,Z1382,Z1382⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6839,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,Z3209⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4704,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1530 93),Z5702,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),Z7087,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3533⟩,⟨⟨(R Z747 u16 16),(R Z4898 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u44 Z1823 44),Z5805,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2749,Z7492,Z2749,Z2749⟩,Z3823⟩,⟨⟨(R u88 Z1137 88),Z5437,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2030,Z6264,Z2030,Z2030⟩,Z2976,Z4238⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4576,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1409,Z5606,Z1409,Z1409⟩,⟨(R (R u45 Z2312 45) u61 61),Z6891,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R u64 Z3281 64)⟩,⟨⟨(R u65 Z446 65),(R Z4807 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5723,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2522,Z7143,Z2522,Z2522⟩,Z3595⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5242,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1851,(R Z5829 u103 103),Z1851,Z1851⟩,⟨Z2782,(R Z7533 u116 116),Z2782,Z2782⟩,Z3877⟩,⟨⟨(R u88 Z1231 88),Z5471,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2070,Z6504,Z2070,Z2070⟩,(R u63 Z3006 63),Z4358⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4612,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1443,Z5643,Z1443,Z1443⟩,⟨(R u45 Z2335 45),Z6960,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3359⟩,⟨⟨Z531,(R Z4847 u72 72),Z531,Z531⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5743,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),Z7207,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3651⟩,⟨⟨(R Z959 u20 20),Z5273,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1936,Z5855,Z1936,Z1936⟩,⟨(R Z2835 u127 127),Z7689,(R Z2835 u127 127),(R Z2835 u127 127)⟩,(R Z4016 u72 72)⟩,⟨⟨(R u93 Z1287 93),Z5506,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2150 44),(R Z6657 u116 116),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3049,(R Z4438 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4518,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1354,Z5552,Z1354,Z1354⟩,⟨Z2209,Z6777,Z2209,Z2209⟩,(R (R (R Z3103 u108 108) u116 116) u128 128)⟩,⟨⟨(R u78 Z291 78),Z4679,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u93 Z1490 93),Z5676,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7054,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3489⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4881 u72 72) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1788,Z5783,Z1788,Z1788⟩,⟨(R Z2653 u20 20),Z7348,(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3741⟩,⟨⟨(R u93 Z1083 93),Z5299,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1974,Z6016,Z1974,Z1974⟩,⟨(R Z2916 u61 61),Z7789,(R Z2916 u61 61),(R Z2916 u61 61)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4543,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1389,Z5578,Z1389,Z1389⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6846,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨Z360,Z4714,Z360,Z360⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5710,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2509 113),Z7093,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3542⟩,⟨⟨(R u80 Z756 80),Z5216,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1828,Z5811,Z1828,Z1828⟩,⟨Z2763,Z7513,Z2763,Z2763⟩,Z3837⟩,⟨⟨Z1166,Z5449,Z1166,Z1166⟩,⟨Z2036,Z6284,Z2036,Z2036⟩,Z2984,Z4243⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4590 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1413,Z5619,Z1413,Z1413⟩,⟨(R u109 Z2316 109),Z6898,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3317⟩,⟨⟨(R u12 Z462 12),(R Z4820 u72 72),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1593 93),(R Z5728 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),Z7150,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3616⟩,⟨⟨Z883,(R Z5250 u103 103),Z883,Z883⟩,⟨(R Z1867 u116 116),(R Z5835 u103 103),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2786,(R Z7540 u116 116),Z2786,Z2786⟩,Z3883⟩,⟨⟨(R u88 (R u84 Z1238 84) 88),(R Z5485 u103 103),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6516,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u63 Z3017 63),Z4378⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4627 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1452,Z5648,Z1452,Z1452⟩,⟨(R u109 Z2358 109),(R Z6986 u116 116),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3392⟩,⟨⟨(R Z559 u76 76),(R Z4852 u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1735,Z5748,Z1735,Z1735⟩,⟨(R u49 Z2587 49),(R Z7242 u116 116),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3675⟩,⟨⟨(R u84 Z970 84),Z5280,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1947,Z5863,Z1947,Z1947⟩,⟨(R (R Z2839 u103 103) u127 127),Z7703,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,(R Z4022 u72 72)⟩,⟨⟨Z1307,Z5518,Z1307,Z1307⟩,⟨Z2161,Z6729,Z2161,Z2161⟩,Z3054,Z4450⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4462,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1321,Z5532,Z1321,Z1321⟩,⟨Z2180,Z6745,Z2180,Z2180⟩,(R u64 Z3063 64)⟩,⟨⟨(R u65 Z233 65),(R Z4640 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1473 29),Z5659,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2363 109),Z7014,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3403⟩,⟨⟨Z564,(R Z4857 u72 72),Z564,Z564⟩,⟨Z1752,(R Z5764 u103 103),Z1752,Z1752⟩,⟨(R u113 Z2612 113),Z7307,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3684⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R Z5286 u103 103),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1956,Z5956,Z1956,Z1956⟩,⟨(R u64 Z2848 64),Z7728,(R u64 Z2848 64),(R u64 Z2848 64)⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4527,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1360,(R Z5561 u103 103),Z1360,Z1360⟩,⟨Z2233,Z6816,Z2233,Z2233⟩,Z3158⟩,⟨⟨Z309,Z4694,Z309,Z309⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5688,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u44 Z2446 44),(R Z7062 u116 116),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3503⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4889 u72 72),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R Z1814 u103 103),(R Z5793 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2713 113),(R Z7371 u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3773⟩,⟨⟨(R Z1117 u24 24),Z5305,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1996,Z6128,Z1996,Z1996⟩,⟨(R u113 Z2934 113),Z7844,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4219⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4555,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1396,Z5593,Z1396,Z1396⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6861,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4777 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1555 29),Z5715,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),(R Z7122 u116 116),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3568⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z5229,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1834,(R Z5820 u103 103),Z1834,Z1834⟩,⟨Z2774,Z7519,Z2774,Z2774⟩,Z3857⟩,⟨⟨(R u88 Z1178 88),Z5459,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2043,Z6408,Z2043,Z2043⟩,Z2991,Z4318⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4603,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1420,(R Z5628 u103 103),Z1420,Z1420⟩,⟨(R u109 Z2323 109),Z6924,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3335⟩,⟨⟨(R Z509 u76 76),(R Z4833 u72 72),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5734,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2553 113),Z7177,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3633⟩,⟨⟨(R u84 Z920 84),(R Z5260 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u45 Z1873 45),Z5844,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 Z2802 63),(R Z7553 u116 116),(R u63 Z2802 63),(R u63 Z2802 63)⟩,(R Z3998 u72 72)⟩,⟨⟨Z1254,Z5496,Z1254,Z1254⟩,⟨(R u45 Z2096 45),Z6536,(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z3033,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4500,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1337,Z5537,Z1337,Z1337⟩,⟨(R Z2185 u108 108),Z6756,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u64 (R u44 Z3069 44) 64)⟩,⟨⟨Z250,Z4651,Z250,Z250⟩,⟨(R u29 Z1480 29),Z5665,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7040,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3460⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z4864 u72 72),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1759,Z5770,Z1759,Z1759⟩,⟨(R u113 Z2616 113),Z7312,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3708⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R Z5290 u103 103),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1963,Z5980,Z1963,Z1963⟩,⟨(R Z2863 u24 24),(R Z7742 u116 116),(R Z2863 u24 24),(R Z2863 u24 24)⟩,(R Z4039 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4534,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1374,Z5567,Z1374,Z1374⟩,⟨(R Z2238 u108 108),(R Z6833 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z347 u72 72),Z4700,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1507 29),Z5698,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z7084,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3528⟩,⟨⟨Z724,(R Z4894 u72 72),Z724,Z724⟩,⟨(R u44 Z1820 44),Z5802,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2734,Z7390,Z2734,Z2734⟩,Z3799⟩,⟨⟨Z1131,(R Z5423 u103 103),Z1131,Z1131⟩,⟨Z2001,Z6252,Z2001,Z2001⟩,Z2970,Z4231⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4568,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1406,(R Z5600 u103 103),Z1406,Z1406⟩,⟨(R u45 Z2306 45),Z6884,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u65 Z434 65),(R Z4781 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5720,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2518 113),Z7137,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5233,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u44 Z1838 44),(R Z5825 u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2778,(R Z7525 u116 116),Z2778,Z2778⟩,Z3874⟩,⟨⟨Z1200,Z5468,Z1200,Z1200⟩,⟨Z2050,Z6496,Z2050,Z2050⟩,Z2997,Z4351⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4608,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u12 Z1429 12),Z5634,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2330 45),Z6950,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3351⟩,⟨⟨(R u12 Z519 12),(R Z4839 u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5739,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),Z7204,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3644⟩,⟨⟨Z953,Z5265,Z953,Z953⟩,⟨(R u109 Z1906 109),Z5850,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2817,Z7608,Z2817,Z2817⟩,(R Z4011 u72 72)⟩,⟨⟨(R u29 Z1267 29),Z5501,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2122 109),Z6584,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3046 u127 127),Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4514,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1349,Z5546,Z1349,Z1349⟩,⟨(R u44 Z2199 44),Z6770,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3082⟩,⟨⟨(R u78 Z281 78),Z4659,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u93 Z1486 93),Z5669,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),(R Z7047 u116 116),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3465⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R (R Z4877 u72 72) u103 103),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1763,Z5777,Z1763,Z1763⟩,⟨(R Z2650 u20 20),Z7343,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3735⟩,⟨⟨(R u93 Z1070 93),Z5295,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1969,(R Z6008 u116 116),Z1969,Z1969⟩,⟨(R (R Z2887 u116 116) u128 128),Z7772,(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4539,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1383,Z5573,Z1383,Z1383⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6840,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,(R u64 (R u63 Z3216 63) 64)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4710,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1531 93),Z5703,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),(R Z7089 u116 116),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3536⟩,⟨⟨(R Z748 u16 16),(R Z4899 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1824,Z5807,Z1824,Z1824⟩,⟨Z2752,Z7493,Z2752,Z2752⟩,Z3829⟩,⟨⟨Z1146,Z5438,Z1146,Z1146⟩,⟨Z2031,(R Z6272 u116 116),Z2031,Z2031⟩,Z2978,Z4239⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4579,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1410,(R Z5609 u103 103),Z1410,Z1410⟩,⟨(R u109 Z2313 109),Z6893,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 Z3282 64)⟩,⟨⟨(R u65 Z447 65),(R Z4808 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1580 93),(R Z5725 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2523 49),(R Z7146 u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5243,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1857,(R Z5830 u103 103),Z1857,Z1857⟩,⟨Z2783,Z7534,Z2783,Z2783⟩,Z3880⟩,⟨⟨(R u88 (R u84 Z1232 84) 88),Z5476,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z2073,(R Z6509 u116 116),Z2073,Z2073⟩,(R u63 Z3011 63),Z4360⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4616,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1444 84),Z5644,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2337 45),Z6982,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3375⟩,⟨⟨Z551,(R Z4849 u72 72),Z551,Z551⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5744,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),(R Z7209 u116 116),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3671⟩,⟨⟨(R Z960 u20 20),Z5274,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1937,Z5857,Z1937,Z1937⟩,⟨(R Z2836 u103 103),(R Z7691 u116 116),(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R (R Z4018 u72 72) u103 103)⟩,⟨⟨(R u93 Z1292 93),Z5510,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2151 44),(R Z6668 u116 116),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R Z3050 u127 127),(R Z4439 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4519,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1355,Z5556,Z1355,Z1355⟩,⟨Z2215,Z6798,Z2215,Z2215⟩,(R (R (R Z3104 u108 108) u116 116) u128 128)⟩,⟨⟨(R u78 Z293 78),Z4683,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u93 Z1492 93),(R Z5681 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),Z7055,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3493⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4883 u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1789,Z5784,Z1789,Z1789⟩,⟨(R Z2654 u20 20),Z7351,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3756⟩,⟨⟨Z1091,Z5300,Z1091,Z1091⟩,⟨Z1983,Z6020,Z1983,Z1983⟩,⟨(R u113 Z2921 113),(R Z7806 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4544,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1390,Z5579,Z1390,Z1390⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6848,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨Z366,Z4716,Z366,Z366⟩,⟨(R u93 Z1535 93),Z5711,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),Z7096,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3543⟩,⟨⟨(R u80 Z757 80),Z5217,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u44 Z1829 44),Z5812,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2768,Z7514,Z2768,Z2768⟩,Z3847⟩,⟨⟨Z1167,Z5454,Z1167,Z1167⟩,⟨Z2037,Z6288,Z2037,Z2037⟩,Z2985,Z4244⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4591 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1414,Z5620,Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z6899,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3318⟩,⟨⟨(R u12 Z475 12),(R Z4821 u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1604 u127 127),(R Z5729 u103 103),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2529 49),(R Z7159 u116 116),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3617⟩,⟨⟨Z900,Z5253,Z900,Z900⟩,⟨(R (R Z1868 u108 108) u116 116),Z5838,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2787,Z7541,Z2787,Z2787⟩,Z3884⟩,⟨⟨(R u88 (R u84 Z1240 84) 88),Z5489,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6517,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R u63 Z3018 63),Z4382⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4631 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1454 84),Z5653,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6987,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3393⟩,⟨⟨(R Z560 u76 76),(R Z4853 u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1736,Z5750,Z1736,Z1736⟩,⟨(R u49 Z2588 49),Z7255,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3677⟩,⟨⟨(R u84 Z971 84),Z5281,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1948,Z5864,Z1948,Z1948⟩,⟨Z2840,(R Z7706 u116 116),Z2840,Z2840⟩,(R Z4023 u72 72)⟩,⟨⟨Z1309,Z5519,Z1309,Z1309⟩,⟨Z2170,Z6731,Z2170,Z2170⟩,(R u64 (R u44 Z3058 44) 64),Z4451⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20981 ok20981)
