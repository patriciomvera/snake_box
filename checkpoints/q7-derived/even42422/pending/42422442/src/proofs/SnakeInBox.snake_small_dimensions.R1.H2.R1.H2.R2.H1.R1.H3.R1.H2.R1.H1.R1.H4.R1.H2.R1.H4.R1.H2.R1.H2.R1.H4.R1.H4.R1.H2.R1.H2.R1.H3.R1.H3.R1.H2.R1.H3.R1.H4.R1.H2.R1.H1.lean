import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s37588 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490065) (lf 57349) (lf 57349)) (node (lf 10847144912192639614982) (lf 15033172003) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362592303) (lf 117660629778496) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 936831194992132104) (lf 6510338079) (lf 6510338079))) (node (node (lf 73735) (lf 3440961) (lf 73735) (lf 73735)) (node (lf 130303739125925) (lf 8855446047466539712540) (lf 130303739125925) (lf 130303739125925)) (node (lf 1035945575395639430) (lf 1130494775062216712) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 9076842996352382992396) (lf 16040927463) (lf 16040927463))) (node (node (lf 149536802701320) (lf 3309941) (lf 149536802701320) (lf 149536802701320)) (node (lf 12282405043) (lf 100067101294636) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 1130504671472320532) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 9076626836764408348708) (lf 1957999) (lf 1957999))) (node (node (lf 253979) (lf 13087637548) (lf 253979) (lf 253979)) (node (lf 9076626847213796245654) (lf 138550143057966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967038151) (lf 1130511270958104632) (lf 14967038151) (lf 14967038151)) (node (lf 1135041812513980628) (lf 1108015264664830060) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1335443) (lf 3359007) (lf 1335443) (lf 1335443)) (node (lf 12416589991) (lf 7895918118056491204636) (lf 12416589991) (lf 12416589991)) (node (lf 1581121) (lf 9298239987019668127816) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 1044949471886901256) (lf 843877) (lf 843877))) (node (node (lf 7453250302387237781643) (lf 3440973) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 95668115193886) (lf 26941189349415) (lf 26941189349415)) (node (lf 13490512009) (lf 1130537656016338952) (lf 13490512009) (lf 13490512009)) (node (lf 1621357445551784008) (lf 1071971070053826574) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 3556941829) (lf 3359103) (lf 3556941829) (lf 3556941829)) (node (lf 93091568025198314593337380) (lf 1135001672419491884) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131956429430988) (lf 1130512368188047382) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584211049) (lf 1071971071664439334) (lf 7584211049) (lf 7584211049))) (node (node (lf 14832345229) (lf 1080962877555081268) (lf 14832345229) (lf 14832345229)) (node (lf 499755) (lf 12080234548) (lf 499755) (lf 499755)) (node (lf 15034122440) (lf 1130537660042870852) (lf 15034122440) (lf 15034122440)) (lf 135805122822326))) (node (node (node (lf 11074084997) (lf 3326247) (lf 11074084997) (lf 11074084997)) (node (lf 828759099600830600) (lf 7527082315773431414812) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1728707) (lf 1135023662652096590) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 9002677717688710758412) (lf 1990851) (lf 1990851))) (node (node (lf 774704907278172292) (lf 3424599) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105015105872015) (lf 8265060166213724373022) (lf 105015105872015) (lf 105015105872015)) (node (lf 7181295691) (lf 1130531059214909452) (lf 7181295691) (lf 7181295691)) (node (lf 16040943787) (lf 9002893894868871446548) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691175955) (lf 918823944650850332) (lf 3691175955) (lf 3691175955)) (node (lf 103915996881045) (lf 7379517380278345973806) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327672045637) (lf 114360216412196) (lf 64327672045637) (lf 64327672045637)) (node (lf 132506789224625) (lf 1107999869354557488) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15100797085) (lf 1080969474624847936) (lf 15100797085) (lf 15100797085)) (node (lf 1466539) (lf 7896107283534492270646) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 138004682899566) (lf 1728715) (lf 1728715)) (lf 974959))) (node (node (node (lf 4764852231) (lf 3506485) (lf 4764852231) (lf 4764852231)) (node (lf 26941055131685) (lf 109961632350236) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412634141899923931268) (lf 131956428636256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 8707655913298387664908) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938911371) (lf 3162467) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583834161) (lf 9298239963929923944478) (lf 7583834161) (lf 7583834161)) (node (lf 130305886871749) (lf 882790748645785614) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 936849887629606934) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 963857191810515078) (lf 10940039198) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93694038668630720082395158) (lf 8265060175009817395246) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443416725) (lf 828759098861748272) (lf 16443416725) (lf 16443416725)) (node (lf 9224480056519836713138) (lf 1062963874422947908) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10773348927599370608674) (lf 954875282128011340) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8389107757) (lf 9298167919530025418806) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 5460866824533992112136) (lf 8389369885) (lf 8389369885)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 1135030264486920288) (lf 15503581351) (lf 15503581351)) (node (lf 4228309023) (lf 131954281152576) (lf 4228309023) (lf 4228309023)) (node (lf 778319) (lf 7305649318299359805448) (lf 778319) (lf 778319))) (node (node (lf 13490004101) (lf 3178821) (lf 13490004101) (lf 13490004101)) (node (lf 103915728511117) (lf 9298239962830412316700) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259986953) (lf 1130504670667014152) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 6789077437138304417806) (lf 16577847527) (lf 16577847527))) (node (node (lf 10134659219) (lf 3277175) (lf 10134659219) (lf 10134659219)) (node (lf 16308953267) (lf 8265006130714777223212) (lf 16308953267) (lf 16308953267)) (node (lf 61028197523471) (lf 114359612375060) (lf 61028197523471) (lf 61028197523471)) (node (lf 61030076637231) (lf 1062963872275464228) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1302683) (lf 900827139535339566) (lf 1302683) (lf 1302683)) (node (lf 35737953558581) (lf 7822284277342989189172) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430036119) (lf 1130533261190987832) (lf 14430036119) (lf 14430036119)) (lf 9298262528114529304756))) (node (node (node (lf 872488965) (lf 3490079) (lf 872488965) (lf 872488965)) (node (lf 15637880999) (lf 6715389547731715719196) (lf 15637880999) (lf 15637880999)) (node (lf 12953575601) (lf 8265096220299510841420) (lf 12953575601) (lf 12953575601)) (node (lf 1892581) (lf 1107999866670202888) (lf 1892581) (lf 1892581))) (node (node (lf 5167489035) (lf 3359055) (lf 5167489035) (lf 5167489035)) (node (lf 61026184060943) (lf 7527091324072197799966) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455598217) (lf 1130484879725854732) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388489) (lf 936831195797438484) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 83418980840616371454885892) (lf 3506559) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101716973740197) (lf 117659287601196) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 1044920335768289302) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695729) (lf 7305739412282139934768) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10551816850382935736334) (lf 1135006073083625524) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 417835) (lf 9298113875234985246772) (lf 417835) (lf 417835)) (node (lf 778323) (lf 138002669551686) (lf 778323) (lf 778323)) (lf 2056427))) (node (node (node (lf 13221601413) (lf 3506477) (lf 13221601413) (lf 13221601413)) (node (lf 1044936280432230536) (lf 7527091322972686172188) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 55531042086981) (lf 15033172046) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315726437) (lf 7231799293808627335180) (lf 7315726437) (lf 7315726437))) (node (node (lf 7527046286980775231620) (lf 3391835) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959783715651750) (lf 1008893184392675358) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679437) (lf 1130538755796418572) (lf 1679437) (lf 1679437)) (node (lf 68726792478797) (lf 1071971070456479764) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5838921751) (lf 954848888547205148) (lf 5838921751) (lf 5838921751)) (node (lf 9002857885867424759972) (lf 8264961095818015064110) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544200348022960848916) (lf 1130500274633703462) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1085498367919390896) (lf 936857586492817464) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 15033680028) (lf 13087801408) (lf 15033680028) (lf 15033680028)) (node (lf 2056363) (lf 8265060179407863906358) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 1130533264412213352) (lf 1663131) (lf 1663131)) (lf 1024097))) (node (node (node (lf 9597689991) (lf 3506487) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416805) (lf 112160655638556) (lf 59926672416805) (lf 59926672416805)) (node (lf 47834058006599) (lf 137997836312584) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547813) (lf 936849886958518284) (lf 16443547813) (lf 16443547813))) (node (node (lf 95667109314694) (lf 3211625) (lf 95667109314694) (lf 95667109314694)) (node (lf 132503030849709) (lf 8264925065921484406828) (lf 132503030849709) (lf 132503030849709)) (node (lf 130306155323589) (lf 114359612325902) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091597) (lf 9002902903167637831702) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7896026205551422750854) (lf 1134993975838007326) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669491) (lf 1080959575597367342) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003847) (lf 891809493645049904) (lf 65426781003847) (lf 65426781003847)) (node (lf 64329148440629) (lf 9076861041537218084932) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 12148121765) (lf 13690830915) (lf 12148121765) (lf 12148121765)) (node (lf 12953559213) (lf 8855337980866691924032) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 7305541231908302716936) (lf 15101304989) (lf 15101304989)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 3490073) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 16107724912) (lf 100617059360903) (lf 100617059360903)) (node (lf 516127) (lf 112163608428616) (lf 516127) (lf 516127)) (node (lf 15101321375) (lf 6789194527430081380360) (lf 15101321375) (lf 15101321375))) (node (node (lf 5033287691) (lf 3162439) (lf 5033287691) (lf 5033287691)) (node (lf 130304812884109) (lf 7895981169550786134046) (lf 130304812884109) (lf 130304812884109)) (node (lf 1477237857281671176) (lf 1130512367248523272) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16577781927) (lf 936839991487938574) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 31339638579237) (lf 7822338316140471222316) (lf 31339638579237) (lf 31339638579237)) (node (lf 12322920488879339945998) (lf 1130534358286712852) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 131957436268774) (lf 9076861023945032040484) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10478020865789331144716) (lf 1080959579020197934) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1405158271937331252) (lf 9298023803242437673012) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 15101255893) (lf 891820488761327684) (lf 15101255893) (lf 15101255893)) (lf 7986798679))) (node (node (node (lf 1409392645) (lf 3227941) (lf 1409392645) (lf 1409392645)) (node (lf 15637815461) (lf 9297933718055750565916) (lf 15637815461) (lf 15637815461)) (node (lf 869299194305118384) (lf 117661435084876) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876131) (lf 5534689831825006821388) (lf 1876131) (lf 1876131))) (node (node (lf 42334217805837) (lf 3539279) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122169870) (lf 864777995108745246) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638077641) (lf 1130500272888872972) (lf 15638077641) (lf 15638077641)) (node (lf 1080992019110461640) (lf 936839991890591764) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 117108525670533) (lf 774708756574732316) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322573477) (lf 131952938975276) (lf 134702322573477) (lf 134702322573477)) (node (lf 14295916691) (lf 1098963531296833558) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107217) (lf 9076626843361478115376) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 86441664369572064459407374) (lf 12215148598) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548467) (lf 9298167918430513791028) (lf 1548467) (lf 1548467)) (node (lf 12765570287955020955674) (lf 1130534361642156102) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 8389566525))) (node (node (node (lf 7231862348606289805445) (lf 3506479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3020251147) (lf 7527136358968959959068) (lf 3020251147) (lf 3020251147)) (node (lf 97926681115941660810297348) (lf 16912449614) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 6789140486433576091660) (lf 7315693605) (lf 7315693605))) (node (node (lf 3154239499) (lf 3539291) (lf 3154239499) (lf 3154239499)) (node (lf 1450033) (lf 116558836432926) (lf 1450033) (lf 1450033)) (node (lf 12249124504285601153092) (lf 1130485979371716622) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129722466349) (lf 9076870022348193775636) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 100615985488019) (lf 10469531676) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424645268) (lf 7896071250339426730030) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916741) (lf 1130512369261789222) (lf 14295916741) (lf 14295916741)) (node (lf 7986913395) (lf 1071971072872398904) (lf 7986913395) (lf 7986913395))) (node (node (lf 303139) (lf 918844280247222339) (lf 303139) (lf 303139)) (node (lf 4362575925) (lf 12214452278) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 1130534364192292972) (lf 6510321741) (lf 6510321741)) (lf 794689))) (node (node (node (lf 10134610055) (lf 3391803) (lf 10134610055) (lf 10134610055)) (node (lf 90671650296583557193433100) (lf 1080949679992717340) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 98531217821732469624815622) (lf 16846028827) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 936856484028383244) (lf 7986815079) (lf 7986815079))) (node (node (lf 1006739465) (lf 3342697) (lf 1006739465) (lf 1006739465)) (node (lf 12953460909) (lf 7822230229749414133804) (lf 12953460909) (lf 12953460909)) (node (lf 130306960629957) (lf 1071941932995690510) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 9076870023447705403414) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3825377289) (lf 864785690951942188) (lf 3825377289) (lf 3825377289)) (node (lf 135802102669479) (lf 116559910174766) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856248672326) (lf 1044931880975925296) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13724936101522781798452) (lf 1098992671576195142) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 15369412773) (lf 1597518) (lf 15369412773) (lf 15369412773)) (node (lf 12685058205) (lf 112163071557696) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 936826796945555464) (lf 16980353229) (lf 16980353229)) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 3440925) (lf 1597575) (lf 1597575)) (node (lf 11879637157) (lf 16913031292) (lf 11879637157) (lf 11879637157)) (node (lf 12819292335) (lf 116561655005256) (lf 12819292335) (lf 12819292335)) (node (lf 1843423) (lf 9076626821371245559816) (lf 1843423) (lf 1843423))) (node (node (lf 13624254603) (lf 3408201) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 783713201815928862) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027399367) (lf 1130531058946473992) (lf 14027399367) (lf 14027399367)) (node (lf 1621357445551800420) (lf 936857583674245134) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 3556941843) (lf 3416479) (lf 3556941843) (lf 3556941843)) (node (lf 64325255864357) (lf 9298077842039919706156) (lf 64325255864357) (lf 64325255864357)) (node (lf 132506252353741) (lf 1130500273559961622) (lf 132506252353741) (lf 132506252353741)) (node (lf 131957436235950) (lf 936856485773213734) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 85837127663780156267462668) (lf 1135002774548742190) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953526453) (lf 8265060178308352278580) (lf 12953526453) (lf 12953526453)) (node (lf 123159665344712) (lf 1130531062973005892) (lf 123159665344712) (lf 123159665344712)) (lf 135805928259798))) (node (node (node (lf 4630683653) (lf 3162407) (lf 4630683653) (lf 4630683653)) (node (lf 12416589961) (lf 8264925057125391384604) (lf 12416589961) (lf 12416589961)) (node (lf 680003) (lf 131955086458956) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 6789068428839538032652) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049477) (lf 3473749) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403519221903) (lf 105563719991326) (lf 131403519221903) (lf 131403519221903)) (node (lf 1663051) (lf 1130511268005314572) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 7231952420594004721684) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087519248530) (lf 878300893853155356) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 134702859493557) (lf 8855247898978539700270) (lf 134702859493557) (lf 134702859493557)) (node (lf 8929188018558074372242) (lf 1130500274499485732) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507191877809) (lf 1044949474571255856) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12819095695) (lf 918841539252813888) (lf 12819095695) (lf 12819095695)) (node (lf 1564851) (lf 7527136373262611120182) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 138004280246376) (lf 2056413) (lf 2056413)) (lf 1139548161054703804))) (node (node (node (lf 2617319431) (lf 3244337) (lf 2617319431) (lf 2617319431)) (node (lf 11745452171) (lf 105563585773596) (lf 11745452171) (lf 11745452171)) (node (lf 125908377247941) (lf 138552693194836) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 936839991353720844) (lf 15906709733) (lf 15906709733))) (node (node (lf 5301854223) (lf 3440993) (lf 5301854223) (lf 5301854223)) (node (lf 4362477615) (lf 8855446048566051340318) (lf 4362477615) (lf 4362477615)) (node (lf 12249124504285601103884) (lf 792718756098211854) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 132507057873101) (lf 936839992024809494) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118208171532423) (lf 864777994370547742) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424767508519) (lf 8855337970971087274030) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443482325) (lf 1130533259983028262) (lf 16443482325) (lf 16443482325)) (node (lf 16443662515) (lf 9076861034940148318264) (lf 16443662515) (lf 16443662515))) (node (node (lf 1400995) (lf 13423108168) (lf 1400995) (lf 1400995)) (node (lf 4094074925) (lf 117659958689846) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 1130538762238869612) (lf 8389369941) (lf 8389369941)) (lf 1729450434148171840))) (node (node (node (lf 13355901063) (lf 3277117) (lf 13355901063) (lf 13355901063)) (node (lf 90673421238057828838834188) (lf 116558702215196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1035945575462789314) (lf 1130481580922486792) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927719) (lf 1062963870664851468) (lf 7449927719) (lf 7449927719))) (node (node (lf 1225005487863463944) (lf 3482023) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 1080969475564880044) (lf 9297969755648862617644) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8707854109071898132676) (lf 1130485979774369812) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855504637150434525356) (lf 9002803831672416895012) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 153935386165256) (lf 954870334929666092) (lf 153935386165256) (lf 153935386165256)) (node (lf 135801968320663) (lf 123156980039726) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248573974) (lf 1130534360165761072) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 134706483601589) (lf 1062977069367787624) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1368103) (lf 14227767363) (lf 1368103) (lf 1368103)) (node (lf 16980091037) (lf 8265096213702441074752) (lf 16980091037) (lf 16980091037)) (node (lf 1826911) (lf 9076464691784659927048) (lf 1826911) (lf 1826911)) (lf 3162383))))) (node (node (node (node (node (lf 286725) (lf 3358995) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 15033720928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592287) (lf 8855446067257749012544) (lf 4362592287) (lf 4362592287)) (node (lf 6376054863) (lf 6125057697579801018376) (lf 6376054863) (lf 6376054863))) (node (node (lf 73733) (lf 3473729) (lf 73733) (lf 73733)) (node (lf 130303739125901) (lf 123155772080156) (lf 130303739125901) (lf 130303739125901)) (node (lf 1646665) (lf 792718755695558664) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 9076861010750892507148) (lf 16577798375) (lf 16577798375))) (node (node (lf 1204243) (lf 3342709) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 7527136367765052981292) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 882790749048438804) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211023) (lf 936856485638996004) (lf 7584211023) (lf 7584211023))) (node (node (lf 221203) (lf 1135001675037114412) (lf 221203) (lf 221203)) (node (lf 9076653869361651826838) (lf 7896026217641687826484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577716439) (lf 1130512370469748792) (lf 16577716439) (lf 16577716439)) (node (lf 1135041812513980596) (lf 9076861061328427384936) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1597587) (lf 3408159) (lf 1597587) (lf 1597587)) (node (lf 11879637129) (lf 8264852999531353325596) (lf 11879637129) (lf 11879637129)) (node (lf 4362543153) (lf 138551887888456) (lf 4362543153) (lf 4362543153)) (node (lf 942181) (lf 1062963870396416008) (lf 942181) (lf 942181))) (node (node (lf 1155085) (lf 3457357) (lf 1155085) (lf 1155085)) (node (lf 26941189349391) (lf 8264952079822667284510) (lf 26941189349391) (lf 26941189349391)) (node (lf 128106595147913) (lf 1130538755527983112) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 1098992667818098702) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5704425477) (lf 3383707) (lf 5704425477) (lf 5704425477)) (node (lf 93091568025198314593337364) (lf 8855392013067104190508) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131956429430984) (lf 114359275839510) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856913457) (lf 1098992669428711462) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 103914386137229) (lf 12080930868) (lf 103914386137229) (lf 103914386137229)) (node (lf 499739) (lf 7896161325630509187124) (lf 499739) (lf 499739)) (node (lf 778333) (lf 1130538759554515012) (lf 778333) (lf 778333)) (lf 1112522164304265398))) (node (node (node (lf 13221568645) (lf 3375405) (lf 13221568645) (lf 13221568645)) (node (lf 1044936280432230564) (lf 8264952078723155656732) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1613893) (lf 1080981565829988430) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 6051207673089068548108) (lf 1990819) (lf 1990819))) (node (node (lf 918820095354028164) (lf 3490135) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 131403384938639) (lf 8855355976573503766558) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772262603) (lf 1130533258238197772) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 936857584076898324) (lf 15772246187) (lf 15772246187))) (node (node (lf 5838659603) (lf 918820090991370268) (lf 5838659603) (lf 5838659603)) (node (lf 134702859460757) (lf 7527091332868290822190) (lf 134702859460757) (lf 134702859460757)) (node (lf 51132995510293) (lf 138002669273124) (lf 51132995510293) (lf 51132995510293)) (node (lf 1085498367919587536) (lf 9076861030542101807152) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15101075615) (lf 1080969471201927232) (lf 15101075615) (lf 15101075615)) (node (lf 1466523) (lf 8855337975369133785142) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 138005085552756) (lf 2056403) (lf 2056403)) (lf 974911))) (node (node (node (lf 2617434119) (lf 3359031) (lf 2617434119) (lf 2617434119)) (node (lf 24741897609229) (lf 7822338307344378200092) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670170696942895236) (lf 9298240000213807661152) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 9002803818478277361676) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938911367) (lf 3195235) (lf 96217938911367) (lf 96217938911367)) (node (lf 11216124835161333678124) (lf 138549069316126) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 112713566560397) (lf 1130511268139532302) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091621) (lf 9076626829067826954262) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 963870386419851410) (lf 10603749406) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 93696104730989123407855638) (lf 112161863598126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 1130504673351368752) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 1071971073677705284) (lf 2007157) (lf 2007157))) (node (node (lf 10773348923200854310916) (lf 954875276826345539) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8389107741) (lf 131953610063926) (lf 8389107741) (lf 8389107741)) (node (lf 15101305045) (lf 5534653800828964536328) (lf 15101305045) (lf 15101305045)) (lf 3293443)))) (node (node (node (node (lf 1138821) (lf 3375385) (lf 1138821) (lf 1138821)) (node (lf 12282290311) (lf 16107044899) (lf 12282290311) (lf 12282290311)) (node (lf 516151) (lf 9298239982621621616704) (lf 516151) (lf 516151)) (node (lf 6375989279) (lf 936838891573641224) (lf 6375989279) (lf 6375989279))) (node (node (lf 109960357789828) (lf 3195205) (lf 109960357789828) (lf 109960357789828)) (node (lf 130304007577741) (lf 138548935098396) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259970569) (lf 882790748243132424) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 7305586271203111387150) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013707411) (lf 3309943) (lf 12013707411) (lf 12013707411)) (node (lf 16308920467) (lf 105564659515436) (lf 16308920467) (lf 16308920467)) (node (lf 12322920488879339946054) (lf 138002669142036) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449731119) (lf 1071971071530221604) (lf 7449731119) (lf 7449731119))) (node (node (lf 1269907) (lf 1008901980485435427) (lf 1269907) (lf 1269907)) (node (lf 3825655861) (lf 8265006135112823734324) (lf 3825655861) (lf 3825655861)) (node (lf 16577650839) (lf 1130534360702631992) (lf 16577650839) (lf 16577650839)) (lf 1135041811574325428))) (node (node (node (lf 1409359877) (lf 3522847) (lf 1409359877) (lf 1409359877)) (node (lf 15637733513) (lf 7084324429206577840156) (lf 15637733513) (lf 15637733513)) (node (lf 12953559225) (lf 8855392030659290234956) (lf 12953559225) (lf 12953559225)) (node (lf 1925349) (lf 9076861008551869251592) (lf 1925349) (lf 1925349))) (node (node (lf 3020136461) (lf 3408207) (lf 3020136461) (lf 3020136461)) (node (lf 61026049777679) (lf 8264961087021922041886) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638012101) (lf 1130485979237498892) (lf 15638012101) (lf 15638012101)) (node (lf 16175145189) (lf 6789140490831622602772) (lf 16175145189) (lf 16175145189))) (node (node (lf 99516339626131) (lf 3244417) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 8855446056262632734764) (lf 101716973740181) (lf 101716973740181)) (node (lf 7718232147) (lf 1130531059885998102) (lf 7718232147) (lf 7718232147)) (node (lf 7584194609) (lf 936849889374437424) (lf 7584194609) (lf 7584194609))) (node (node (lf 10551960965571011592206) (lf 878307492667850806) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 352283) (lf 117659824472116) (lf 352283) (lf 352283)) (node (lf 778315) (lf 1130531063107223622) (lf 778315) (lf 778315)) (lf 2072701))) (node (node (node (lf 11074183301) (lf 3522861) (lf 11074183301) (lf 11074183301)) (node (lf 1044936280432214152) (lf 7896026204447548293148) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 97926681115943860034904130) (lf 1135030259721961550) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852597349) (lf 936831195260567564) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828892453707908) (lf 3440987) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8781442908838841073806) (lf 1080950779504345118) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551710789) (lf 698139315632504846) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792478765) (lf 1098992668220751892) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 30238650327059) (lf 1008895937198424092) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759956) (lf 100067235512366) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262509879316) (lf 1130504672680280102) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1085498367650955440) (lf 9076689898154307928120) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 123158188507292) (lf 1135012670153392192) (lf 123158188507292) (lf 123158188507292)) (node (lf 2056347) (lf 112162400469046) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 1130534363923857512) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1024065))) (node (node (node (lf 10134560903) (lf 3178809) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416781) (lf 9298077833243826683932) (lf 59926672416781) (lf 59926672416781)) (node (lf 56630687948871) (lf 137998641618964) (lf 56630687948871) (lf 56630687948871)) (node (lf 15369543845) (lf 8560117989505461846028) (lf 15369543845) (lf 15369543845))) (node (node (lf 95668115988618) (lf 3228009) (lf 95668115988618) (lf 95668115988618)) (node (lf 12953460911) (lf 8855220876281263800364) (lf 12953460911) (lf 12953460911)) (node (lf 114912724033677) (lf 138002669092878) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091565) (lf 1044949472826425366) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1543675913) (lf 810742501865848876) (lf 1543675913) (lf 1543675913)) (node (lf 105015777091735) (lf 11677581358) (lf 105015777091735) (lf 105015777091735)) (node (lf 47834326425623) (lf 1130512369932877872) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329169461) (lf 1044949476047650886) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11611185285) (lf 13691805772) (lf 11611185285) (lf 11611185285)) (node (lf 12953559197) (lf 109964048269376) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 936825697433911304) (lf 14832804045) (lf 14832804045)) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 3522841) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 1135039058432458864) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575607) (lf 1080973869248528456) (lf 12953575607) (lf 12953575607)) (node (lf 14967038111) (lf 936845488643506184) (lf 14967038111) (lf 14967038111))) (node (node (lf 80396297311661228071944203) (lf 3211591) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 6936768500368374268044) (lf 8264916051025648255006) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614661) (lf 114359612276744) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 936845489046159374) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161436819) (lf 3219847) (lf 14161436819) (lf 14161436819)) (node (lf 29140480991253) (lf 7896125292435443646508) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322920488879339913230) (lf 1130537656821645332) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1080995317913796782) (lf 6789194543922755797030) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10478164980977407000588) (lf 1080971124630487086) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288719541) (lf 8265042163909842763828) (lf 106115288719541) (lf 106115288719541)) (node (lf 14430150857) (lf 1130512371275055172) (lf 14430150857) (lf 14430150857)) (lf 7986667575))) (node (node (node (lf 2483134469) (lf 3260709) (lf 2483134469) (lf 2483134469)) (node (lf 12416491657) (lf 7379481341585722294300) (lf 12416491657) (lf 12416491657)) (node (lf 565315) (lf 8855446073854818779212) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 6051198665889813790732) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049483) (lf 3375445) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403519221931) (lf 7822284265248361283614) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027399305) (lf 828739301008433164) (lf 14027399305) (lf 14027399305)) (node (lf 1925227) (lf 6789194534027151147028) (lf 1925227) (lf 1925227))) (node (node (lf 117110136348821) (lf 878296495806578716) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322573461) (lf 138550008840236) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309215443) (lf 1130537656955863062) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107185) (lf 936856486444302384) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671546511) (lf 13087719478) (lf 10671546511) (lf 10671546511)) (node (lf 1548459) (lf 131953475846196) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 1130537660177088582) (lf 1827037) (lf 1827037)) (lf 14020088509751603462204))) (node (node (node (lf 1105927) (lf 3522863) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 7822284264148849655836) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115943859833552900) (lf 117661971955796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 936838891842076684) (lf 7852564549) (lf 7852564549))) (node (node (lf 5301723147) (lf 3318163) (lf 5301723147) (lf 5301723147)) (node (lf 35737416622125) (lf 8265105202209998159902) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249052438445024641036) (lf 738675560569667598) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68726792233005) (lf 936838892513165334) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118208171532435) (lf 13087506460) (lf 118208171532435) (lf 118208171532435)) (node (lf 1499191) (lf 8265006131814288850990) (lf 1499191) (lf 1499191)) (node (lf 16443416787) (lf 114360350629926) (lf 16443416787) (lf 16443416787)) (node (lf 13651122103080490516530) (lf 1098992670636671032) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 319523) (lf 954873077803057219) (lf 319523) (lf 319523)) (node (lf 4362575917) (lf 116560447045686) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 1130537662727225452) (lf 8389402717) (lf 8389402717)) (lf 8389533793))) (node (node (node (lf 11208351879) (lf 3440955) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307651620) (lf 10469621788) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217821735768159698950) (lf 138005084799003) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274567) (lf 936857583540027404) (lf 7047274567) (lf 7047274567))) (node (node (lf 3288457229) (lf 3506539) (lf 3288457229) (lf 3288457229)) (node (lf 16174686381) (lf 7896017206044386557996) (lf 16174686381) (lf 16174686381)) (node (lf 121509793800333) (lf 1130534357884059662) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 936839992964333604) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1261038683465875464) (lf 900814488306475052) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 135802102669463) (lf 8855401021365870575662) (lf 135802102669463) (lf 135802102669463)) (node (lf 12617996332616565440534) (lf 1130531061630828592) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13724904574675183108148) (lf 1107999870830952518) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 15369281669) (lf 138546787237955) (lf 15369281669) (lf 15369281669)) (node (lf 16980091061) (lf 963875879145553984) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 6789068426640514777096) (lf 14832738461) (lf 14832738461)) (lf 3358987)))) (node (node (node (node (lf 1204363) (lf 3473693) (lf 1204363) (lf 1204363)) (node (lf 12416508069) (lf 6346391615862070296604) (lf 12416508069) (lf 12416508069)) (node (lf 12819292319) (lf 123158724870216) (lf 12819292319) (lf 12819292319)) (node (lf 1843421) (lf 936856483759947784) (lf 1843421) (lf 1843421))) (node (node (lf 11476787339) (lf 3457353) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 7895990176750040891422) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035271) (lf 1130533257969762312) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282160193960349040712) (lf 9076689875064563744782) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5704425491) (lf 3441021) (lf 5704425491) (lf 5704425491)) (node (lf 64325255864341) (lf 1008900880974069804) (lf 64325255864341) (lf 64325255864341)) (node (lf 132506252353737) (lf 1130504671606538262) (lf 132506252353737) (lf 132506252353737)) (node (lf 131407344877742) (lf 936857585284857894) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10537312397) (lf 918841538447507508) (lf 10537312397) (lf 10537312397)) (node (lf 105565532897460) (lf 112162266251316) (lf 105565532897460) (lf 105565532897460)) (node (lf 15034138836) (lf 1130533261996294212) (lf 15034138836) (lf 15034138836)) (lf 135805928259766))) (node (node (node (lf 4630814725) (lf 3211559) (lf 4630814725) (lf 4630814725)) (node (lf 15637881009) (lf 8855220867485170778140) (lf 15637881009) (lf 15637881009)) (node (lf 1614019) (lf 138552156323916) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 7231790286609372577804) (lf 1990891) (lf 1990891))) (node (node (lf 112710479093893) (lf 3490133) (lf 112710479093893) (lf 112710479093893)) (node (lf 96218744414351) (lf 8855337962174994251806) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302231115) (lf 1130512367516958732) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 936849887495389204) (lf 15906726091) (lf 15906726091))) (node (node (lf 954862087049461892) (lf 864776894858919964) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973625493) (lf 98967723868206) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 882795697320525860) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 1062963873080770608) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14966579343) (lf 105558351306816) (lf 14966579343) (lf 14966579343)) (node (lf 1564843) (lf 8265006136212335362102) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 129756331991148) (lf 1810587) (lf 1810587)) (lf 1139548161054572732))) (node (node (node (lf 4764803079) (lf 3375413) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 9298023790048298139676) (lf 15772016811) (lf 15772016811)) (node (lf 117111747289221) (lf 123159664394326) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 6789194529629104635916) (lf 16443580645) (lf 16443580645))) (node (node (lf 5301985295) (lf 3473761) (lf 5301985295) (lf 5301985295)) (node (lf 7583703087) (lf 123155906297886) (lf 7583703087) (lf 7583703087)) (node (lf 114912724082885) (lf 1130500273023090702) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057873069) (lf 6789194535126662774806) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118209782210711) (lf 86866653634590) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424767508503) (lf 109962840309806) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832803989) (lf 1130534359494672422) (lf 14832803989) (lf 14832803989)) (node (lf 16577880275) (lf 936857587298123844) (lf 16577880275) (lf 16577880275))) (node (node (lf 1466531) (lf 13422362691) (lf 1466531) (lf 1466531)) (node (lf 4094074909) (lf 9298122883533751631926) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 1130537662861443182) (lf 6241820701) (lf 6241820701)) (lf 3162371))) (node (node (node (lf 13356032135) (lf 3350935) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238059478307602444) (lf 9298113862040845713436) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 963880284776317062) (lf 1130484879457419272) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798663) (lf 1071971069919608844) (lf 7986798663) (lf 7986798663))) (node (node (lf 149534520999944) (lf 3424627) (lf 149534520999944) (lf 149534520999944)) (node (lf 1466419) (lf 7084369473998944649260) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 1130494775867523092) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368015970476) (lf 936849888569131044) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 153935386148872) (lf 1008900885470511148) (lf 153935386148872) (lf 153935386148872)) (node (lf 7010591510958326464662) (lf 9298167915131978907694) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134471) (lf 1130537658700693552) (lf 14430134471) (lf 14430134471)) (node (lf 139104664461525) (lf 1071984268622545000) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10846928735012479320070) (lf 14228676692) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9298023808193998979228) (lf 8855392024062220468288) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338135) (lf 6124994647185017716744) (lf 6510338135) (lf 6510338135)) (lf 3375377))))) (node (node (node (node (node (lf 548871) (lf 3391763) (lf 548871) (lf 548871)) (node (lf 12282355879) (lf 15033172035) (lf 12282355879) (lf 12282355879)) (node (lf 532543) (lf 123158187999296) (lf 532543) (lf 532543)) (node (lf 778327) (lf 6789140484234552836104) (lf 778327) (lf 778327))) (node (node (lf 598025) (lf 3506497) (lf 598025) (lf 598025)) (node (lf 97318390243469) (lf 9298167905236374257692) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259987013) (lf 1130500272620437512) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 936830095883141134) (lf 15638257863) (lf 15638257863))) (node (node (lf 1543675923) (lf 3162487) (lf 1543675923) (lf 1543675923)) (node (lf 16308936883) (lf 7822284272944942678060) (lf 16308936883) (lf 16308936883)) (node (lf 61028197556295) (lf 1130511268542185492) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584210991) (lf 936857585150640164) (lf 7584210991) (lf 7584210991))) (node (node (lf 221195) (lf 1135014320024813612) (lf 221195) (lf 221195)) (node (lf 9076653868811560468630) (lf 8264961099116549947444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967038103) (lf 138002669436984) (lf 14967038103) (lf 14967038103)) (node (lf 1135041812513849524) (lf 9076870070726705397868) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 7158066364012550996100) (lf 3440927) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815463) (lf 8855148809891132719132) (lf 15637815463) (lf 15637815463)) (node (lf 11806208975238779568176) (lf 1008918473160114252) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942187) (lf 1071971069651173384) (lf 942187) (lf 942187))) (node (node (lf 1946263563) (lf 3490125) (lf 1946263563) (lf 1946263563)) (node (lf 26941189316623) (lf 98966650126366) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399365) (lf 698136016963354636) (lf 14027399365) (lf 14027399365)) (node (lf 16175145191) (lf 1107999867072856078) (lf 16175145191) (lf 16175145191))) (node (node (lf 5704687637) (lf 3441023) (lf 5704687637) (lf 5704687637)) (node (lf 93091568007182266614972436) (lf 116559775957036) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1080987069898653896) (lf 114359612391446) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7584210993) (lf 1107999868683468838) (lf 7584210993) (lf 7584210993))) (node (node (lf 8117414155484147122316) (lf 12080144436) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516147) (lf 8265096207105371308084) (lf 516147) (lf 516147)) (node (lf 761939) (lf 114362497417243) (lf 761939) (lf 761939)) (lf 2072827))) (node (node (node (lf 10000375941) (lf 3391789) (lf 10000375941) (lf 10000375941)) (node (lf 1044931881714614408) (lf 98966515908636) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 46734412161093) (lf 14362001486) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 6493929530858903093260) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918828891447050372) (lf 3539287) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131404458745999) (lf 112160789856286) (lf 131404458745999) (lf 131404458745999)) (node (lf 13758980235) (lf 1130534357749841932) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 1044949472692207636) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3691241495) (lf 918841536836894748) (lf 3691241495) (lf 3691241495)) (node (lf 134702322458773) (lf 819750794927980590) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 1130533259848810532) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587504) (lf 936856486981173304) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 15101075613) (lf 12886237248) (lf 15101075613) (lf 15101075613)) (node (lf 2056371) (lf 109963377180726) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 135253890130038) (lf 1728667) (lf 1728667)) (lf 1720439936224313406))) (node (node (node (lf 4764917767) (lf 3408183) (lf 4764917767) (lf 4764917767)) (node (lf 59926403964965) (lf 7896125283639350624284) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670172895966150788) (lf 138553498501216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 7231952416195958210572) (lf 15906676901) (lf 15906676901))) (node (node (lf 783713206178758790) (lf 3342691) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11879702701) (lf 7822203208151649861676) (lf 11879702701) (lf 11879702701)) (node (lf 130305886871693) (lf 891797947900542990) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823949) (lf 936856484699471894) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 963870385950048390) (lf 13087522846) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107957927) (lf 963865983540903982) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 882802294390292528) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329415253) (lf 1098992671441977412) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10773348927598900822020) (lf 1008918477656555596) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 95509714830349899516968988) (lf 138550679928886) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15101305037) (lf 6124949611188743929864) (lf 15101305037) (lf 15101305037)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3408153) (lf 1204357) (lf 1204357)) (node (lf 15503646887) (lf 16107462768) (lf 15503646887) (lf 15503646887)) (node (lf 4228243487) (lf 138551351017536) (lf 4228243487) (lf 4228243487)) (node (lf 778271) (lf 7305658325498614562824) (lf 778271) (lf 778271))) (node (node (lf 1138699) (lf 3293509) (lf 1138699) (lf 1138699)) (node (lf 130304812884133) (lf 6715389548831227346974) (lf 130304812884133) (lf 130304812884133)) (node (lf 1477220814650114056) (lf 1130511267736879112) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040911015) (lf 936831195394785294) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161191059) (lf 3342711) (lf 14161191059) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 9298023798844391161900) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322848423038629232654) (lf 1130531059751780372) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 132507192090799) (lf 1098992669294493732) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269899) (lf 1008901984982138926) (lf 1269899) (lf 1269899)) (node (lf 4362543159) (lf 8855301945472603127860) (lf 4362543159) (lf 4362543159)) (node (lf 135804116066455) (lf 1130537659237564472) (lf 135804116066455) (lf 135804116066455)) (lf 2023543))) (node (node (node (lf 2483101701) (lf 3178789) (lf 2483101701) (lf 2483101701)) (node (lf 12416589989) (lf 7895981168451274506268) (lf 12416589989) (lf 12416589989)) (node (lf 12953559217) (lf 116561923440716) (lf 12953559217) (lf 12953559217)) (node (lf 1990885) (lf 9076870015751124008968) (lf 1990885) (lf 1990885))) (node (node (lf 5167620109) (lf 3440975) (lf 5167620109) (lf 5167620109)) (node (lf 91276186993368266130636814) (lf 8855256897381701435422) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13490495625) (lf 1130493675819008012) (lf 13490495625) (lf 13490495625)) (node (lf 15638241481) (lf 936838892378947604) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108525670547) (lf 734173611149213724) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702591025331) (lf 123156845821996) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430150867) (lf 1130533258909286422) (lf 14430150867) (lf 14430150867)) (node (lf 7584161841) (lf 8560118009296671146032) (lf 7584161841) (lf 7584161841))) (node (node (lf 10551960982613777399830) (lf 900827140072210486) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11584834534455200006170) (lf 8855446060660679245876) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 680011) (lf 1130533262130511942) (lf 680011) (lf 680011)) (lf 8389566573))) (node (node (node (lf 13221666949) (lf 3359023) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 8264961085922410414108) (lf 1400875) (lf 1400875)) (node (lf 97926090784102505085681668) (lf 16107044942) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258181) (lf 8559964867118130970636) (lf 7047258181) (lf 7047258181))) (node (node (lf 1171471) (lf 3473755) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651726) (lf 10603839518) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 42336231399437) (lf 1130484879860072462) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 1107999867475509268) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 47832446984211) (lf 1080953531236483100) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002839869819446395028) (lf 864786791201767470) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308434414017740820) (lf 1130511269750145062) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1085497268139327664) (lf 1044949475108126776) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 15033958558) (lf 1135012667535679552) (lf 15033958558) (lf 15033958558)) (node (lf 9224227824150015983770) (lf 963870381587415094) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 1130537662458789992) (lf 1810525) (lf 1810525)) (lf 925793))) (node (node (node (lf 11208302727) (lf 3277113) (lf 11208302727) (lf 11208302727)) (node (lf 33538124849165) (lf 963856087936253980) (lf 33538124849165) (lf 33538124849165)) (node (lf 47834057990151) (lf 137999849668635) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892455) (lf 8707691942095406694412) (lf 1892455) (lf 1892455))) (node (node (lf 95668115988614) (lf 3260777) (lf 95668115988614) (lf 95668115988614)) (node (lf 16174686383) (lf 95669054717996) (lf 16174686383) (lf 16174686383)) (node (lf 121510062301325) (lf 1044920335231418382) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057627309) (lf 1107999867609726998) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3825393685) (lf 878300894926897196) (lf 3825393685) (lf 3825393685)) (node (lf 135802505339063) (lf 8265096203806836424750) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426781003799) (lf 114361021718576) (lf 65426781003799) (lf 65426781003799)) (node (lf 64328208916533) (lf 1062963874557165638) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 15369347237) (lf 1135019269370642508) (lf 15369347237) (lf 15369347237)) (node (lf 16980123837) (lf 7896125303430559924288) (lf 16980123837) (lf 16980123837)) (node (lf 16980353237) (lf 8559919828922833928200) (lf 16980353237) (lf 16980353237)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3375389) (lf 1204359) (lf 1204359)) (node (lf 127005338427527) (lf 16912769148) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953575599) (lf 13422411848) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 7231952413996934955016) (lf 1843297) (lf 1843297))) (node (node (lf 9597722763) (lf 3293511) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 94568603549726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490512069) (lf 138002669043720) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266164902) (lf 936849887092736014) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 8265060173910305767468) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085556937) (lf 1130538756333289492) (lf 123709085556937) (lf 123709085556937)) (node (lf 1080995317913796782) (lf 936845490656772134) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10478164998020038606868) (lf 11678277678) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12416639157) (lf 109963242962996) (lf 12416639157) (lf 12416639157)) (node (lf 15101255881) (lf 114362363895876) (lf 15101255881) (lf 15101255881)) (lf 13798700558169410289718))) (node (node (node (lf 4630618117) (lf 3309861) (lf 4630618117) (lf 4630618117)) (node (lf 15637880997) (lf 7527055294175667142684) (lf 15637880997) (lf 15637880997)) (node (lf 581699) (lf 123158993305676) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 6124985642184786214924) (lf 1990887) (lf 1990887))) (node (node (lf 112710479093899) (lf 3391829) (lf 112710479093899) (lf 112710479093899)) (node (lf 97318524477583) (lf 7896071241543333707806) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638012041) (lf 1130504670935449612) (lf 15638012041) (lf 15638012041)) (node (lf 7449976939) (lf 936845489448812564) (lf 7449976939) (lf 7449976939))) (node (node (lf 810733704834072708) (lf 783715955829489692) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103916265447589) (lf 7527082325669036064814) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 1130538756467507222) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074449) (lf 936857585955946544) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12819095703) (lf 900825483422752832) (lf 12819095703) (lf 12819095703)) (node (lf 1548443) (lf 9298239976024551850036) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 1130538759688732742) (lf 1810643) (lf 1810643)) (lf 139104664527037))) (node (node (node (lf 1006706695) (lf 3178801) (lf 1006706695) (lf 1006706695)) (node (lf 11611234443) (lf 7896071240443822080028) (lf 11611234443) (lf 11611234443)) (node (lf 117111747322053) (lf 123159530176596) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 9002749775282748817420) (lf 7852564517) (lf 7852564517))) (node (node (lf 5301723143) (lf 3375457) (lf 5301723143) (lf 5301723143)) (node (lf 3288719405) (lf 8855401012569777553438) (lf 3288719405) (lf 3288719405)) (node (lf 12249124496039062568972) (lf 747682759824424974) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 110016824881924623630630956) (lf 6494001593950499291158) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 118209782145171) (lf 1134996726765027356) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772796967) (lf 105564793733166) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295916693) (lf 138002669289510) (lf 14295916693) (lf 14295916693)) (node (lf 16577896691) (lf 1107999869891428408) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351843) (lf 963880284506996808) (lf 1351843) (lf 1351843)) (node (lf 4362575901) (lf 8265105215404137693238) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 1108015258624950299) (lf 6510321693) (lf 6510321693)) (lf 8389402689))) (node (node (node (lf 13355835527) (lf 3473723) (lf 13355835527) (lf 13355835527)) (node (lf 90673421184014633310388236) (lf 8265096193911231774748) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 127008023060679) (lf 698134917183275016) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 8560181039900245147660) (lf 7047274535) (lf 7047274535))) (node (node (lf 3288457225) (lf 3195245) (lf 3288457225) (lf 3288457225)) (node (lf 132504104607917) (lf 8264952087519248678956) (lf 132504104607917) (lf 132504104607917)) (node (lf 130305886822541) (lf 1130537656418992142) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167116) (lf 6789194542823244169252) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 153933104447496) (lf 918828892922937388) (lf 153933104447496) (lf 153933104447496)) (node (lf 100617327796375) (lf 117659421818926) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104422856248672278) (lf 1130533260654116912) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664576213) (lf 9076843028238220197958) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 125906229502117) (lf 1080980469741125716) (lf 125906229502117) (lf 125906229502117)) (node (lf 12684992669) (lf 1080969471202017344) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 7305577260705321746440) (lf 16980353181) (lf 16980353181)) (lf 3391755)))) (node (node (node (node (lf 1335435) (lf 3490077) (lf 1335435) (lf 1335435)) (node (lf 11208532105) (lf 6715326497336932417564) (lf 11208532105) (lf 11208532105)) (node (lf 12819226783) (lf 9298167929425630068808) (lf 12819226783) (lf 12819226783)) (node (lf 15101305041) (lf 936857583271591944) (lf 15101305041) (lf 15101305041))) (node (node (lf 13624270987) (lf 3375437) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 8264925058224903012382) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912455614601) (lf 1130534357481406472) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621353597059760200) (lf 1044949472289554446) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3557007381) (lf 3473789) (lf 3557007381) (lf 3557007381)) (node (lf 64324987297813) (lf 1080958476085739564) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159329734856) (lf 882790749182656534) (lf 123159329734856) (lf 123159329734856)) (node (lf 1974385) (lf 9076689888258703278118) (lf 1974385) (lf 1974385))) (node (node (lf 12684861589) (lf 954862087988478004) (lf 12684861589) (lf 12684861589)) (node (lf 516157) (lf 9298077846437966217268) (lf 516157) (lf 516157)) (node (lf 14363033800) (lf 1071964473856475204) (lf 14363033800) (lf 14363033800)) (lf 135805928128694))) (node (node (node (lf 9463472261) (lf 3260711) (lf 9463472261) (lf 9463472261)) (node (lf 15637815433) (lf 95667980976156) (lf 15637815433) (lf 15637815433)) (node (lf 1630403) (lf 1080980466318344270) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 936830095748923404) (lf 1925315) (lf 1925315))) (node (node (lf 112711552835717) (lf 3539285) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384971431) (lf 109961766567966) (lf 131403384971431) (lf 131403384971431)) (node (lf 7181279307) (lf 114359612309516) (lf 7181279307) (lf 7181279307)) (node (lf 15906726059) (lf 9002839851673342902292) (lf 15906726059) (lf 15906726059))) (node (node (lf 954862087519248516) (lf 878307490923020316) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 134702591025317) (lf 9297969756748374245422) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158341) (lf 891802896575283236) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507057856689) (lf 1071971072335527984) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8191210140077751713934) (lf 954868679756505152) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564827) (lf 105565330604086) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 138004548681836) (lf 2056415) (lf 2056415)) (lf 1139548160517701820))) (node (node (node (lf 1543626759) (lf 3391797) (lf 1543626759) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 7527172387765978988572) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670172896167502018) (lf 131955757547606) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 936845488911941644) (lf 15638241477) (lf 15638241477))) (node (node (lf 43433863667727) (lf 3490145) (lf 43433863667727) (lf 43433863667727)) (node (lf 4362477613) (lf 9298167906335885885470) (lf 4362477613) (lf 4362477613)) (node (lf 130306155323595) (lf 828747553117241358) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639757) (lf 936845489583030294) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118209782145159) (lf 954849988058832926) (lf 118209782145159) (lf 118209782145159)) (node (lf 30239992635415) (lf 9298059828740921819182) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443416773) (lf 1130537658029604902) (lf 16443416773) (lf 16443416773)) (node (lf 16577880243) (lf 8560181070686570725444) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351717) (lf 13423370312) (lf 1351717) (lf 1351717)) (node (lf 8389107765) (lf 8855446061760190873654) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 1130538762373087342) (lf 8389369933) (lf 8389369933)) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 3375425) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390292621) (lf 8855401011470265925660) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035937878814244998) (lf 1130485978969063432) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798631) (lf 1098992667683880972) (lf 7986798631) (lf 7986798631))) (node (node (lf 149536802717708) (lf 3195253) (lf 149536802717708) (lf 149536802717708)) (node (lf 3691421747) (lf 7527091331768779194412) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 792718756500865044) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298226494919463764140) (lf 8707691955289546227748) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1269787) (lf 11544059948) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 131953073193006) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577650899) (lf 1130538758212337712) (lf 16577650899) (lf 16577650899)) (node (lf 139104664461493) (lf 1099005866386817128) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10847144912193109418018) (lf 14362632278) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1564735) (lf 116561118134336) (lf 1564735) (lf 1564735)) (node (lf 6510338127) (lf 6789077433839769534472) (lf 6510338127) (lf 6510338127)) (lf 3408145))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419399) (lf 15033983072) (lf 11745419399) (lf 11745419399)) (node (lf 4228309039) (lf 9298167925027583557696) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 7231862342004387381256) (lf 6376054815) (lf 6376054815))) (node (node (lf 13490004103) (lf 3547567) (lf 13490004103) (lf 13490004103)) (node (lf 130304007577765) (lf 131951865233436) (lf 130304007577765) (lf 130304007577765)) (node (lf 40136939708425) (lf 828747552714588168) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 8781316789903305113614) (lf 15638257831) (lf 15638257831))) (node (node (lf 82814444134824463330082835) (lf 3252619) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12282388627) (lf 7896071249239915102252) (lf 12282388627) (lf 12282388627)) (node (lf 61029271330887) (lf 1130512368053829652) (lf 61029271330887) (lf 61029271330887)) (node (lf 62129856700463) (lf 1044949473765949476) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1286299) (lf 878307492130979886) (lf 1286299) (lf 1286299)) (node (lf 1515577) (lf 100067638165556) (lf 1515577) (lf 1515577)) (node (lf 16577650887) (lf 1130531062167699512) (lf 16577650887) (lf 16577650887)) (node (lf 1103514964915290292) (lf 9076897092324469669996) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1089541) (lf 3473695) (lf 1089541) (lf 1089541)) (node (lf 12416508041) (lf 86871887822876) (lf 12416508041) (lf 12416508041)) (node (lf 12953575609) (lf 13690847308) (lf 12953575609) (lf 12953575609)) (node (lf 106994141370981130044981282) (lf 1098992667415445512) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3020005387) (lf 3539277) (lf 3020005387) (lf 3020005387)) (node (lf 61026184060967) (lf 7084369466302363254814) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035269) (lf 698139315498287116) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 9076861011850404134926) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801187861) (lf 3473791) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593222676) (lf 9298113870836938735660) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 138002669158422) (lf 1728595) (lf 1728595)) (node (lf 7584194665) (lf 9076861025044543668262) (lf 7584194665) (lf 7584194665))) (node (node (lf 1302559) (lf 13087703092) (lf 1302559) (lf 1302559)) (node (lf 516139) (lf 116560312827956) (lf 516139) (lf 516139)) (node (lf 761931) (lf 114362498113606) (lf 761931) (lf 761931)) (lf 2056435))) (node (node (node (lf 11074117765) (lf 3457325) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279761125512) (lf 9297969746852769595420) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 55531042054213) (lf 1080987063388209230) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 6789077436038792790028) (lf 1876069) (lf 1876069))) (node (node (lf 918828892453707914) (lf 3359067) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7010555477762724118670) (lf 963857187447881758) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1053954476615417994) (lf 1130537656284774412) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1941613) (lf 1062963871201722388) (lf 1941613) (lf 1941613))) (node (node (lf 5838725143) (lf 954852741669879836) (lf 5838725143) (lf 5838725143)) (node (lf 6936804533563976614036) (lf 7896026214343152943150) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509879364) (lf 792724804284579878) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8892402629997261095088) (lf 9076680890955053170744) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12886196380) (lf 12885450816) (lf 12886196380) (lf 12886196380)) (node (lf 1400987) (lf 7896125297933001785398) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 138005219770486) (lf 2056395) (lf 2056395)) (lf 1024113))) (node (node (node (lf 4765048839) (lf 3424567) (lf 4765048839) (lf 4765048839)) (node (lf 26941055082509) (lf 8265060165114212745244) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630279) (lf 138554572243056) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 7305739392490930634764) (lf 16443547845) (lf 16443547845))) (node (node (lf 86871016292486) (lf 3178857) (lf 86871016292486) (lf 86871016292486)) (node (lf 106114751783085) (lf 7895990184446622285868) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510062301381) (lf 1130512367651176462) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057823917) (lf 936857584211116054) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 963870386419851398) (lf 1134996726899245086) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101717107957911) (lf 1008901980485697582) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 1130511270421233712) (lf 1761367) (lf 1761367)) (node (lf 68727329415221) (lf 1107999870696734788) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88255274414894044026257412) (lf 13691543628) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559221) (lf 7896107289032050409536) (lf 12953559221) (lf 12953559221)) (node (lf 16980386013) (lf 6789032397843495747592) (lf 16980386013) (lf 16980386013)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3424537) (lf 1335429) (lf 1335429)) (node (lf 15503515783) (lf 16107044931) (lf 15503515783) (lf 15503515783)) (node (lf 516143) (lf 8855355999663247949896) (lf 516143) (lf 516143)) (node (lf 15101321431) (lf 936839991085285384) (lf 15101321431) (lf 15101321431))) (node (node (lf 1006739467) (lf 3342661) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 7527046288075924013086) (lf 130303739076749) (lf 130303739076749)) (node (lf 1477237857281687560) (lf 891797947497889800) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16577781959) (lf 936838891976294414) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 109962706092076) (lf 1482805) (lf 1482805)) (node (lf 12322920480632667160590) (lf 1130533258775068692) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507192058031) (lf 1107999868549251108) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1286173) (lf 1008901980485607470) (lf 1286173) (lf 1286173)) (node (lf 4362543157) (lf 105565196386356) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 1130538758749208632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7986896983))) (node (node (node (lf 4630585349) (lf 3195173) (lf 4630585349) (lf 4630585349)) (node (lf 11879620745) (lf 94568469331996) (lf 11879620745) (lf 11879620745)) (node (lf 12953526449) (lf 8855401037858544992332) (lf 12953526449) (lf 12953526449)) (node (lf 1876163) (lf 936826797213990924) (lf 1876163) (lf 1876163))) (node (node (lf 5167751181) (lf 3457359) (lf 5167751181) (lf 5167751181)) (node (lf 91277957943850287122169894) (lf 100066161770526) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595131529) (lf 1130494775330652172) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145161) (lf 9002749779680795328532) (lf 16175145161) (lf 16175145161))) (node (node (lf 99516339626117) (lf 711654507528044572) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 9298167914032467279916) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309199059) (lf 1130534358420930582) (lf 16309199059) (lf 16309199059)) (node (lf 132507192107241) (lf 8707691961886615994416) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10551960982613777399822) (lf 1008906383028650038) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564861) (lf 123157382692916) (lf 1564861) (lf 1564861)) (node (lf 679963) (lf 1071965573368102982) (lf 679963) (lf 679963)) (lf 8389566557))) (node (node (node (lf 13221798021) (lf 3457327) (lf 13221798021) (lf 13221798021)) (node (lf 3154485291) (lf 100066027552796) (lf 3154485291) (lf 3154485291)) (node (lf 97926681079912863791333380) (lf 1135039055815114830) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 6125057699778824273932) (lf 7047258149) (lf 7047258149))) (node (node (lf 2080497675) (lf 3490139) (lf 2080497675) (lf 2080497675)) (node (lf 8781505959783715618958) (lf 8855392005370522796062) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928551661581) (lf 698140415144149006) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 9076861015148939018260) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47832447049751) (lf 10940022812) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 7822284274044454305838) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308438262509764628) (lf 891803996086911014) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1990771) (lf 1062963873617641528) (lf 1990771) (lf 1990771))) (node (node (lf 15033958556) (lf 1135014321366990912) (lf 15033958556) (lf 15033958556)) (node (lf 1548349) (lf 1008906378532208694) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 1130538761970434152) (lf 6510321749) (lf 6510321749)) (lf 925761))) (node (node (node (lf 13355786375) (lf 3359035) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 1008892084881047580) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217785703672605851654) (lf 138001057775643) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449944167) (lf 9076626823570268815372) (lf 7449944167) (lf 7449944167))) (node (node (lf 783713206178758790) (lf 3309929) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 132504104607919) (lf 7084360466799689891884) (lf 132504104607919) (lf 132504104607919)) (node (lf 130306155323533) (lf 1130531059349127182) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590573) (lf 9076861016248450646038) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3825393673) (lf 864785697394393132) (lf 3825393673) (lf 3825393673)) (node (lf 101717107859607) (lf 8855392014166615818286) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 138002669371440) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724936101522781798484) (lf 1071971073811923014) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12148056197) (lf 1335374) (lf 12148056197) (lf 12148056197)) (node (lf 12685058221) (lf 8855355995265201438784) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 9076428662987640897544) (lf 14832803997) (lf 14832803997)) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3391773) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 16912449603) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575583) (lf 8855392028460266979400) (lf 12953575583) (lf 12953575583)) (node (lf 193520556818524) (lf 936849886690082824) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 11476770955) (lf 3342663) (lf 11476770955) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 7084333437505344225310) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 110514274869385) (lf 1044920334828765192) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 936856484162600974) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 112161729380396) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178579145) (lf 1130494776001740822) (lf 132505178579145) (lf 132505178579145)) (node (lf 131957436268718) (lf 9076590809066900946982) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 10478164998020038606860) (lf 13087653934) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953526455) (lf 7822338320538517733428) (lf 12953526455) (lf 12953526455)) (node (lf 15101239497) (lf 138002669535300) (lf 15101239497) (lf 15101239497)) (lf 135805995245751))) (node (node (node (lf 2483200005) (lf 3326245) (lf 2483200005) (lf 2483200005)) (node (lf 15637717129) (lf 783712102304301084) (lf 15637717129) (lf 15637717129)) (node (lf 614467) (lf 9298167931624653324364) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 6493920523659648335884) (lf 1892547) (lf 1892547))) (node (node (lf 112711552835723) (lf 3424597) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403519221927) (lf 8265006123018195828766) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560226109437932765320) (lf 882790748511567884) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13355938164705535279146) (lf 8707655917696434176020) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 954848892909928580) (lf 810737553593761820) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916265447573) (lf 8264952088618760306734) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309182611) (lf 792723704772952100) (lf 16309182611) (lf 16309182611)) (node (lf 132507192074417) (lf 9076689893756261417008) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14966579351) (lf 918839882200670272) (lf 14966579351) (lf 14966579351)) (node (lf 2056381) (lf 138550545711156) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 127557308735592) (lf 1810635) (lf 1810635)) (lf 1139548161054703836))) (node (node (node (lf 1543577607) (lf 3211569) (lf 1543577607) (lf 1543577607)) (node (lf 15772000427) (lf 8855301932278463594524) (lf 15772000427) (lf 15772000427)) (node (lf 112713432342661) (lf 131955623329876) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 6789149493632830849036) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154370575) (lf 3408225) (lf 3154370575) (lf 3154370575)) (node (lf 62125695688749) (lf 117658348077086) (lf 62125695688749) (lf 62125695688749)) (node (lf 12249124504285601153036) (lf 1130494775464869902) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104396091627) (lf 7305658333195195957270) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 100615985488007) (lf 1135014318951071772) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772698647) (lf 900815588220796974) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319253) (lf 1130531060959739942) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662547) (lf 9076843020541638803512) (lf 16443662547) (lf 16443662547))) (node (node (lf 1368227) (lf 13422362659) (lf 1368227) (lf 1368227)) (node (lf 8389140541) (lf 8855401025763917086774) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 1108015261108060268) (lf 6241820749) (lf 6241820749)) (lf 7584096321))) (node (node (node (lf 11208417415) (lf 3506491) (lf 11208417415) (lf 11208417415)) (node (lf 90673421238059478307651596) (lf 8855392004271011168284) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127007083520135) (lf 1130480481410842632) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449927751) (lf 1044949472155336716) (lf 7449927751) (lf 7449927751))) (node (node (lf 3288440841) (lf 3285391) (lf 3288440841) (lf 3288440841)) (node (lf 16174817457) (lf 98967589650476) (lf 16174817457) (lf 16174817457)) (node (lf 130306960629901) (lf 1130538755930636302) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368016167084) (lf 936845490522554404) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 153935386165268) (lf 918841537910636588) (lf 153935386165268) (lf 153935386165268)) (node (lf 105015642742935) (lf 8855446057362144362542) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104419007622332438) (lf 1071953478740197424) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139104664576181) (lf 9076861042636729712710) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8412526040113556504708) (lf 14228414548) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980091053) (lf 12885540928) (lf 16980091053) (lf 16980091053)) (node (lf 9298167940976408625308) (lf 936830095480487944) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3490059)))) (node (node (node (node (lf 1597579) (lf 3522845) (lf 1597579) (lf 1597579)) (node (lf 15637733541) (lf 7526983236581629083676) (lf 15637733541) (lf 15637733541)) (node (lf 864796144030826654) (lf 131954818023496) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843409) (lf 8781541966586139164680) (lf 1843409) (lf 1843409))) (node (node (lf 13624500363) (lf 3391821) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 8855220868584682405918) (lf 1433647) (lf 1433647)) (node (lf 15638012103) (lf 1098963530357309448) (lf 15638012103) (lf 15638012103)) (node (lf 1621357445551800392) (lf 1062963870799069198) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 5704491029) (lf 3539325) (lf 5704491029) (lf 5704491029)) (node (lf 93089501971846011145191444) (lf 11543363628) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 131955422757064) (lf 1130511268676403222) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856946281) (lf 1044949473900167206) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12684861581) (lf 1008905283517022260) (lf 12684861581) (lf 12684861581)) (node (lf 499763) (lf 1008905279020580916) (lf 499763) (lf 499763)) (node (lf 15034138824) (lf 1130534361507938372) (lf 15034138824) (lf 15034138824)) (lf 1112522164304265398))) (node (node (node (lf 10000343173) (lf 3309863) (lf 10000343173) (lf 10000343173)) (node (lf 15637880969) (lf 7084360458003596869660) (lf 15637880969) (lf 15637880969)) (node (lf 1663171) (lf 14227767374) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 8559955859918876213260) (lf 1925283) (lf 1925283))) (node (node (lf 112711552966797) (lf 3359063) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384971407) (lf 7896125284738862252062) (lf 131403384971407) (lf 131403384971407)) (node (lf 5167996939) (lf 138002669076492) (lf 5167996939) (lf 5167996939)) (node (lf 16040943819) (lf 936856484565254164) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 900805692213452828) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 7084369475098456277038) (lf 134702591025301) (lf 134702591025301)) (node (lf 46734814781461) (lf 114360215437339) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057660081) (lf 1098992670099800112) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12953313437) (lf 1008911880586788928) (lf 12953313437) (lf 12953313437)) (node (lf 2056383) (lf 9298023804341949300790) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 130855843618926) (lf 1826971) (lf 1826971)) (lf 9335178535360133824700))) (node (node (node (lf 2617368583) (lf 3424565) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 8855337961075482624028) (lf 1417261) (lf 1417261)) (node (lf 7822338331541218279556) (lf 138552827412566) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 8560081960708442816524) (lf 15638241445) (lf 15638241445))) (node (node (lf 81605370723245044522893318) (lf 3514795) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 7583703085) (lf 131951999451166) (lf 7583703085) (lf 7583703085)) (node (lf 114912724082829) (lf 1130504671069667342) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127639725) (lf 9076590800270807924758) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 819742003734659206) (lf 1080953531370700830) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 65424633159703) (lf 918829986730311726) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295802005) (lf 1130538757541249062) (lf 14295802005) (lf 14295802005)) (node (lf 16309182643) (lf 1044949475913433156) (lf 16309182643) (lf 16309182643))) (node (node (lf 10773132750418740527108) (lf 1135017065582231619) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4094009373) (lf 123157516910646) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 1130538762775740532) (lf 6241755165) (lf 6241755165)) (lf 3195139))) (node (node (node (lf 1122313) (lf 3408193) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 117658213859356) (lf 130304007577771) (lf 130304007577771)) (node (lf 8486466154191170060422) (lf 738675560167014408) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 1107999866938638348) (lf 6912794663) (lf 6912794663))) (node (node (lf 149536802717704) (lf 3277173) (lf 149536802717704) (lf 149536802717704)) (node (lf 7717969971) (lf 8264961094718503436332) (lf 7717969971) (lf 7717969971)) (node (lf 8707854109071898132620) (lf 1130500273425743892) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007367613317292) (lf 8781478931584518651940) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 237595) (lf 11543273516) (lf 237595) (lf 237595)) (node (lf 9076653869361651925142) (lf 9298239972726016966702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134423) (lf 882806692436803640) (lf 14430134423) (lf 14430134423)) (node (lf 139104664330421) (lf 1108013065641574504) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10847144907794593103878) (lf 14362001475) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362592311) (lf 9298113881832055013440) (lf 4362592311) (lf 4362592311)) (node (lf 794719) (lf 7305586267904576503816) (lf 794719) (lf 794719)) (lf 3457297))))))
set_option maxRecDepth 524288 in
private def p37588 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44760cd81cea237034400351199e1a15147565117891600bc21990c911d205bc0b889131da63ab4445819b08a214ec831511582de3b4a889c87b112d44460048015221f158419f813aa21b234c41f510b8c921a72884c6890f46441e31d871a8b0b16142bf85caa20b234c47751038d3a4224880d06f11cd43fe15381fea1fb18ec3c050fb9d1e43e60d98162a1ef3bdc07a90931d1d43d603d8ff2a1e71d543338644a1e3199c2ae907690a710ec42950ef805e113c264816b01ea03dc7568e8f21d6394a876c04521d7066c84d50e986be433a873c87b11e21a62872c483092a1a743268f02a1c700b40148e52a1c319ec2b78470a1bf06dc85b50278ce21e4c3e387cb0d3e409c1c843838d1e01bc23f438187020ee41c150dd807a1e8286dc05d011e001a833c1d120cd43663c083050dfd433e0e990cea1af074c1ac820120f61a7a86ac58908fd434e006800902bd43460048160a19f19d4031820095f310f423c435180ea11f21a6c35107620d32577c58708f1059e0b38b9107c22bba0b3c3d707a20f4c57c416382ce00540b1478b821204d23c2c76b14f11bfe3c5862d0f091bee37f862b0df5433628a85e50a05432e48e884791f2211a425c88710954326339869ca18f20e444881ff01b6422a862c24f0561430e33581f6a1830de41b98242a17f1ae438950bd812a03021b6c7550f050da61b68369079942ee20d841d042d42e620c837aa16f04240b050b58c5218ac38950b3913e246445550b1815e299a857c333026942b633986751e3542ae084813aa1531d34853c6b90df9429604a80e48f430254062479d8f3a18d43d050a383ae4286348821689b3105426c509f86c62494433c90f10cd427614a829d04aa030a84dc095018542660c681870185425e2978760a12b1dbc47488fd922623f2849c09501cd42460ec82550049423e1ac8200a11b005c322508b8cfe422621a846ea10f10d4033847091ff20cc47b88fea10b0c041e65083809a04da840c1d70d1a191283fc90710b141f634d81ff20f71c5c47348559222215281cc015207141e612982c6916f243c45b5077887612b40218462a0eb19143d3875b0b95079e0e88fcf03cd41ce219844ea0e300cc01d8e3aa0df244444841e383a2078a836c06b011541ae34086b0a0d31e9c3ab85caa0cf0c5c327803703c941963bf87baa0c7042409b40c7818e002c0655061830210240a281aca0bf060420680dd035d41763bd87750c89136612982e70599135626a85a709b1416e2ba90598fd2209282bc7c718c1301e3e38ad89807415c60187c7180d415e3e787cb18c51ef62f887bc827b1e943dd87bd0eaa198432241398272003409e5055809a117a829c01b002a184c07347e1800e1f843ef50518d7e131a827c09909be0312240c0790901203e487880e890310f42c6868f0901413632e845ca0971c8c337869ea093193c0f1500f887a403a823c5610b35411639c80eca087161c23f504181360aec072503f8f2a188c34e503d836640ee0b090398036039a804c1cd0bd2071a002c0050002402281bc309079940d62f584fea0670c041be50318366039400d8160a05f0fcc1fb81f6a05b24444735005830e4012815cf8b14d202bc517502982120592813c8ed204b23dc4365013887a404a811c42d0799408621d81d5009e009230ec61d09ce1472480c66309e211723f2c7e5120133c66798cf10b95407e41788e8a03b19ac0278460a037234c44650198366057c00d80e4905f244c4175017836603aa80ac7550f3d404e2c4849908f540463429000a01f162424c847ea01b042c1e6500b82123fde0258345027520de0d98ff68fcf1f9c41b40a1831a0282804c64d0d3a3f242285007898e172a802c5cb076e0692801c43d08f5400621e847c9fff1a2c34982c89fe710f47f94ffd83d600920b4c01b02d13fa620a843090433fa44104ffb8a1a3fe63f588269fef039c00d815e9feb1ae43884ff38d2611f27f8c1d7042d3fbe1f384309fdb043c0af4feb8212057a7f4c92311a904c6098812d00493f9e21e84809fcb10f434984809fc7075c34982169fc3179428a84fa9fbf0fa421848a9924622a2404c8f710113f762f284fa9fb7241c4954fd98bce3f5e1f98fd58f4a1ef27e9c913111522fe49188be915f200446b47eb8fd622ba422c9191089230e46f88c28fd31fa44604fd185d610c27e7c88d11a620d27e6c3e91f653f2e42f890f10313f26445891311d13f1e0c4818d01cd3f1635c86f69237217c487891a9f87094c1644fc18d061ac27dfc2530de207b414a4fbd8c521e6a7ddc6350c761c427dcc6290c561c427dbc6890f353ed60ec81db07993ece12982989f6320e448888889f5f13142e54fad87660b2240bc87f1003246440b47ed8fda20027d5c1e907de0a4a42ec91910b93ea621f84410b953e9e26f85ca9f4b14a42ba4fa380f211f27d0c3011f3f094c1f783cc91c305fc2f081948fe31fc445f857490a7199c2314719905a1c5e488883881db1c5c319871881d703ac00980ec8fdf1fbc42947dd8fba2384313484f91f2213a426c9231099245e48c89169f3b21f47cdc92310413e66494882991be20a2490c92312413e5e1f782949f2b189c473891111c13e4e3f6881c9f2305fc05581971f1f03f47c6c81712321ff27c5c0ab015a2c5a7c4c4c309f1) (ReplayFast.packedGroup 6 0x20c241808b001643da8d0c0f3227a394a8cfcf03233b010c045518f9da63bec8b391991c16020c241918ea33301fc120516982e23ab28b3c0831e0e459c32e8f03090e08ac70551679e0e3bec041822b1c16121c78181711d5a44ce2af913290df248c43783aca28b3b4c897cefb223305bc70540839e0e020c88c914500ea3a3c0378e0b01ea44ba8a2c06f1c1601e48b3511981063c1c8b4823f223144d68b190771e05446678380831c1645a488c912f225b01c407a8e8ea24b074c89651199c163b4c89a816b1d5a466403e8f051de619fc0e9916900a6002400a823b22be3bdc787868301ee394c8a2819b224a04d409b8f03072a0e6488c81cf227607fc2c8859702920b645f3519b8eaa1e628ccc22922d1465e0cd8e52a2d33c148cb806d1de619fc0348e8f00d63b4c77d843500a6002400a80131a8635040b68ead047a457c8638ef71e1e244407988891ca645a40cd8f03026e030c29d91630992112a8cbcf051c163bec029916700ee01c47798e8f0cfe44d421a81711d5a03c48638e53122244a44449195a2c644e28c9c6770a1242228c8c3f3068d40ee1ab913a81073c1c0418e0b231a020c7058f07047e3c1477d91911da608ac11e8ef31dee40ec898c4b5011544368988feaa07719fc03381d30016003401e8e5301e63a3c0d980e502be40ec14f8353221a22528c8c4b5231f022c01f816d1d59463621e8685094611f28c5c5610b41462601f808aa30f0fa414951858876118a8b9d13b211e0d4c8b98f0ea21b4434101485590aa20e28bbc3b3058d44f601e808a81073c1c89e808282d305a4072511386ae0802877c4f508c90cde21d804922ed020e78280831df60cdc8974083810605bc0b88ed31d5a04248b191291ca603c48778e8f1de606cc88981610b163c3a8b1c55f0ac2458c78151458c8e350c6a09184866f03dc72980f51d1e020c3238d431a820cdc77d82291de645147879185a2d23c0c3298f0d0eaa460c756816b1da606cc2c5837302c5460e19f85610f0d0cde0b781711da63ab40d980450336042483181610b220722195c33706560f32847c1d3211d444e02c835922be44ec76988412226085a8c0c0f71ca603d48218e8ea2ff066c061516d8cfa074c0ff916d040145f60cd81c6a2f31a1421e9178a2f7186c2ad85a0a2f3127c86a50f78366039a877c0f7044a3bda041c083227a3c1233dc6370c72009210bc1b30cf6016c81d40838106085c787805b21ee3bcc8af8ed303a619ec8778e5301e23a3c0d9903b112a234c41f913b03fe45b61a9829f203140ee21a84710ace40ea8afc43506be438489d9147a21a2252877c2171e1e451477b867b00b643bc74790c71222222421a916d22bd43be0e9867b21dd45160e9867b00b603d407b8e8f1ca643be877889511a620fc89d81ff06a60d7c14f90191da543de10b8f0f044a075c02d8d431a823bdc07a80f71d1e394c04a90ef1126244c4459145004e00bc0158f031d5a10ec875802509e6138c08685cb037643da8a2c43522da4512877c43521c23b4c821c1b32125085e82190ef042e1cf411d8efb044a3bcc89a816f02e23b4c75691470cfe10d402c81d3051645bc89d81ff06a60d5c14f8ed305f2162c0b18165037e006c00680c0a1df43bc77b517789ea1182877d04321de451407a8e8f02de3b4c1bc858b21f145d627984e30b95085e10b9043a0863c12829d0530b9545ce2c58164a28f394c2c580f1226242da10bc2171de643bc77b823b1df605bc0b88ed31d5a162c8a390b722e3394c0d980f11d1d451e89a843500b245bc89d835306ae451a8b7c83b1226222c8b6c16f02e23b4c7568109008a066c89c8136a1df3bcc03f82d1048203dc72980f51d1e025433f805903a61a0c6a18d41226a45a478190ef223207fc8b5c29f01d1446607b8e53086a20ec420891310f6222c44b844f08a211c4264856721d6405488c50ef886a01641a9837322763b4c41d8913111643bc0b580451d5945a621d865d09560124230846309e6138c2a885cb0b0618642cf5043887a1a0c24f9042a2cf445477d50eb808a03d48758e8e842f089477b80f501ee3a3c10b8e52a2cb066c02280c2842f08940eb868322ce1d241619165042d459e1128ef704523bec78486831a86459c3aa8f0d0e56108c3d68c0918ce0fb43dc51678f36459604a820501d1458e3298f0ca2c31d641e6515f84763bea8aece8f02e23ab40d990b6a17f1cbc85f515b9226238c313515982d63b4a3f2c7e5111924164888904a2af158c19f8786a2ab0254074427d808a066c04b827d0181454e0e98059211f19f48475151886600bc228514f8e5e1a0438a514d8ace452e1a98164a2931d543cd5133887644ca8a3c1711da63ab42c59028a28b08a477d51439002208a8a0c25b079944fe0e9867d06be080289ec685087a127c23e5133809a44ca89dc1d30cfe08023fac7f5012544e629d855f08a23c0a89bc91911ae185a89ac027005e00ac7568f030abe10ec32e91338956118a898c1b31d1d44be11d8ef6a25b0a940ff512b912a44340ff51298336011483150ad9de6074c856912704723bdc152872921ce07fa893d0ad1de63b4c77d8357224e433a863c1d3218d449e39390e7a1ce2102892c19b001200542af813685130a2413e83cca247162c3ce5121a02a3c3288fc14908e1)) (q (ReplayFast.packedGroup 6 0x469208dc1d3010612548728f0311d2239c219864d1226244444587df107211440ff811b2235431e03c808320520d4c1b78ef303a60804420887b11e21a7487291630b3942863cf8ed32256138a803c43308a11e7e10b808321423bcc33a879f1e1e43a4420887b11e21a74872864b0c9a3c348cc8f028f3f42847798e0b042e05ac756879f1e061254882479f82d63ab434780830cea074c21e8d431a8210cc326802f0d3a23a447389131222222c3ef8839089e44e486784c90b360d4c0a0861b0c321e7c003863b0eb6023480350a1a346138a7f2c7210d35138e7058efb09c6014c02b805522ba3b4a271c0831df63f947878671042e451427186930d163bcc785872121ad138e10b80791fca3c3c21e8e0b08fe05c424a8ead1e0642dc01781b309c6445c7474fe588fa3bdc7058fe500b2015c02a8ef31da63a3c15a90a09fcb085c3478e0b010605c40b78ead1da601e48d38109216e12540b281b31e060d4c1bc8e8f086619340178ef3226e074c33a916f0401242e0e982008c47074c33a9112842f11f477b8e0b01063c1421a867300b6443410b856708e22254469883f11de242c86486230c9619347868f030aba43bc89b8e8f085e3f94756816b1da6162c03882211e1e45b47794fe5867e3f941cd8f0f06a61e5210bcf05221a382c02d847d1dee444478791971da646a477991ad1c16058c10b889511a623bc8d79170842f382c02d80830ce6085c7479137235e239c48890c6a35f020c7f690c91e1a1934781855d21df012487751ad810619cc21a8d431a820d4c1b583672276210443d889711e211bc7f690c90d3e3c34323864d0e3a3c0c381855d1e1603b47dd82b30f021e1c8d5c3f3079946a6782910d234711f41108ef6842f01c410b5197a2223c3c782910d1c16016c23e8ef722be455e1108ef2a2233c14886911122570dcc3ce511983a6464c155912aa2233c148868e0b00b6020c339843508fa3bdc34b8ed304423bcc0b58ead222212dc7f28f0d0c96432447389111072224488f90cea22f44a489b510d9df6382c02d80830ce610d434b8247222e159c238889511a623bc48591191da6162c03b8f0f02e24324756862322c61e548948353226e443288bc0830d2e091c77d8e0b228a01dc0b88ead216e06cc7479137008a44a42af9163222e3c0a89bc0f11ca5428603b81d706f24282877c43b010619cc864910b0c8e43bc784503f8cea074c100884110f623c4486903ea25b066c09a50ff83a643fa882c55f0b392306460890f119543ae33a9124a1c701d47f350538c9a19bc391869aa08344dc45a4fed8c9643227f2c7550cce455a446c72d010511f616880830d2e092c23e8ed3048a22347054f0785060f32446c36f00ee350c6a080f501ee3a3c72981b320323fb482082c1079a067c21581c688fb0b440418697048a382c0b58ead08fa01ec34990010906125478184f30b0e3c3c33890e5005e020c326843311d2244c445844f099203dc8758e5289e701ec7f244e3810619c424a8f030866120c8ca888d11a623bc872447d9c1605ac7568057027e0b44041869704960914782848908fa12dc2af804d1e0e013421d81d71a86350407a80f71d1e394c039809521d6009427984e3021a414a80ac399039d3c1e0418673086a0b442cd861b0c321cb47838f0f21c22254882869e9e0f10ec04186971a86350434883710f3e4054316875b1e1a11942e584e11e121d343db85838f5a319a23ec0831e0a1224339843522f644442b38471112a234c47785831e0e009c01790e31e0610ec2af905508c613d4323847d1e113c1e0418f050ce610d4244856708e2224c489888b03ae350c6a091950b4203d407b860f1d1e394c7d4858f00e6025402285350049160e888917b1a8635042c1857d0b96020c3398435091244442b38471112a234c47780f71ca643ac2728f06a223020c24484350b3a14ec2af91631e0600bc2288fc921913c1e784886b8c9211f6394869a81073c1c4358685087a020c241911108fa382a888cf0710d61a1421e808309063e8c888912d06be465c78751799082189c43d88e4a2cf01e48bc51158aaa172a7d1cfa31da5444689681d300b2465c787867d0402210443d890d0106120c783886b0d0a445421e916700f23b4c0b58ead22223c343a891a30f29469e21e80790b1a11fa8d1c56708f1465e783886b0d0a10f48cb8082a25b3c1c4358685087a020c241912d1de544564358f070d0a020c241843d222a11f6037847ca22b3bec705886b22ce01e488a519789062bba8b3c86b0106120c8088f06a25b01ec23e486b9e0e44b4705823f22ce21ac77b51818842071a8b3d12d1c1608f4783486b9df6459c8968e0b00a63c140358ed300da3bcc81d8839122221ac0348e8f06ae002400a8423072205b418780f31d5a465c09a512da2ce3c140418f07090e3c0c8998ead02e23bec8d18ef702d644b476948f5922623d28b3cf0522ce468c8c047f992221fe28d1c23b1e0d4606783823f1c163bdc8c091a2a34b1f0478551a39e0e020c2438f03226645668ac8eaca2cf3c147839167234608f470551a39e0a3bec0418f07090e3c0c8999168a33315742ce51338cba44ca481c8410ee621ec481518f836605828b3d1672332382c77b80830906463c8d0d1a11d1d45ce0339172a31f459c8cc8e0b231e) (q (ReplayFast.packedGroup 6 0x61c0d241f783aa07da22fc43b08bd119621d84648d8b1ea436247bb8f4a1eea3dcc7a50f711ede3d287b688ff10f423f430d83b60c3229cc4410a7106f60c481bc8f7f1e943df44618876118222ec43b08b9210634791a68a7f01ec7f1447b8876407223cc4eb08c1032e1e083bb06f9020e23d8f050196019c77980611d1e11e4041806b0a7e20dc3d7c15b040a03aa29fc47908f63c1406580611d1e22d4041447b88f2128421e8479010601ac2c4847a840319d40e98bc104010a7619983cc810711e4769808300da14fc77d816d1d5a46247698479090612843d780651e090a5e14b83b3053914fe23c822701073b4c779889108f2018c06580830cea1acc787835f0a7e3bdc867884110f623c423c913701061a6439188591e15238e037808a91233b4c77980630f5e120c7798efb08f2018c065806f11222074785489186ae020c33a9137219e210443d88f12141223603790009117066c436c1350fbf006c06047af88f2032c04191370d663c3c33887af10b23c2c3ef8ef3207a435242cc4a1107301bc40ec68b20011f7e250806f1fe51ebe041847901961acc7878671094244dc0378efb1c163fcc77946b389420e0e21e8587070515ae35c86f48a7f08e423c4463834e073215ec673224240b486440cb88f20af411c8ef708c6032c75643378cc60cda065c53f090611e40418f05090a3c0c021906d1da60414065808308f23c1429f84851e06010c241913703f2074c3398435011601a474782a5215a07fc784883b0cc60cdc4898e530fbe00c486d44638196020c77b84791e0a14fc2428f03008610ec241913703a619cc34b855f08c618a431586631e121ca434c88e7122220e40ff829f054e3c2c3a687148a7f11e415e90d508f214fc76991370196074c0418f050ce610d486488e7122220e444881ff08e20a942b388b51d1d14fe89b80cb01063c14237c1d30ce610d486488e7122220e4448911f0401114620c8fa0857b032c0fc8f0508f2020c77d82bd09061214781804308a23ab40b6853e88a311e4021843b226e020c2af84630cc63c2488b9126857b020c0658efb226e3c1433984791a7e43ec70590c91d5a239c0b689111da6113c41c806b22e63c0c00684ad0115032e0418f0508f23bcc03680cb090612148cf41a3903a0eb446f887681973bcc22880cb044e11e2065cefb08f243bc75690e508f201b40418f050ce610d46a18d411a7e432447488e711d623b44898911120e23dc445889110b224ac436847108de159c30181a31e1e1a4444684e31da615ac0a481470196185430c861b08461f641c883dd0f321d543ad8f0d0b961ebc25c85b1118e248c40a8195057a157c8ca859722363c0a15ec76b0f0a070456840cba1ca11e401f859b0a76157c8ca8f03006a112c72984c90336032c0e7909b04be108474780db05c5068e0418f050ce610d487290c911ce244444884710ace23b447b886d11d2244c44588e308f200fc0368d431a8243847698109216e059420d835306ea108c1c8830f0f1604ec2af8561232a3c0c7868003006a1d443138e530f821acc0d18f0b079a1a3415e871aa23744f401a8e5289c7042488d445188f23bcc113847900da3c1477d816d1da611441bc858b0446138c0b18ef71e0606cc25691a088a33bec23c8f0f08a243ba813c1b301c9114689b80831e0a19cc21a8479219244bc47488e711d618544898911120e222c448892b08461cb423887d9204e049418d81211e1a114489a513788f2020c325864d1e1a44d68788f02a25f020c7828673086a11e486488e911ce244c488888b112211c42b3859b0b3e14ec2568f0300721142895c87b108144860e9843510722244100914d08e1446e1bc8164a22f00fc8365113807e4446036808aa21b131427f50fba1ca11e404186730d3a239c48888390c463b4c035810922e543be1118ef6a1cb11e404186470c9a44d286ac2391ded431e021907d80d2022a81fc00b01d140f60e982a70e4641f27d1d07b0d35230644a88d311de150e396869a8a7f41b4769444f807210d447488e7122624444458891089e1144238846f0a8614fc30184bb0b6223042ba4e0ba11e2f0683d869c916b01ac81e44e388f2088c04186970b16430434880390106193433984350d3a23a4489888b08a21514890447d86b615bc5e044799c16020c08d8483091612247818f05087611e4029805900ae3bcc769869321a911e670580830236122c781843b09123c14241847d1dee22d47d1855f009a118c31486671e1a11e42b385870b123c3c769867109c61d443ca890911ee20f486791569f4722d470580830236122c781843b09123c14241847d1dee3e8c2c48079044211fc779866d0d163c2c81f884110f623c48cc8f0d0c9642863908698a07f10ec03c847f0d163c2c0e9866d040207fc1a982ab21f53e8e8ac8e0a95df1a3c57748b59c16020c08d848b1e0610ec2448f05090622d42af804d08c618a48978fa2916b3bec8b48e0a902f246445a479f902e109210bd0690b96044429c411b88fa3bdc7058083042e046c2b385870b123c3c769805702de3bec271903f22ad138e1af9156823711f477b8e0b09c6046c02c91568237138c10b847d1dee382c041879f1da642847878671218e3ab40158079207a3a3c0418f0f0ce2431c756843d04423bcc08d847f0d16) (ReplayFast.packedGroup 6 0x45b68898f8322ce3ddc25a8ff31e4e4466033806b0c463d0c045800b004e010401e8f111d06099c0f191191059457e03183571215444e3118f431fe63c9c33a91131eee01bc250916d232a1a64473871722be018c77791978b1240628cac64d0c96458e7b490f11f0d457e33a81ff054e457a889cff31e4e19d43118f4300ce444c7b490f1095a3e1c325916322731c5c473872d0d31444e7f98f2700ce19d46ea864d090a432410083571dde113c03582bd02123b3a7f9d1591fe5444645b88789fe708747888ff3062e444c7674ff384563e0c888804300823da4788864d00da465489c8ff31eed465601d848503ca407c8645139890612842568f771ed2432401d913911d1464e41788e90d35463644787e703c945ce033867f21fd45c6473906f223e159c238516f84523d628b6c72322bd45ae0cd81c8a2d33e047b4865d08f14536034913ca2970104045512f8cae078c7e79006a203440423846238c4644ba863c06f2319188e11c8f590c464534767823d045e3e0c788867520ce193c8a54623a18e3a9c02f914d1d9e3e0411c8f5922d23da401c822f1e22195c18b81e5105a1c5c11e8f830cea188c24281ff1dde3ddc155887b0d163e128b4d169045e3c428b4d14d1d9e120c11c8f5921e23e1c18d90c71d4e017c01b865503ca20b438b9163047a3e0a8b1d19d0c4601ac777515f903a3e128aecf7700de40428a6d14d1eee01bc2509188a29b431c7538061007e088c7939159231208e4035823d045e3d647778f831e222344327883b105e44ec2428f811ed240742af8f8708be0c6427581e500663a0a89dc357040144e641781e4a18f01a411e82391f063d648638f6922ba44e42428f811eee4624767890702da3bba89cd15d218e3da41178f11047a3e0c89c8e830066193c11c8f590446453489d803f1f021c747679067106a406c83984c90a3d4576044914ca18f12b4863515989663e028a6d14d1f01455e18783191f0e158409d514d80d244d28a5c82f11d21a7289dc0330c9e3c9c33a8f591e163e0447488e71fa620bc803906703ca14ec767830f007e44ec8a2c01b027544ee01f806922363ddc24e808aa2733e040349137807a44d6259808aa25f088c79351278e423e12890c4eb0a4916de15c91548a0721941b144fd89fa16dc281511f8e2e446c756801b2295053633f806703a610d438b906f22363ab4238808d029a001a88dc67f00ce446638b916b03fd445616191038d1a3fc287dc41b06fd43ce29b875d0229156e2ad9114a1df0c3c09c50d785061af486b50eb882610c2872c25b0c89158e2b18464a1c319cc3269102a1b71b0486bc09704b943561f583e70f153bde3448ef6a187071c80481a4a17718540e450af8bce1eda856c06b216d42863458fe686cf0d9c0b2509780c6188a845c875102941c60cd8138a0d7179427c50658c961a7282fc41308620ec41bd50558ca6401a828c90b228e11c2826c14908e141262af9184a07b071c17880c0a0770ebc1c250318cba1182817c04311c540b618181148d431a0c8cd469f8b8213ea310c8e7011f1a84310869e80630414018808f0fc140762b18852a03301bc801501380de2442807c30b02293fd626280a09fc70f041c24fbf8fc620fa7d0cf0b0c9a00e44748fd3200d3e4633990889e1f017c8754f0d8cea07fa785c64d0d353c26345847e9e0b451c7564d418cb21ac244bc8971a813c0e32586a09df7198c2304ef79f761e62705cfb920d5248e3408ff4912f225c89581fe92331a4c23f49118d0a11fa10bcfa9042d243e33a90d692130f7c7c8488b808a222a47dc675207923e633a8e0a91ef19dc88c48f380e24062472c071206120de038883688f310ec23c44e380ee138a46fc43b21e52376033915e91a710d487048d180ce40ea467c10b215d23360e8904891971e94832419582fe06520d4c181035106be0c081ae83c307440f041df83a2077a0f2c1d103c9065e0bf8196833305fc0cc419182fe06420c9c17f0325112e219844a889b10cc22644538866114a0d8c181036106b60c081ac835706040d5420383a6080a0fdc1d303f511c621a847083ff074c0ff41fd83a607f2443c2e51f7d11ce21a84728fef221c3fb482b910e20aa40fc887103d204e443881290e7237c43947db91be1f6a464c8df11b922ee46f88ba914b237c452481191be20423f1c8d30fc522564698894914723e4451489b91f2226a3ffc8f90ffd1d4e487875290bf243c42f4871923221c2401c91910051fce48c87f28feb24643fa489f9232227a43ac92310e9041e49181068127248c04948639246218a1f2c8f707c9231e47b8908800f2444003475391f61d4a35bc8f30d6d189e47286268b6323442d84879919616c243bc8cd0b6121d646385b090e7233c2d84871919216c21f2c87907c90eb643b83ac900f21cc1d6480590ea0eb2401c8710759041e40181068fef201c08347f3900a041a049c7f301251f6e3fb8092800f1f6c00347e38fc6001a779c68b15f13b4e03091929d5b019c89d4351887a0d42747c1d72175394e0ea90c29a871e9c84b4d4180ce422a69fc03720e12f0621f90508f7b1e943de492b8c16417a489c43b20a9241e03c90129203075481748f188762402448c43b209921ee03c900e822b062c08a47618f4e1d8212ec1d904b9131e21f84c6834b)))) (q (q (ReplayFast.packedGroup 6 0x21ea489c0331c560534741844d1f063e1407880f71f023a9c7a18721056a239c48942b5814e3bbc7c2844d1f0619bc38b8837202e0d4c15a890b1e4d029e0198e2b029a3a0c0538f1102de03dc8d0491389b63e142268f830cde1a6c78586470c963da47c384a50aba0a160279184814f00cc71584db029a3a0c7c2844d1f0619bc3278f81050a3ddc7f2843503a2015c01488e911ce20bc83788cd08e2050c05387e0850b11347c1864f09b600cc715814d1d0600a47c2866f09320a147b4861f0a46147438e84c92225139e7e4907289b7139c26d8eee89cf11347c180331c563e04244915689b7120c2268f83006638ac7c084891eee122c7b48dd91bae05ac767855f0c3e244c2cc84db09ce113a30ec00b098d113e2c0857b0b950a160198e2b1bb2375c0788ea700ea187c801861d0a3a16042bd84db0b9505362268f83006638ac14284830912122c7c08f771ed20124275874108be18a42af887b02990a1614280331c56014c02b80551dde410c7534285889a3e0c1428f110c9e113c7bb8f85006638ac7d08f4301ea23ec7538f811e4e01d43499127893240027d0cf81089a3e0c1428f110c9e449c2278f771f0a19bc8d48eef22fe1d047b491b11d9e126430f85890b3214ec3908fa0a36301140cd91290f1614ec187918d200d46a60198e2b02d605bc7678f590336187c21781cea2ff18a443d4285806638ac1428ecf22fe3a9c0b880f523433d641168f42a2ff0a14767844f1eee01d48499169806638ac0b59168850b113c7bb82851d4e011c21e81d500ea0254012810d1bb2375c7c090931f4f02548bf81bb068313b47d3428586820a147a14341806603d471542859bb2375c142819b04fa222c1a0832f22320f347778429036a071a8cec2ab1e19449e2278f77006638ac016802f1e223da43358f810e83124c23c444f806638ac02d8f85089a3e0c3378dd50e8201240228f691d9e1934893869b02d6113a893c44d224e3e0a3a0c0331c56016c7c2844d1f0619bc3a08ea711ee3b4c793889511de03d47a182191e22193c34e516f8c9a46c28acc66b094a11e23a0c095006638ac3a0802f00563da4767917f09d63e023a0c7411ed23e04252861f09d614723a0cf85089a3e0c337864d0e823f4c4748fe48e8302542268f830c9a41cc264917f1d9e11347c1864d006638ac02d8f850cde37540b5844f1fc911367c084b10899129e03890f6889b00cc71587411e863e0407b8e83094e3da401791a922b23ddc8ce844d008e3c4432b916f20e613248d9516f808e3c4400480951112223c88d87e722de3c9a226c0331c561d047a18f8101ee3a0c2538f69005e46a48ac8f77233a3e1433b805b23423c9c15381ff107620fc7e9889508e2159c8d984c9089a14ec30f8598a367187c28e51a1806638ac2538f69005e45647bb919d012a01cc10f8f110cae45bc41a901b20e61324073909b038214728b7c657006638ac01781e503c60c3c12f888b1d9e46848b744a78cba129c23c501d809a407223cc04908f146c680390730bae14a48d7c4d7114621da87fc67921fd46a68d48ea6a35b159c7f351a38632468a8d4c0331c561d047f9c0f51e851d063a08ff2a33f03c4753503d80f240423a0c4831f021d048ca4ff39f0a0894793867904763d641188f11006638ac7f98e83005240f47c0874101e23a9c8cf888902e23b3c258861f226614947b484c9234f195c839519f8e2e07fc8af919ea2b31a148ac51a582e23d628d1c65503c9467e14f90171ddd40f60198e2b00b208947934ff39f0a00cc715823b044a3d64793805902de05c481e8eef1d9e3a9c8b380451eee3fcc47b519d806638ac7f9848700923da28cac61f0a45409e0389026a07b02540198e2b02de05c47778ecf036601140cd903ca2d306cc7775163836601c4849414d829a3bba8acc49b06a144660198e2b02de05ac7ac833b1d9d3fce0198e2b0906121c8b446238c2a073a0a6c16b1d9d00ce019814d1eee01bc250913c829b3fcc7ac814d0ce6188a0a6cff31eb20534311c23f1f050536019803d1fe63d643118f43029a004c03680691e4e3a9c787883b105e3e0425982331e2244642428f6909d6117c062855f04be3b3c01b88cca233188c7a19195029a01b479380691d4e3c3c38b88e70a850536019803d22b2022a019cff31eb2188c7a18e8322323bbc119823f044e3c447c18f2704ce00cc33a8063119a20b438b91251d4e01a48b18483094205347bb51639fe63d641138f270c463d0c88c8eef00c608fc7c1867504663c44741803304ce23344168717224a3a9c03481ff053e457681f808aa2333a0c7f98f590c463d0c119823f044e3c447c18f270c9e19d48b6882d0e2e3c3c7538f81096644648abc9071eed444e8398fc90d353fce7f98f2722263e0c25a91570cfe45728abd16322ad45b6019826703c5458e8b68f110caa195c8b1516da22608dc7c15157a2263e0c7f98f2722ae3bbc8af883b105e45b411b8f10a2db444c7c1916d1ed243c48998f871d9e0c6c8ce516d8c463d0c01d91a103ca078c767830f0632099c7c38e830ac241c28abd1131f06188c7a18ff31e4e459c7bb806722da3a9c892883b105e467c7b482371e22468401d8ecf03ca00fc0849156a34300e418b81e4a33f444c7c190f122663e1c767823706363c448cec03703c9) (ReplayFast.packedGroup 6 0x72430f922c8953198c02184a92421453e35c914ea3ef0f1c1de91f6a45b32f490580f31f8e33a2915cfc719e1072e0c38189039548a614986faa3ef0b248fb4cb7805200bc65b520f876a16ec90751d580964752913cc9309163652912c68b0e21488e6a78d90a433340c0b592191a39334e7e38cd2a44318ec37e521f80b611c290ec6b92101486e3319210a433062c0c4858902c1485e326864f1aca013c69b52158c3e1682909c663094a48462748460a41f480c3dd467b8316063433d520d8c661bf2905d2071ad948263e58bb69b7736ec903c1870312481630f81c8a407196c358520181ee32f28ffc4cf091641ca6a7c68b224d03be67280ef1a9d47f60c6818901df0b0c07751fb86de434a8fcc05921fd47de0c6818901dd47d635784b6a3e732f42678d94a3e33f1c16351ef815a25d28c9d193119947b64bb80ad126547ae0a381aa919717b41f988caa3d302c40cb51e78e1e40028f2c6d90dca19128f1c5d10162065c6eb91cea3c3082434a51df8f521afc2e551dd8baa3b5a8edc15302b200928ecc58f0a5a16828ebc20d048947561a282cea3a7096416651d1887610fc27c51cf8ba244528e6c6e30dae19128e5c7770efa19128e4c6350c521e1a8e3c6e90a0147162ea91c0a387199c80e918504f702ec0d2427584f60e8413a51bd85da46f28e0c3df0156065a8dfcf5f1c42121c7b551bd840a0b2a8ddc6bb098d46e61fc87baa36f14a42a5491d8bba247489651218bea44828dac3d305a646d2167c66903ed0b2e16783bb059546d61278276a3671b1c7ea51b18dd213e28d5c52910e946a61028380a34b1c2c15848b1849a22c28d0c8a3104d467e2f38fd4a32b1dac191518d8a6a04528bfc84d108545a61f68fd483631834208879303612106420891906f91fbe15887ef0a210a2633082890df106c60a787c51f3206c248dc8bb05612196401886506c122ee414885090c3246c190419990923e4c0cc485b8cd219943df45af8646216c430886f117616bc2a55157849e0b5c13b512d8da617743d9512187f23f5288cc3a904c20c8288ac4bb09ad43de37386db0c8941560f48303068d3e1e1fb8f86a0a3198c8c250238b8213fa809c5e70f753f9625d84d09f4f219c4124f878bce3dda7c1c81f11793e0625d85109eef1bac7ea4f59867e1bfa7a1cff90a213c9e34487989e2341a43c34eef8f26317276bc11d03293b3e1dd829490e721cc4944e838aa6172a18ac14906c509e618a82789c57375c2694dff824e0662458c1f905911fbe3f788b09bf720140b94dd989ae375e451881a9187230c4944dd5898e172a48ec91d119f228c26b4805900220323d7c205058d16de03c9002894702bc06b82d5035e11be07e826d8ffe209a02bc05704da019c0328dfa84db015c70680631bfd015e02b805900b63b5a053c4a3202500ce053826d00663e0439a9194857319fc0ff427d8f0e1e0418091aa84db00cc2588f80806700cc15c8f76806700cc7158f83091209b413e8f1085f301cc88a4169836601c40b4427d84fa00cc71582f91e8603dc7418f81008e11bc00a80711dde44640b5912d1d9d11be13e8095008e37646eb90f701ce3bbc8b491191d9e066c7d3810d02690be613e80331c5608b410c8f591e4e05bc0b88eef1d9e01c4467426d9f06193c15c8f7704da09f40388eef00e63c9c0198e2b0912016c237426d806638ac7c182b91eee1224339805b04fa0be474180f70b6e3c9c136882d0e2e41bc75684710ace052488f8eee8b6f00cc71580f71e8609f40539115058608847ac816f1dde1ebc47242f98066077413e80a7012a16dc12282c301d10ae6053827d1ed212647c0426d9f0600cc715802d119a098c136825f0c9e0794053827d1e860ae40ee80cd0e0237540fc8675048e201438b88e70d361c7421782f8900b19d402c8f0d12160bf420382b1109e20127b4c07510393a9e2a29054919f042433f80331c56016413e81b3231e3fac2b3835320a10cbe03c858902c90a2631d878684fb3a9c0198e2b01e23a0c14480f51e8609f40cd80451f02408c7f28f69005e37646eb861f0392073c20b842d079a042c4678137026a3e1c29d830f065e194c803918d1e21408e0198e2b1fca3da42458f831f02029c39a848323293f967538fe51d06029c0198e2b01ea3d0c7c0861f0e72408a824c86f108609da821c7390e293f96019919f1c550a2676780331c560a248d24bc1862e077a144cecf1fca3e0c5e08f43006638ac01582891e4e3a9c02a80a701e23a0c7c0842f0c3e1ce40e790231ed21484326848b099202fc83982f911120a7c38b8f0ca047129489042858cd60a127f9c5891fcd2f060198bc11c553f960198e2b1d4e08ec7f94fc9879a3e863ac830c9f0b12548244289806638ac1448f43178303d475349138e5a3c2a26dc64f22d91136335804f08c90dde04c8bc0856f1b0412e42899d4e029c15b868d006638ac6ec8dd701e23a0c7c0873923523bbc03b82211fe23d641bb837502e20a2476782f904fa408a15ac10d0a71053631d862b0f0d029e7e480a71dde00cc7158fa1006638ac0a68e8309b603c475388e71f0a11347c189131e223f9415a8f429fcb193c3378723232645b27e4cf8509b611347c189131e22193c3378fe49227029c77780331c56244c7d0c05900b63c9c7bb8f810d26)) (q (ReplayFast.packedGroup 6 0xef46db4741801200f490843bd8e8236ec0c3818d199e0ef23a0c3bd0906061c0c680c30992030412f8d950e77193492280828cf7019c44b454380ce23da24dc17d005636ec63a8c8f192e126c3a084b6893719cc0158c751906120c2528c8b0c9a36ec2778187249e031c023825f18fe141c41788e90a850ef6043921082fb05f425a802b0962324a0bec02b076a0ef41e1817d09361a1c10f920f240608ac11483491906327c63f8c8708620c642118b8d0f8e2e4224dcdbb1a3a31d424d8009030e063433d825f018119ee6dd849b0012014c92783371b76061c0c680c1051e020c6ca8507105a1c5c91a45078076195c0f1449b805636ec908849b007a334c649449b9b7648440be86590056492c33d920f0dea13bc24d417d9b761cec015817d0937484489e8c9282fb36ec0048c75030e063406080ef8dda030a015cdbb005603bc241920719da0cdc63a411b8a12369a077cc7501de01d40be40ef9b7610f424d924101de0f1c1de82c7023610f401584830a0e36fc57787c11b89141e6dd849b249d00ae24d802b1a7a31d2015c02b1b4e31d4283817d19ca332a283cccb00ea339208dc685217d00ae077811b005200ac2838cb72266329a283cdbb0936046c016802f19ba141c69d4cdd9b76126c38ac187031a333a08dc49b1b7631d4927811b18ea332c38a8ce50312336603990928e2b0f1c1de8189059203ac672411b98ea332c6dd80ef0cb21ae43978cd90dea1bdc277828f023636ec27786810e5e1ae438a829f19ba0b0c6724cdd9b7613bc264805b1aa6497415c8fb1234d046e03f811a99b336ec63a849b030e063406186f30181335600c908c999735b407784b11b76332c2778c74999736ec077873b1a05126e0778dbb001248440248ccb1aca3354243849b1ad133566658cd51ad203bc6dd849b893635b266ac009242201146658cfd1b7603bc02d81711ac208a468e8d471aee47dc47b8cd8999703bc66a8d37045233740b88009242201146654cdd81ea337269bc00902fa4842681c61f0a4933566818dbb01de347400491f701ea3352681cdbb01de334c6818d1d8e5e248a44bc67f112d340e0fc800923ee3392669c009242212c46694ced9b2a121c6d34cd38e7613bc28f449b8d0a196439d849b0d6103be03f8dbb18ea03bc241833719a6122424592271b2234f40048045243133860ea8047004903be0778cd398ea35c40c48cd3001203d48498cec99a736ec9278db68e830124283c4f5213103be0778c7519a6340c2838d7f1a0610f423392410092488c6ca450798ea03bc669843d0e8249040248045008e35946ce87230a0d1d0663a80ef19a6340c6dd818b031a33848108741010636fc6b68d530c9e34da670cfc71aca03d467047418cc61d02681cdbb24ba002484c4cd381de31d46dd8cd3001201d49278d0299a734740778cd31aff36bc6bf8fc719c935fe6dd83c7077a35fa6d7cdbb078e0ef46b68d7fa3e2494a669cd1d0c9a31d403f8cd31ada34f402382449a7b493c6dd4cd39f8e03d466a8cd31a6f016447d4d1d81de10f463a9241008e347403d807f078e061c1de81891f8e0b3429f824b072e071a68ec07b23fa353c681cd6d19cb03d46744ccb99fa03d46654cd38b9216fc2dd85c52455141e0c48d3b1a06193c6ce866f0d3623a4417906702d635fc8fd8d1c89d704940f2417d8312424a077cc7509d605f40778027005e497c6dd40ef80fe36ec0c3818d01de030c92780c119a6097c147888f0a0e046a669c4c919a5333e14780c081df36ec0048045199e34dc26480ef1fa6334e92b925c999f011c022800904be03bc41788cd01ea334a077c0ef0316062444980f519ca19cc23885671f8e0584665816b199d33967e38ce481df06340c4805b00b201540774d37830e031a0becd6900b636ec0c3818d24b636ec0be8d3c8a0f1f9c466417d8ce6028c0be81870092011c90b8d651a6e141c063825f119a20b441a906f2036422423890730976180c8b745079b7613bc6b644eb98ea36ec2758d691aee016c69e80270a0d34f69278d6c8a0f19cc0518dbb02fa061c02480471aca34dc6b684ef018e097c466882d106a41bc80d850689d736ec2e485bf0b76171407a84eb1a7a33c46df9259249d34f63398dbb030e1c8c69e925d2132031c0138049008e097c69d864f232534f6339805b014605f4017905311d2239c7e9906f0a0f422423885070a0a45ba275cdbb030e36bc6d384ef249e13ac0638027008e364412f8d3d20a6407c466525fa132497627784f51b29496e013802f005a359469b84f5051e032292cc0091f8d413638b906f209a3ab292bc64d20e5486e14f871a8927124c90d525589264942929c6b90d161cc438a525189d211ea927c4ef2131493639e86590df1492e0c5818d0c7a18fc0125249807e04da923c71903c5491601d91a7111e1f9c0f144eb809213ac84c5243878e0ed40c3818d0186031c0238294a483062c0c681d700f6009291fc03d018548f614a923b8b92061c2dd818d018e030402484f8a47318340d752378c921a6a91acd6d1b7e43fc6a95233908e220a918cce9197a03c4649522f830e48b60c481c6a417061c0c481c8a403133443a4c75a45a482c9178c75240e4802917d22d2416061c0c480f7240a324a916d20b242201a49038ce901e632f2908c1870312) (q (ReplayFast.packedGroup 6 0x1b3c969c81f25a54b369668b7aa61f02ac07c530d965e02ac542530b9036211c13a5309902a103c981cf9b23e149b6059828b24da009295bd303256e4a7a983c8170a954c0e8b58c04a56f4adc9479302a60b036c07e5303a2d6073a980c5ad0a953396294860719c94bfe12982e505294bf67c68100900b20140bd52f58bb64bd297dd121039d4be62048ce0a5ef176c1ea92f5823e0652979c06900da0b1a8b5c3ef05e20e6421881e907320bc41f783b90776105c8b552f18dd64bbe76784309e0f1e941f785f51ada448419f832d1e0e0692976c11f236d4bae232844d00920a4a974c41505ce10c2973c6370c7a1c42972c011004604da971c6eb0e894b860568192a5bf0f8c64752d5a5aa2092964c3e311c14ade95b8c052592109c96492df082e0eec1dc83ef03d245aa96fc42925914b762428e1ca5b70e6421852d986020dea96bc08502f14b564078178a5934adc602839925914b4e48f87b281df03bc14952c9a56e301496483ef08614b463528644a56307a41f7803f007a4ac2967c5390b9503e665b8f8d01f14b363e38b76988f1c2c6234dfb87c637ec47052cb902e46da964c2f105e6300a963c06b02c94b1601e8292a5870df43c687c4a583084c164516b868e45ac7d552bf89061a72851c06d2145440e0369102a57b218c40541f58dce07d295dc0b905254ae606d8c4aa56f1f2c63252b5828a0d8a959c07f010a09143578c1ca5633eac1e08346a53702fc94d51b98bde46e2957c60d20c14ab606d80fea557095c14a48ff81b2182c670477391fe1dca954c3c1069d4a9e352824492371c1448d52a5952647c457452a387e64a1a950c79f03214a7e3e78c60a53b1e3438087c4a53707a41798296a533028c05781a50be630da94bc2f303d24a563768296a527470c06c846ea52334dc919d23323694a3e3759120a51b450c647528b9f5204f2944c1ef068d4a1e37487bca50b1bb414a528387aa323a940ca83191e30d293fc403238549f60ee834ca4f7133c7a2527987720d1a93bc6ed213549d63d48257079947c630691f0a4a7494c5bb522b817e48aa3f6c7ed109149ce5749125147149c62448f4ca4df10340d7524581c6491213dc12f04f549b6121806d049549ae06d82d50bc224228cec0d7081a4672934d1b524cf211c40d5227a44e208a932c7810695498e095812f004949863059060a4bf0e345ef525d88aa13f28d3c5dd0da6469a92dc6b90529494e06b8ad8a49f028c65b524b849a0f32872c3c107660f1c872524581c200925eacbd5028e2aaa920c3050ec122160bb8811110948ee2ee85e114cd48de18180248c3b18742e54f9f87de3e7c7da83050c8948d6495840d123548ae2f981a4a44f20048925223840e038c16552198986131412e52178b76172491d84fea1cb3ed487283cca41f0b6416e8ae8a40f2f3c06d8b48a4071abc3a251fd8d5e1d328fdc1e9048947de18283cca3e3035c0d74c2994ea323c6144f9d9f3a10928f5c04908c947a600d8164a3c71c640f2475b8eb6191227cc45509f1471e04d825ca387036430581ae86530ca41e651b9826606928d3c0af222943ee36990faa33f02bc07e519d8c0e06ba8c9c3f5017e0a628c7c1dd048545be20d83cca25f20ac665512d829e181c0d651258bc2470288cc2531f2d43ee0578276a1c301fc0804fc79f623f1a85fc2b1109a21f284cc30121f542360f4824a83eb0fbc17481f520b7094c14a4fc785da1d127d8c70d0e1e1912251c40d0945340e1768d02999f10546674fad8cea48da7d1c3df23c53e161ec91189e1b12148704d258cce3492676c2e919d91d0632587408e77195439d4ed78c0e47aa753c5f1238d394e1ed8ed6978300dc5e04dc580e2463a6d7c0592339369e01d912e86cf043c1b34d9d80be44923fbc1830fed041e0c181068fe7060c3f947db830a1f6a049c18501251fd60c287f49b230f7c6b24cb787c632da15cc067057135fe01c8ea69aef0f848964c8b809a3e12577c43d15dd234e03288d2990f199464543338666321a2b1c6670ac535c61f6919e9adb17d48dc491980f624626b4c04f1ca535962ef91e89ac3177c3cf91e89aa711ec19b82929a8f082c03482449a7b176408f83e3032934ee10290b89a6f0f4c16e84249a4b11742f991c29a13176c8e04c8f8bbe323a681c207048609043978069059533f667686450f4e0c147cf4ced84121c3c7e14ce5a0b606b2670c1af04da03fa66ec607028e06b2669c2df1211333e1778fad08611ebe20c87ae999712ec2eb85b0996f17840cb4ca780e6428a64fc6f30f79325e30a81cc991f02b40cb4c8b808e0a3c0fb44f189c213c42e548778c163fec0d543a3874621da643c10b1f41320e02c8f0c8ac701342b14c7f80d640a25c8c14702922aba5c6c18b031a338247bc5870f39225e35c92248e8319c434e473b863a079238ac22d0695126e7d181fe877b13a437a40318cae4912015c02b006201bc250849a805700ac9038c928063481c018802b192500c61de849b240e369c9038069006233a20bec6890e3500c61de817d240e35b4036806b00a61d046dd8187031a00c463a83370182030c38a8d9504be132439d4031886a36ec2428d951aa634943319077066e074c787855f197a20ec0188d0882fb481c0be8db6893744f490843bd82fa126c25684b30e82) (ReplayFast.packedGroup 6 0x449408e8fa79032217c18f414f829e181c1b18fa7035949ae1778fe897632ec45218b3715ea49ac5cf52b78bc20f8c9698cb69fa3007400780c297ab2f7c3bec79318b51c567348e1701e23a5210ac715069d024695b809117aa3f4499a81cd263e35b43be877707e644849438a0705da061c1f987a5083a3ed42fa91cd1f62082435282150596069486e87a103de091299ac1cf1fa30e647e85333a12601d403484b6a65f002409b4fd1812210545ea83f31fa14ca601f8240a64b0b1c16692e721014c762908e5ca637004c00480c4a62f10547e85315803e004406053138c1a10440d6531187e61dfc2f687bea473104491c46218e2e120c310530d903e2312981d0d320d94ace65087ad19352f565ea92b301220bb460152cd84b202d47fa529981464a62959cbd505d6024294fd05718c9468633086fc97ab2db41cc91a095a72f540a4814515a54a6608b81a4a34346845b64215a53204bc095924523a60b2c10a8024a53307640eb82c8a5233cbc77a826f1cb533661668cd905914a2603490928def199437b525f84120b2a907c7930f8945063d49140a1730aec85c51f781b211bc93051b582ae054401251a181220f9c7f4518f88162f7a8b7c7a723ed0ade59680ab1505026e04d82b696db2db463250159c263a4c0788e5c81232de498d840f231e45bc80a85f507e602441c391211ada1b1c19f81a501464a44602518f87320242858c0ab216109ee2f983f104f545be632901522de06fc5b6516f81220e640e65015a02a02427dec7551f7a1e02865c5350b95312e1f8812f2511301e4128b09901e05da422d1a1222909ce1a3866906950246625929f161202441f88c07250e312c20282731ada448436388cb0bea4adc0a5818721962de4596824f1a6e21f443f884d108a46948da80af1849432e36b87770cc21e94503925f083609f47da825d239a026c04f820d26464b64631c1b7042d312e1398c04980f301c6324c29881e036c385860909761fba603c27316db1f2c6024b53860245ba0a5d20f02962d4a584c27303991c1e127870684e702440df8adb256e2de41399311165a103c12780d723e2209c427932884e702441f881bf16f209cc6b68777256e4a1c596931d15b6093c16a840f2242035c8f88823104e211442782ad03f210a416a86c7140e280c61a91cd015e1a948c782749237103c06b891a84e709cc04881bf1612301c56e4b09a56e09cc98992cd05aa093c20780d720ae318c48dc91b23e10ac641483ac84e74c6c0488b0907e206fc15886c716da2a7456e82d5049e0f8417b843107720d240ee82731852210a5b6c2b10d8e4c6c0488b0907e22db417b843107720ff41a481dd16f2093c8f88823104e2114427827307c2469462542b1812206fc56d931b21962de4127840f01ae0bdc8f888270ffe213c15887010e8a1abc07f8085183549f6412880f02e5432e16a8b789fdf24a43e24b09812206fc5848ada985321348d28ac896f7090c125806d1fe12cbe90c83cc96130bdc5bc80d7165e4c6c1278b6d01220fc420780a3256e47c4413884f055a07e458487ff253203fc8ea92b29613035c207824f23e2209c42782ad03f21d8c58493030be61fec0d291d5048201fc07f4b6d96f24adc16a8b2c965f02445bc81bf15b64adc2078b2d05aa035c98193169613432c61a4a859f36263e20891c281230244541498b909a49f2452c8a509ad112621884170391052e16c82d5161102460e78091150a0fcc5bd88cb0f721eec36385f118524c6a048d2b715d22cbc5bb82df01560f7c4c7898b150a0fcc5bd830f11961ee43dd8b6d0d8e17342f88d0916c2205440d87ff108e228c66984d70202135413b8275222a16b40488055005a11241d481dd069a0d2408b83011692079441687f9000e037c0a58106965f2a141f98b7b11961ee494386c7165e3fbc614c3df01560b541278c29254b499c13b4fef965e2dec54283f30f7617343dc86c7250e4adc2078fef10464cac9524fefa56e2c54056889f222a2c6a597cb7b150a0fcc3dd85cd0f721b1c94388cb256e2ba45b080ab1852206c451911516cd2a160e78b2f1fde2a1293ed1a514dd49ce1c68424965f073c99783e702fe2dec95b9333165e4c341ef82d5049e49cc17d927d262a2cbc1279324a4fb0f7c40a8843032249f4138527387be0d241a581dd022e49ca999d32f07ce05fc5bd83e3263602ac16a824f224a205440d884704e207741a482fb081e21ba939d273032149f608b927ca663012485e532f9fde4b32996c61303794cae20b931ca64b101c437531fa53e30125bdcb7b039d469620780db23492dee5418b7b0efe4adc5bc9325165a4c7c05582d51f1d4c9e2ed9326a6533184207870505614c9e08f854ea64b036c624531586022f8295cc819101e05d25bdcfef16f62a1698a8a8496f74adc5bd8fef26224c9412780ab264e318c207870525720ac44269316a5734c9c95c8b7aa64f3fbc82b5325a56e4c4a865c3e11aee432c87d4fef85ee3fba991c61302b606f27f7c1c9082e3fba5bdc1c9082e0f9c3b192b7263a2dea383c70724694c8636387bca63f342462a531d85ee10c2614c3df1a1230a298dd2b716594c66348879aa62f1fec07e53158f8e2a02989cb2f0f8e2caa988c2db05aa2caa939d26704e12dee5bd8a3915d22ddc93985e107c6))))) (q (q (q (ReplayFast.packedGroup 6 0x77414983a9189123861ed811d063d0ea640d88a301460ea43dd85cd26390ea63ac8fa1264a003484d43a5a5fe1ee47ea81ed0eb2262a189c091175e0c4c1f4932b1cc20e9440c885f1036228c1ed82e504a604746248bdf05fa0c7c0ee92ff05261b1c05183a9235230da1d4c5e126390e961ed8c8f11c230da189c091175e0fa41728313074a028c7d986ed253d0e961ed933c86270fa4172881910be4a7c3768fb325fe028c0ee932b1cc20f6c08e831f07520e94189532b87d20b94961520f87160c7a903c2db01f9246e16d891a9d0f1814907410b8216072273dc12514e9327e1fb8c9e8217042c0e74c4783aa075c1214c338c561c6a085c10b01222eba085ca8304ca0bc49a08417265606249a38b7907b639843d283e90122042c37591690f7217342f687630272472408e8e531032217c191832705f60bf40ee9275079a2f3c903909d0e36095438591571d0d042e1ed8849012203b42908c471e7a04745ef82db1d920bf4619810b015a39ea9a3c265268b0fa464f534383d602f414b4c47988e2ddc3818b66988f1c14623532b81224cac5d7534184ca4cee178924b87d24b0a085c17f014601140c88135102a042c925886e91c30474470532b9506099417883e92586212420b8431070e4a7c1ed817f18ca2f7c62485e105fa047472988151036206443788a310be0934191831f0f5a077414a82930dda028c98ed1151869465637487b684cb0994596417381e205ca7dfc4351f7d412641d81fa9d4f3e6c8ca477d887610fc98a8ea689bb20040c84315803a003c06042cf8a2e47f2138c243059e0922132c1cf150609941388091062a13745d783ed24d60e1c94382ef01560f7c99e881b1032228c42f92c30efa047405583df2092102c98e477d85de0fb496183df01564a1c99e881910be206c451881524d60e1c08e80ab07be05fc824931d05fa1df298ecbc9179e46a62ef9114a0931b1c13487b90ec60c9a26ec26507da0c5494380c704e202445d783ed05de02ac1ef8091267a13741d391a889bb0fb4935838705de02ac1ef80911032217c26e83a9023a41228c7c6c722d141261918e370ec604e42f687ba89bb206c423881507be05fc824918f10dd0c5618a82df18c10c561328271062a031c05582eb26390c5620a83ed01560f7c04885f10f761d8c18a82d105be4b0c2188bad17ba0e1c20584dd023a3e14991cfcb03210c560488baf01560f7c99e83ed0be21eec3b187bd0d8e02ac1ef881b1032211c42f827707520bac20a8431070e0c52969c3ed0f7509c613881c8a587104c956c3970861499e3428644a2af0024074427184e2073a858c41b2645359606d89089503455c9338d6484e32cb41388a82900f1d548e4879a84e309941f68271250e031c4038b7907be42c41f6809105aa093c82492ad1732047c6b28ba51502206a956c09107da42c416a824f23530474824c3df032238dc40d81391503211c2f691b304ed201e2178806931717b43c3480784ca0fb49958270856f217c4034271856e09c45408a39012209941f69049049e0b5452183d9131609da824c6c70da21ef4533427184e22de442480ab01222ebc12783df062705fc1898bde9093103c2058b4889bb05fc5ee8313823a0bf426e427184ca0fb420b8397086202ac04882710626103c59b431385a20e9c1ef83ed081e2ddc08e81911036211c13b86c70da21ef45b0427185a20e5c05583df02fe0fb420b809104e22eb459b8705049e0c4c13b90491086212417d8921109a3e4c15791c103f2168c96143138d8e1b443de8b9884e30e5c5bc80ab07be05fc048824f267a0fb440a881b10de211c188827704e21b1c18987bd22d2031c2f681391c71463e18982709f7f019c7df82b89253104430682eb082a08141cb918f105224a421883b107660df494e82c8a32b21f469b518f872e0bac208860d247206b4066813f17632ec43d750e18e021b1c3a250578812218c7cd8361035207e406682c69d6f036476b4bb1878234ea132c26503912c26584881890db0114436426584ca073a5c9c3ff1a6d026e15f809a84cb0994632477d863e098443744dd83460642132c26515062cb426e8bb120ae0bdc5bc91251036211c3ff80ab07c2024416a877d0d5e3adc5c98085255a2e7a75bc24f05aa449440d884701560f84048811d26760c4420790e0859f0104167498b9316210a5d8c41717610c461d4831104e11df616a824f1d6e09c2065c20501961df48d44bb185d610c41d883b31a761df60d987ae84cb2cb41328091176209948c78b49149a093c207877ca31f0bf41328b79081e093c54190e187c205fc0d1912484cb09945964eb783ba4384125426581222ebc17582651cc30e2c5ef44dd812213745d884dd072e2cb45bc840f049e2a0c3bec3e102fe449440a886f05fa2f7a26ec2eb070e0e5c596826581222ebc1328a82862b04741914265a24a206442f881b1146205443180ab02fe0f840c4809117be463c17e886f023a4654969826104ca4d0462a8c49234e30d42f583150c2614b42e5877d1cc2137472e477d9116139475b431598b61df418a53419962222c67f437586ea0b1a6fdc11d1bf54cfe32f8296a67b04740c8525d8a2e497299dce5b11163aca8cac12723294ce62f08e52a66f0f6c2ed8127032944b6204912ca66b18a43c152d387ba) (ReplayFast.packedGroup 6 0x19a49f886751ab235743948f02a7e321ac8328dd28cf319e49f893f727ea0a7c9fc93f327f6244c6c953fb8f4e019c15c883f112a421c2b389130e5a243c7938da2a7f34fdc4898d80a7ef19cc33a8d50a7eb023c38e80eca7e735449f18d4ca7e301043d487a703aa10ec33586450cda21ac83284ad21e211846e984e91b8519e69f88d511b6219e482990651b2643c46d953f18ce6412c8328ddb27c643c46cf467b854e19ea9f7d06f0e2e3c3c6ad8ed31aa14fb66d58d99090e32629f5c64d0c9636829f4c67f1b3a4f9e38c850683c709a40f153e58026131a9f1c64d090a43229f0c6810d1a09129efc6750d394f76032856f08e51a7e2f5869f0ac9126e33a849a86eb0f041ba53db823e2c2497a470781ba1c1a9ecc14520c20e2c60341e78cae079a42ac067054e43fc42a82e2a10f19fc84353d781063d4c9eac31d1d752c8e59186d318554e961f393a50861079e0f38452a65f005499752ef87d24bba9e9c3bb08613f3e7e78452a7a3064c9e7c8af0c2d4f361f687b8a083173c2fd9041236d4f2e2f481a4a2874b248a181aca793394c8a18cdca78f0fb494353c58d0a2be2971c2f525c54b862ef92e0961b0f54586523b8ba648ea39dc0370e7547761ed91dc986f0c2c61b53c3878e00ac36383b505314f060168082857b019c15e511f80e2447a6b0c3df1ac1210603c8840a77f102c59f43a983160ea29dec58927554eee00d8136a7730f7c0cb437f875e0dfa586c3df16194e6632e9398a76f3ccc70984871e694ed63338464a76715741a553b1880633729d7c077216d49be06b926ea75b405407a80f31bd54eae03c847ea753004c00480c0a74f1a4c32251eb89ea47aa9d2c3b9075e0d229d1c0af12394e8600d800d01894e7e0868136a72f07549cb539d8bea1efa586c3e316194dee29f8248a3730fc48dc4305860a4dea5a9c18916a54e6e2ea8908a73301248c2539783b20a529cac6650df94e4e363802aa72309a41338e78a71f1a947f850fd8cc243f437e538d8cba46129c5c79318014e2620984150a7d4e162ea85d10b9e298a181c303270948863169220a70f1b8c3748464a70b0f1418292cea70707540eb8246a3e707548f94a1b815a286a906c62924194e060b18114a6ff010c230537d8ba617542e88a6aa6f71de46a14e838016002407245598ab23a0a93dc5d30baa173c53d4f4fa4f63d3a8f9c1d7048136ee8f98dbaa6f3198c22e51eb8cc647aa9bbc3b9075e0d3a518c3d507a60f5c5184a1f904206b219ac0af0156287a194c335065128ae0568a2aa6eb0b545a852379f6a48dc1e653738c6a18a43c0537186961d54932c27324c947a600991e8923b1b4c1f0891ca617190431787869e0302c4368930b1b213bfe77f87c11e012a0605886d115010abe12782aea6df17b482e87baa6db051c6038cdca6d70bf46304365879a0d94163528b830e4a2a9b4c14725a94ab61f592aca51717d49454bad88122eb27e2c6591f894d9e3348782a6cb0e5c1cc830c99ab4d2466a8644a6c719940fb53619d4a3a541ac8e909d130e2c74452bb83d64aea9afc37307354d7601e909aa2af002c8ab535b80160024073535980360054072475b9f521d6c2e54cd599aa007c07253578eba0c320a7c409029d212630480db10914c7e2f68fd49bff0f6c2ed8dfea4570fd49155057828a415a95ac0ad25fa323a743c40b1d0d4a7e06b8ce0a3e3103c8f84e7b823a39ea7fccff91f0149f6205860d028a49f40d6517983a645e40fe529980921e82940c5330b95494e98d913ca40f0a841b050758d1e41d28fbc7970b1d4516020906c986718a46194bad904a219c5d64e619046318612783d910052f763769192975b0bf41c592b495b312cc8c4491b80fe05e2424c70b1f010e961ee87b2874315840d2433385fa0ac2190c635220d042e94f931f02160732131d1d5048d042e08591211ada1d8c1fc85f50f4a1eac048826305e21b7c961832105e219840c3841504a63ed41d283cd0eb20ccc32281a50412321c7e182c70d024a02190c091175e39845ef82fd109231845bc8adb01ae246c8f883a11046209c42e87ff06464a6490342639ada0fe45ee8ad9082a0bac218838701222ebc3b18adb18c2098c16f8b2c84c72f7c17e841103024abc411885d165a31241ec91f71006098c1904ad997ba2eb456c4bdd87f24b0c1758bdc8fdb1fb413b4bdd98c22eb65bc8adb1236093c5964b7787160c8a595c00b22892b660488bad17ba0bf40488b2b16ee494c5d68ad907b2093c207923903020ac298fc10b037e4c7a9aacfb90ad54a3610d8292817b07ac05e4a09a51a470a1d2ca09074a4d4e1fb83cc822304442e5535183da0a5a9a7c6670f0d4b4635592d0a69b0a4c35c86650de94d2e3018f80a693007400b80e4a68f027426353458036005407453418986172a995c38b06c53f2e7e58e52a64b0f340ee82fb1f4f0f6c08e8fa71ca502f605e8292a63b1d7c29a830ca5130c241be528185264a24122509f85ca081420c8fc2986f14dc3b048e188163a1c3c98149213d042e08581ce87531e9c18583cc874b1904011830c8627006c00680c284cb006c061410b83922a0c0488baf04ca042c189934507b64a04048826502160c4c9a2881910be0b941f48415265639840c482530f4a0f3417d83a50d8e1b7c37788e10dd6)) (q (ReplayFast.packedGroup 6 0x8cc249849d0cf212a42cc46b387920efc1648d6b1aa234846d88357054e108c59f44a989061acc3b3886b050a157c2548d8317b63482254c6b30ece157c87884a90d12231c6b18cff02da3462463d3f72272231c6a58d8b232e43fa463c8c71a2e05b467d48c780ce234468c90ff1a5d1d9e1e283bf06f61d9c2428d1f1a9a36041ab8d671a9a0f243d383bf1f6e0b246cf883d854e2d2a3b3d3f71079166633c849d0926120c119822f043a16f42e18cd727ee163c3b38cf11496166441ecd831ad635446908d93212e193489c45998906121468f8d4d1b02425c1ab856f0c3e20f40b68599118e34143ca85610ea23682525cdb5090a368a3b3c5bd0b86163c02083b7078a19ac142846121e214ec2af834b03ee48ac3b38d8f1a6a05b468a4767876e0f141a583bf06f61d9c6a58d1b1b0634041af856f170604745254767a7ee1d9c68b8d5119f635741ad856f06362e0a3b3c3590ece34cc67c8d210c960c6c3a889031d591d9e84b883d118e1d9c2b78bdb82da341a3b3c3590f4a05b45ed8b830f2a1d9c6894f03854e2d1a645c66b191533de1c68c0899e71cb45988b7d05a63022678cda9090a365a254c6490c964fac6e184a91ba51276249849d046e08bc6b982331b0e108c11b821d1aae08cc6c38d2b06ae0efc1e4822f0082124c24183c506f641f41638d7319de0a941db8431167d335e249806f0906452a5a0c7a927f119e6249849d89064512249c237092612745a08daa893b124c11b86790e2e08cc6c3821d1aae08bc6b9849d1a5641bc033867f05723ab484390ff1b3a0a7c1a98cf70ace44246e54b41892608dc33c87170466361c10e8d57045e35cc24e8d2b0f4e2d0467782a500be36740fd908f0cda0d4c9ff8dce968308dc10e822f0466124c6b986790e2e361c6ab849d1a561204679449d8f52018c8af835721fe19b40fd921b1b95124e33c906f0e2e08cc117821d077e0f14781849306f6127478786751682346c6688cd71a6a0d6475681fd1a420a9c2508f691a5d335e3598d2100ce0ae484390ff053e159c8848d2e968319d43d4806322be43a40ff90ff1b16363c14f817c893b08741e283bf0466124c1bd822f0cf23c0c83780410f4e345c24e93f71aa2019446984711abe159c3d1868927de335c03491351aa91276020806f0942022a249c21d045e08cc33c8f03092623a47e9849d0cda19d45a093f6893b087411782330cf23c0c38b87a7093a4fec78781ff12160a7c1a98cf719e2500634793ff8b1a1e8a678d06f0e2e43fc485835303fe0a7c78785c70f4e16f42dc85c327fe1e8c34488f319e14ffe2b3847111e6339a67bc353046633dc9fec8f319bd33de33c8717211e23cc67b53fb843a45142598d5498ff16242db4b41878a0efc10e82330d660df421e87a90f4e075443586451a9a19a46ae8d7f19f6162463f449d893a1acc24e821d045e08cc33c8f030e2e1ea45a0806727f64ff49ff82a702fa36c29ffc1fd06a623ca9fec3c90f4e0efc14f82c903fa1a241a9858b0f452d0610e8233093a000411786791e06124c4748fd307920efc5a082c90d1221ac6a692570d1221ac6a68d5100c2335c03587a90f4e07540d9909301ce1c44657801f1f62133c3328d5896833544030901719ad127610e822f046619e47818717093a2d049fd8d5100c2335a9fdcf0f00ce339a5a0c3c5077e2d028cbcd8300ce352a24ec49d19e70f141df821d04662d061be8836893b2d0410e822f046619e47818717008212747878cf706b2337a24ecd55093a41b25a0c3c5077e0874119837d045e19e478187170f520f248cb82c716824fec78782a727f233ca9fdc7a919ae0aa49fc8d5a968307f49fd8b40a32f0f141df821d04660df411786790e2e0f248cb81fd11e60b247b493fb893a35529fcc68b0e35465e14f83c5077e0874119837d11e53c0e38b8d491ac6425c68c8f031afa0d647568d6b0942465a781c7171ac6425c68c87170d66162c6b582b91d5a0a7c1a991091af2150c88f8cda8cf308bc10e823711ce19e46b98d490cea41946bd869d0c9a43c46b3467991ce08cc10e82370082124c6ab86791b563c0c46e8d2b1b7212cc8364f03846e0874117823311ce124c6ab86791b5619fc03381d51b9e3c0c0ff883f112a421c2b393fd0d124fe49fd53fd9aae361c1e483bf078a0b246e5854319de36e407581b306f634ac1ab84b316814fee3d487a7077e0f143d1864506f6361c1e483b7077e10c42118987116a0b1a9fcc237043a08cc47384931aae19e46d5867f00ce3c0c0ff883f112a421c2b38dcf0f4e46b631487989e0708dc6e7821d1aae1ea414f82a702fa372a435c7a90f4e075421d866b0c8919e611b86790d66373a33cc237043a08bc11986791b3210cc21e8d571b0e1ea43d383bf078a07543c6867d06b20df443586450c8e19943348dc91b9a1d447818dcb2436355c1ac867d00de07f441e88c7235a1e52781c2a70d6a45e2435cd5706b20f241df868b0592372c15384a1168119e621e8d571b0e1ea41e485c70f4e0f2c2de83bf0b720f140ea866b092e41d43228dcf06fa1a2c1ac82c91b960a9c5a0449380821ea43d381d50cf210f4781866b0c8a19b4345886b209637442498dc09e0710f43d487a703aa3c0c322866d0d164fe48258d9ea7f3193434e53f39ba2414c6cd4f038cca) (q (ReplayFast.packedGroup 6 0xf146458495050a157410a8d69050e12c22ccc47d0b3201e44c445998c92126c249869704921664435866d08fa354402c89d51b6a2774473871712160d4c89149dd90d619b432489d51b6a1a242548db093ab439c8a9459990d61c7446e85991aa236b402c86490e3e36c43448db511f2120c142855f0e7305c4683459990d61a2c2cc8c8b0cf705c468845998e3e322c258c1711a1d126e23e8493077e0f146448d4b093636042cc8d8309620df4435868b1b161a146c3866d00b21ce433d49898b121254801467b90d61a2c6c586851b0e19b46c29255095236222ccc49b1b0221ac2cc8d870d061a046c787c11b15166624d8d8110d619b42498c891a9611f434b82491312361424487a90f4a16647d68d89050e1cfc37b459989120164473871720de07fc238829f0ace41146c58543223e337a24dcd4b0926322423e85991b0619fc243867b0492361c24d8d8b0a86337c4ea8071090e19fc02c9170893719342498c89090e01644c4849b053e41146c249898e3a23743938d888cf7124c64485991b06121c6a583c9077e0754118865f1ac6262435286a70d020b246c582a70cf6264e3818b589313358c6a587a907921e9c1df864513ba0b246c582a70cf6262438186af13252776973883d8d5e27722ccc7a90f4e075421e85991b0e197c93345999a9611f42498c890962363c33e83c5077e0df421e8697091609242cc868b1b1620f44eacf0b0e3a1c7c46e8d88907b016439cc8e70e2e07fc6d7829f27f91666326867d09263224219805903a61ea43d381d50c8a199433481f11b12363439c875111d2239c8ad87170d6a07fc6c58d85053e410a258c7a70b1a1276347879888fb124c3d383bf078a0dec23e8231093a32246a58d871a3619d42cc8d8f107a2e0c6c084b119e227546c144b18f4e3c2c38e88dd1f6e12c46c44cf18cea01646784b83892632241188d87107a19d402c87a90b8e0f2c2de85b903aa10ec33590751b062e0c678d04d11cd2e0e43586891b16013c2498c890462361c41e87a70f4a33c46c68b8303d24d9a678c6750c961a6c6c2871f242636225c1cd69076e1e941e291d50aba4dc241ec48b091236046c1868f10d51666249849d1912352c68d847d0462361c1db83c521d21c5c4738599107a120c24584891b02360c6458d6927660a1241ec7411b1a47540b58d008e731e9c3d2848b0e824d9c6c6459988fa08c424e8d871a96346c874871711ce19d42498c8905e60a1c6c485990912360c41e84a91b1516663248d4b1a3643a438b88e70f1a19d42cc869b107a12c638f8d8a805300a432491fe893b11f4118849d09621ce45e149ad8aba1e0239cc49d0f82127423e84b1135a05bc69787391a4d26b65c188dd135a192466bc16f1a5926b6338869911ce1c5c4d6915319e2356a4d6c9ad00b223e25c1c6710e3a23745c18d591a2e356c3248cf10d3a239c83788d319ad33c62448cd7907a35425c1c71d11ba19c402c908f0e2e239c0b78d2f1a5a442c244883d1a4123763d487a5170520f63d49224896308c42498c99190231f441e8cd717b632743458c910962237266bd0e90e2e239c03186750926243c34c84830c9a192c6468ca10aba0a125edc7a90f4a1c7438f8c9b17070a1c37b483da1d21c5c473867509261ea43d381d510d6323432693e30d32324438e843d0c8a199464d871f0e22327224ec47d04620f141df837b09261e9c24e883d1946275634789d4907b26b45c1868f10792e0e02c843d0f521e9c0ea886b0c8a191c5c18bc313aa44ec69a4bc382de34aa5c1c7a7170627546e74b838f4e122c6d189d58b0e1e8a24ec3c5077e0dec249849d13a92cfe244848b1b2527563d389d50f36328a4eac16f0f4e1e6c69a449d8926127464089ad82de345a24ec493093a1a24651883d82de34d224ec49300ae11f411883c5077e0dec34a849d06ae31f4695879d1a421224314866d0f4e1e942b38471112622547e988ef20ca34cc3c0855d0a76347c3269150893b19b41188493121620fc44a879d0ace12742498471090612c42448d2b27da05b4142855f1a1912c62418493193231f4242816d191a31ec2af82848953192438f8698893b34840b78c9088fb0f141df837b09260f242de85c304921274254866d0d4a1a9c34086850592163c23e8d8f1abe35f469a8ddd06ae20f223ec05707920efc16483c506f626b459f89d509622e0c23e8d1697070d6446e8bc316961c146974b3f87920efc1648d6b1aa236c4525c359107927561e483bf0592275468b8d5b06b615bc5a5870517ad27568478359107e22544ea8d2f16960a9c68c49d586b215bc9ee8bd702da1c0c8998d10935b0f241df82c9078a0dec6b18d4b1a36360c6c5835f0ade3c0a258c3c5077e0dec1db8767086212c44d58c89090e36024d5c3590f4a231e5de86b38f962f92258c3b7077e10c41e2837b0d66360a254c1d5078a0efc1bd84930492197c24e87a90f4e21ac3228249087a0f141df837b096212a43b388c711a3328c6da84871b45231e4d9835906be346a3b3cc811aa2121c6a644b1887a0f141df837b076e120c258859908621d9c6a48d171abe108c1ad89aa8ecf371c33cc359136516666a58d1b1b0623746c744a98b7a170c21e858f078a0efc1bd89ad13aa1e4c6c78d5f06ae34d224ec7a70d061e6a249c21d045e) (ReplayFast.packedGroup 6 0xcf49b344b180b243fc1438f0f10d6320c14f80f70a861a2c34484b119ce36d465d90e9012a409c69044b190d60a1c33a805921fe12c447380f70a861a24837890b210e45643c98cc88a87456466244b180b243fc435804f050e017c11a852b09621a249098dd0896314ac02c90ff10d6150c34584b08a8721ac34a92551ba114ae3948fac896321ac641829f27ea1a52143c05f046a124c64c822d1ae60a1c07a8cee850f017c11a8493193208b46b9828701ee458c660428780be08d42498c99045a35cc14380f719810a1e02f82351a5614ac2588d57092632642a182871a55150e11a87a70f4a0e5c1cc8fb726ce321c6e78dcd1b921eb41af8be48a5712c402f8235092632641168d7307920efc16480f71982011c07a8cef012a03ac80b80e91a5600540b582871a1a0e640df81348963017c11a8db8893b1e4c843449b8336481223ec7a907920efc3458f69058e1c6a197d15924260a62143c16b1a1a187c88e4201a0de421c2b390f8811b14ec855405f811a080402f849b08fa1ea43d381d5065e21ac6cc8433050e10f432286470cca19a40f68dc91b9a12742c68798893b355c0e983bf0f4a0f141be8dcf0cfa0d648a9875122562f9458086cb0c4d0a1e046805f065e21ac6ab84931b564fb414382bd8f4e1e643cd856706a60af2197c20100be02346ab847d0c6e18a4143868f0d12162c3ce832f198203c467781b306ab40e46e2432f9b9636ac249832f19de150c24193ed08f236e2197c04703aa01c404a8025236a40e2143c05f011a355c249824909360efc1e2837d1b9e0d6414382f713550a1e3d28be3030b1f1c5f2408d8936124c11881850d4a1a0c353808d050d0c6e5e2838d17d50a1e3d28c230f8e307a046c1d50cbe02341438285078a0efc1be83b7086244cc2ae834b065e26ac6a48cfb06363572197cd7d1a2a377c18dc42306362e3a143c3c5077e0df41db876711a210c44d5418583aa197c0468201093611f43d487a7077e0f144358645030a3544143837d0cf236d20c2c185090e20f43d28a190f8e2842143c7a7050d0af67829086830b1e9c0c282871b4506160c28d4c8403017c24d847d0926075464c82310cbe08046408c8507920efc1e286830d020df465182c914963272100c7a90f4e19141008ca3050f162c3cc4201990206161df83c50f1a0d641be89b2811b1ea43d3843d24cd017e24d847d09260efc1e2869704920a1c0c28c81191a19d4326808d1922080402f8c7909020df46518359057a4f7c34c848317b63da464e42bd8cea239c38b81fd053e16240b442018926023464886750f4e08044738717211e242c651835328010806249808d192201e432686750b12080465188f90d32120c5ed8f09193908063d3849c811b124c9f1864d090a019c47c8ca3086619d40e98c69027e23a447388ef1fa61c5c83781ff121611c47c8829f06a60d542b38603221232742a185050e1231e48ad807122aa446c2958c77011a00d43f1900720e6175c66588790fee35fc3a94185850e124c34b8249093611f409f8201086a19cc02d8489057a00bc32693e31e1a23a447388ef02e23f4c38b906f22a241cc238853b0bae14a425d8603030621e443887e911ae15d430b915319f6355430f804b0212024409d41838306061463681d30fc50af6244805b0ce635341978da309620af404744b18912016c33988e70e2e41bc0ff890b08e20a7c1a985672212367c2a1816919c50cbe8a9907b065d0806143847d0402364c4838d96865f19d448782bda2161c7446e8d9a8403126c23e864d09160af425882011fa623a434e93df27ee12046af420188fa126c15e84b109160cbc48182011aba35fc67d4201891619343d3805904020d4c0b894011a0d0cbe326802f091641cc26491510a7611f424d82bd09621ea43d2804b0212166402c820106a604ec09b81f103d21bf41978dad033600a465d45998212012c3d485c7079616f42dc81d51aa2357c21e907503e204ea258c48b0c9a0efc1e2878d0ce20df434e88e911ce3f4c38b91531aa2357403c8d7f19f6162481442bd891619343d387a50cd20af4338869d11d2239c7e9871722a2454c29d84b0857b19a4245864d0f52171c3d383cb0b7a16e43d281d5057a10f432290750cda1a744748fd322a2240c29d83450f110af6245864d0f4e1e946a893df11d23f4c8a8853b0f010a1e143849b057a1662258c789068a12c22cccd55094a0a142af84b182e233ea15ec2870b3221ac335849b08fa1e9c3d284b10d12162c4d6886b0cda0af433d84890a86262483288e7223e05c4666498982e2344a15ec4890212157c14284a51b82370c2a1864b19d601c415e44b18b320a1c244805b08ce21ac33684930d2e092424d8695096226246ef906511ce1c5c0ff829f208a371a4c4c66b0f4e1e942ae8789068a240e0b88d148963122402d88f9121e1924325871d11ba03b46e982e523aa12c2143c5990cd6124c34b824909361e9c3d28c81135a019c4358493076e0f14650864b13120a1429d855f18f6085418d8d6905e60a1c64d89d51946423c3a8890293ab1e943448c9d17b61eb45da4989894a32522ccc4930b323244435868b193a16f433581d5087616e43d485c7079641d43e08ca28b33124c34b82490b3226246d688dd0e7e36a24c4c5990936124c34b8249076e)))) (q (q (ReplayFast.packedGroup 6 0x4442083c7a70f4a4d9a081c05f1b4205c40b78d051a3e158480540cb8f4e1a441bc87a280bf1224339805b0066086c10c805f20ca239c837921f2112159c6c087a902e205bc6828d1f09c601dc08490b702ca3714065820d19c61c6c2848d9e80bf00cc10d805f0912086410f802f0152495c6bf853d1fda239c244867300b641bc84484bb243e180c2b385d70a76192c21a8103020e05bc0fe88790fd205047d28751030505060a08d6e830703dc07a818283fb05046384183897621d4438889d11aa22ac26b86171f021b1c39487010d6a1f745058a0113ae146c3a3410798de363c66588d3102605da081c7a7009d017e24486731fa623a4832404f8d221e62019c49300be08b414380331a9232040838d4d0916013c6a8818311d23f4c08141838c9a4322081c033050e124c64081071a9a122c02f822d1a9212740818d5c8283187c2cd404f891612746ae804f1abe1d044748fd3020702a429d8102809f1e9c02741039afe33ec19d81390336040a083c4930066320402f822d1a9219ac6aa84a508f2040e07b8cae81271ea438d4033850e124c019805f0cea08b4642809311ce1c5c7878c79020e0d4c0818ca321d220dc63e410783fa3ab414f82a719222d0464e410382060d4c1b990cf18f9040e3d388f71f6e32448b98c9c812700cc2498093191a19ac14386750f521e94081910b011e326c38e86f509d23252081c0330926024c646805f045a321414386750906040c34c864b093a3282081c729192a494464d40938926017c1168033190a0a1c33a864d27c61a7434c8c9109061c8c23e8c9c809f1a3c2c387988067017c24e828701261c5c473804f0912017c1168103020e14ac07b86750f521e949f5869b0e3a00cc3a08cc70306374a019c28701261c5c473804f091219d434d871d00b2017c1168103020e23ec295883f01ee22548438567028200cc3ce8689072a4fcc6438cc480671ea43d280331992060e14786f682831ea438882bd1bb9041e244849d020d040e143804f0912024c38b88e700be08b42588103020f3fb46bd410380be0a1c049871711ce013c24484b101ee14ac143805f045a4324325857501a2370a054c64d09164542027c0930e2e239c143867500be08d411681d5093a040c21d804f0cd621ac08380a9094a484c0c181410e521a620a0c3c9077e36b423e82c91ba21d1439182a716f9041e324864b1af636cc6e980f7092a0cdc66340a99ade36a434580a91b81040e02f849d01261c5c4738287045a4fac08181070916365a083c6750d361c7402c8d6f1b5223ec2958dc1112e36f2081c05f093a024c38b88e710763f4c1438675045a1ea43d28103090612646b58d9301ee14ac0179257197636b42648665051e1bf2081d3eb0206122c8a8853b2429040e9f58d671b2611f46cf80a98e461a62049c059050e017c11a822d0126120c2458489093a05040f781f103d20e640548d671b2643fc08340a980b2040c0548200820735bc78790ff0205080621d8c83053e075490991590306080423e80f7197508063a28cf2830719d40e987a90b8e0f2c2de85b91ad635ec6ba907508fa35f46bc87450ea21c7c25486b5141e3e520a0c1411ace03446b741419e1e43fc08180d11b26041e23e8d9e81a303446b441039b8236a47b48cea81a3013c1e483b7065d02a6324864b1ba6370c92a8db28127017c3d387a50a86016402f822d050e080405490ff1e1e19d4485835319060a7c06881030126376c67a8b411b6623cc6788d328207016402f822d050e080405480f711ce43fc7878c83053e367c6718cb9012a040c8748d1f00e22d0488d8d928207367c3d4817d1b45024e02c805f045a0a1c10080a901a223bc07b88e91fa623d447693eb19060a8478786751216101c0e98387086600bc92b91511afe150429e818305b60b6416a809322b60bfc3a887650ed21b5408184bf0fc205043f985028207163426b83ad114e0f9440f81928127017c1168287040202a4068802f11d23f4c02c93eb22a214f42a08d7f24ae10cc07b88fd19060a8487f8f0f0cea242c0e983870c4a12f4081858d0d9221a43b882fd06c643a40bb880b0126041c3f04363850e320c02f822d040202a415083870cea01644858407005e0bf421980f711d243fc78781d306c6050467887e10fea22ac28787a518a1163640887db02ee05043f04103897a229435b40d1a7d64f7a054c67500b2242c1a98c8303a6359c24e8d7b01521d046be88f71fda35aa054c64d005e10cc4748fd324ae45446bf84c90a7633fc025833b0276040c3f080d10152336c8768cb0893b1e9c3d2854284030a1c02f822d0f52171c3d383cb0b7a16e43d281d5087619ac24e82010b1a41d46be87410a8635ea2c6c2011ad63fb46bd84b18cd61e9c3d2833d0aba1e22100c86b0cea0164485835311ce12c46bc868b0d1235ac6be90e91a32080466d80f11ade456465844b19b5e336c473906f0cd610ec33a805912160d4c641829f0f52171c1e585bd0b7207544798d1921d205246be921f20ea35aa24ec05921fe12c46e084b1050e21ac02f87a70f4a1a2407b8dc7093a14ac3a085750b1a321c9b38cc68b1b1e9c3d293671ba515d633587a90f4a0cf40f48dd3198e13d437e449d850e19d402c890b096221ac34485751b8e239c837849c8aeb21ac3458da88a87) (q (ReplayFast.packedGroup 6 0x2a02391c00307920edc17382948e3f03647c042bd85ce0af2384c0ad07c91bde2ea86248dab122470d46cba5ea047c40246c9a39e185c45188da8a7b14f443a46b787ee13bc375931f26151a761fb8fd48d23185c45792f48cf7266c4b68d91127119e60a28e8c8cd7051c7734669890e3a62324c6af0115189e09293d88c4b185c45791dc8bf3208430b45bd8bd615922ccc14927b5163617e8fa68aeb17542e88944856306fc20a818700461904175843107324d941e6824d0bf226044b289b3134e0604204906105fa0f64158432f932e0cbc64f8981037e25942498a1105ae15d22c1c40d253d15d638389f08a83109c1e6432f892644842fa83f9030e1e9431e862f0df20bc419781a521ae0a3c31b862f0032150421884131fe22dec1208543896a1ac22a0c0230c82109c295d3650799140e93c8430865f124c890863d0c5e1be41788d6d07f2066c31780230c8215848c18ff7065d124e17b8d6d22421bac1fc85f5092606948ea86370a0649ac218841323161abc5bd45039ada0fe42fa8493034a18bc32091828a031ba489044ef87ee1bac3dc44e987ee3dda273cc9f0ef90d8e2f8836289c74ec40a38c06897f140439f84fa897b0b4c258c24f01ba48d2254c1451d1112962f6831f8dd645a215bc2b7063d1276375905a8937182c0c08529225e4ec2249c011003e4f1c94780c488fb0fe40d24393872643aa23cc7a5030e17d47d4444b86020e4c209837a88833e04454881487cb047c9e843cb8f9628621dec9571f0e24ca1b1c43f087646c2143c5e70f4a10fc2208286865f4f4c14942ff85ce3f32143c189050d0af620a9078854309a49f442878c22172a10cc7c91431079e01d81e6841f17948e8420189164b720fec3ef03d24aa47d541f3815a38aa06fc7f901bd07c640c88b70a91078e2a2845283071ae435e82cc82d318a431986f8820f193c34d41038086214a068c65103c5032e2f392d281531f2461140938e4e160a046c68d0e3501ee454884880cb0034004836f02c9017e38587051825016e59f8c91090a3232019cc95091236a2014c1d31f7d00160e9875106be189c8958202800700cc002848321ea00140018033043e124c6488dab091636a402f8d92800b000c0148da9006608646b5821f1b5600143d487a501ee32ec02d871d0e5236b433284ef0de9016e0148003006608646b5800501ee32ec10f8dab0436360c03284930f4e1e9402d807b211a023c4748fd3015205bc29d8d210f1244a46d985451a0d01ee0148003000a00cc10c8d6b01ee32ec02380f519ce086c6c190bd03361ce202dc0290006001401982191ad603dc65d804701ea339c032821f1b56193401781ed0f421324273808e80530754019805b03e219a4332869300ca001410d8219043e01ec6b98d631af635d46b7808d10f600a2046c7a90e3a1c7c3888d7880f70754019805b03e207cc0f686690cca01ec3498065000a086c3d48ff30126034404680ca81a300cc10f821b000a1a4c03d8ff31786361a065c07b01a2032c66b40d18206414c6a78d8a819700a40b78d328053023c4748fd3015235fc014816f0a7633e48388caa812736140b78d26811b1c7439487230e223742032c065000a000c019821b1b26365c6c0869302de21ec68f4065800600cc0ea866b00b6017c6d4405b8f521e9c21e93a6800b000c019849319221a4c03d91271929000e0688033043e124c02d8c990ce608646428107191a193446081d50f4e1ea400184930066016c10f8c9901a2001463e8065011a1914011801f00ee129c0b28c79040a3b4c0498c9c811b0824106868d193a3b4c0b48c7880cb19cc3d487a70ace11c40308c7900ca1914106883680cb007c253400580060344019821f0926016c64c86730432321410d8c890f521e9c1db83bf03aa01944698f9108e2328c2b386910f46191421882050846024c4c3870b1939000e019821f0926016c64c8107191a193406886730432321410d8c89086a1e9c1db83bf0f4a18a4332866903e607c464d8ca127e21ca44748fd31afe31ec00284710ace000c63e88d319461e8c218820508464acc04987451815000e7e98d7f18f623f40658109194604ec3a8853b0ede112c80386c90006456a002c67300ca00140468c7c820f124c02d8c9500bf00cc10d8219076e0f14252805e81a300cc10f849300b6326410d8219076e0f142418485191a325402fc2850aba157c1a580d080b7016c0198219043e35cc10d8d8701ee03d40b8816f1b7233046778d0d1a5606cc24d405b806608643d487a70ce6122402d843b0cd6420402f87a90f4a442c047871d020e412c6e083bd1ba1041e3d487a51aea0ef46b7405f80be00cc02d886b0d22083c10682090f521e9c335843b21021224339821911ce41bc90f8567020e35f46bc88d31da634640b48cda820f122433988e720de487c2b3817102de03dc07a8107030645646934183a3d2059407481091999041e65490291955017e019805b043608646b18d8522b203dc65a405b891219cc019821b0432017c02d8d631b02363408381ef03d2244c081c02f11d23f4c92b84c901ee03d465a87a119bd016e02f84890ce6016c081802f03fa31cc0b8818283fb041c1a2802f091219cc02d817118d6060e9f18f0d11d2239c7e9906f0152495c90f85d7028314a42a584bb0c06) (ReplayFast.packedGroup 6 0x18bc36389a9134607544a780ab256e1ce465649a98f4a26a44aa80ab023a32a218ac0c9076e4b6a137c399188d032600781d9002e076c00e826f07da265c1e6802b24221b1c3de80c884df25f44f583eb07ce27b418a86310c8607543c1826f0f5a2852137ca0704de09ac77c4a079caa09a473149eb83b2076c4f583cc93f728544fd89a294033bf479782671cd927ee3b589f693db00ac7da89ed13e210ac62349f1801e005c89849ed885647ca4f5c00f002e00740c380c1242127760ec81db07d24e5c9c983cc8de71bcc1fb939693af105c1f68fb481df0fa400781d903aa007417a80ef272d251e08e894693731f2c4dc494d92aa1f1c4a649cb93961f1c4e049d58dea4e5a4e7c00f0042071409a499181ae26424e4c0d901f9053e3c9814e93031e4c4c049b98f9e284a4d9c11f024a24da4d6c00f003a3e1c94380c4935724c40578940934f003c00e80c1193e3f424cdc2e108491276174849c932f061c3d283f91f69264e31c81d70c861e641c04989875e0dea4c3c94f015625f24c2c9c50faa28524c0c2fd265525e6102903292ef40549d68df101ee38ba4b6c96d1c023b840b88ea892db25b46fb816f1d7525b60b6816b1c2d25961668869058d255e00980090185254e58492c8928b1bcc8c9493d8bbe047c0c984451036206445188b71273134c2d685488883110464749338c0611a42894913a58e0034836490f8c0249ba483c0ab254a4712146d1b7051a3372482c3f30f75240e0a38ce4851b22dc4124059805a0164923890a85030a0414683cc91fb468c3a8882d120a1e521adc35b06ae3c5a47dcedf06b23b5247cc6891faa1ae409e48f780ea400a47ac6b90d161912479c0d9097621da477c601143e185a46ec04923d6119433387be91a71aec04c84c68023004491b48d180224dba460c01124c522be00891b4914b004493648958022491243dc0111f3d21e600890e490d7004467e486980224872429c01121ed20fe0088fb0907b00447e348118022476a3fcc01123991fde00891e48feb00448e54131802204c23f9c01121211f8e00890808fbb004482e413d802204f2322c0110c89009600880248a070f9c28147db8ce2192c34c47a38086117a3d0c01123e64b423b7c7a90f4a196437a462f800618bc69c8cb104de35d23b3c08b007e06923a0cc6110fd00ce0198db88e730c7465446b78ce6041a33dc68d0c7b0b0c38d4023804636f2317c0030c7a18bc6a2463d84d2099c661463780060f241db8293066e007a2dcc0030792171c1db85b90f4a13ec914462f84d632b2312c05f13262d5a0c9c11f032515d60088299052a02547fe452b87820ecc1a3449380222e349084479801a434221ec7d117e10a1e3aa9288843322dc45040118432281c008876e8433086414380110c3211e40e3432f8ac235b210cc52b0023004421e420f8bfe185a00cc41505ce3f0a008c019140e086410782f50032004424986eb278e4f3435b83e9213a0cf4224420f841e0cbc4a9443f85ee4b0a197c019140e083c197843d278e15d421f861711ae20048e091ed0c4a0f9433d88cb12f110fe2ff8a06887b006421e8a06865f083c00c8a07065e255c4c285d5238217fc9e7432f80321f2450342b188223372107c43f08f20fb41078019065e0bac158443f80320864503443d8f9a284221dc2f70e950ac696182b0879709bc1338f3a877b02bc1f2420f8032281c3d28218823719cc3b340238006020c1348d6e803f0f2439c40198c36187c01181c30032007c30c80e702363ea44f8820f1b821424675420f887a36a208dc01f0032039c4f88023087a33a408d8dbe8047008c503820f038a0ef43d5852a877b008c503820f077a186423c43bd8796273a107c023140e4b9c21f843b077a14642f2820f09f61bb498a452b879627221dec9eb077a008c5038011003e030c056852a877b18dc1de8023140e4b9c008801f0f42186c30c80c30c5e0bd43a0462f92ae18f4317843b0dfa24cc6dd86d3015e330c7d447a18046187c50343bd8022007c1de89b9127a030c05680230a56281a3a0c01924223ea4320c3b70792000c14946378046281c30c861b25ce0064008801f0f4a3e1c7d480c9076a48443998fd4877b007c00880c30046281c3e5852b0046281c97383bd128a27b40558f8712ed0ef60118a0725ce02b405783bc8a57187c65e8cbf0c3618647d4402380461dba1b1c2bf0655008e30a802303921e8c97340238c6e0d8c008801f0312105c0df80c304321e94011852b1f5217b497289531f161d044fd452b8b6645a436389eb12a626047d189f080470d8c00f801101864b9c17a86eb1f9a45a42d9861525ce18f40118641003e1e941f68fa90bda1e8439986eb0892097429547a187da1e941b1861525ce00449e687a105ea4274224833d0d6d1e8630a863d003e09741e687a108920cb498547b9877249923d1c6150ede124c10c475387761d4a3d0c2f725cd1e6e0a28e008f133d347a284851e911df679c8f33090a3cd21c9c3e7072518de31b876f8fa2272231bc63d0c6e1c6c10c92e70e6245a42f683ed279a49ac1cc930a89cf4f3c6c84363a5ce0d8c39882192242139a3b4c5ff0c490d8e973836304311d9e326803b22251d962fe86168ea708d42184741823e38f239cc00305291ca608f92e080b7016c9f6472787be))) (q (ReplayFast.packedGroup 6 0x76a27cc4290c7218c40eb81d50a86090a0ecc01709f100c631886430f06003c010813503aa18bc4fd8eaf00623b02064c42903b207548c380c8929f1cf4890494d87e61e1a389c0b124d23642214c42905da005c0ed82eb085310a41788713002e076a389c2f3085110b61fa81ce8853005c4bc8429038a0bdc08587c90f9a284a214c01712f210b44ca84290c7e18e4007801d0182259c4a6871312aa3ed44a78983142602ac3828cc4929f259c4a74955802e18c431f8967001e007406086390c86062466a8955129f253c3e4810a92cf0bdc4bc494f92f2070c4be89f7244e253a4aac999130625544b380ab01ae32924bcc01711f627124bac2fd100525be0f692fe92d71d2c35c874c92bf0924020824292970cf46434941860e463235bc4890d6d24de1748fb292630fe49ce492d8cb619643db4707801a00240b245eb88320f04184896487970f2c72e43158bd60c52140c0030501064e2ed819283c700e40f1437587720dd216bc2d70e0d234e3978fc4914b0fa4974436d8cb60db21e4c3bb079121ae27288d2803f0edc00f43c3817222920fac1f510d50e7e3d2928a86cb10641b2430387860c0a188c39f062121e60c38f068e830f8487d432980060ca2379c41325590f261e4887889530c243b0449d84a62f721c4c2d513b10d763d293528537182422041db9372272a0e5c9dd019103961fb849c802f0e243d281db07ee005c7da81cb05e2277200bc1db07ee0e240ea801d0536275c2138429082a104c97889eb0de603940859165139e1f34010801702be2f8c4af835d0952268214dc1db07ee0e240ec81d50e821bac14d9121134d076e007801d03b603044cb892d018a067c1c492870e831d04085492d88520322072c017003a06e407241db925a076c1c489371262042a49bc92d03b60e243a0893192624a1a49ac2d501b64e6a496c38913ae27ac214899703910d764c8895e83b71e9431f863102e6076c1ae83ed13ae10a47da85bb22d21be439f82ef269248c21aec35d125924c61fc81ce925b0e240e6435d83b605cc31f81d703aa24b44cb826f08360d7412389a31ad924b61c481ce8e831f443e689c086bb493489041db82e60e240eb800f004201fc11c81db13ce24b4048897b133e04d4057899707fa10a44df81cd071e106c0da841d1c8e395c6598d37135e26341ae8740925b0b442e8892d02021ffc46d820e925b25e4057899708521f444b741db82e608e403f82d103b609bc4bc810112f20e243fe8801126224b44cf896b238a24da498c9e5128225d42ea93b8925b1ff4400838912c224c40e7894b07da275c98b892d126a128e30084a292c30f6c64741db83b607548c843898f4a179c1c4818707f226ac7c389ad250e06946b6912112c205cc39e8987047227c400b860f21be264a4c3c1d7001e00840ea910f048d25861c489ab1f0e07044c3899707fa26cc4d8896112fa3a9c95749ab93c2261a4d1c33f0735261e1c481c513890e261c489c51346269c4f58987135618e4318800f002e27bc28a86b101164e0a4d5c1d90f4a0fb40ed89a713d610a41e685c90196070c4d185e713de0bac27d934921e248c24d1c9a713460bdc4f549a3871227124c3c42f13d525e64bc89aa89bb0fcc5a94389884213741f98987070e0e244fa81c6871326c41c489a293ef26548f88960930f27847c3898705ba25f24c3c4dd07e60f3c4f08f87080a109443f8801129e268c08e898693eb0ebc31c81d70c86076c1be837b02b61e6226ec9e11f0e05cc3d285e7084227847c38fd5245a3ed41fe92870e3a0b4439e91810c22106c4d989f127060e6c465894f09ba25f24f8c63f001e005c0108643003a022c2ca85970a7237524f7c63f0c6235c417886f893db1cc439f82ca93d707640ea83ed052603224ebc1890f4a275a4f0c7cf1419276648780d708dd254e08e8952939f076c0ea83ef068d26ce1c689b092f302ac8f74947872a25e247dc7cb14291ce6300906085a70b4c21244dd87aa3584212887f10024bdc4fa928713c111f62f8919486bf137440642ab85560aa478a417386be11f447d89470e720e1c0b949a9815606420b9c11712fa26c41e982dd17260ffc43e887f11023e6c400880f130e066c4d989b1002e00840af8961028a39140b981a8930f261c0c8894e8e73251c1af88fb08fa0e1c06481db03aa1ce41f9834f0efe25f44d889f7172621f443f88811f36200440792f7129e26a44d9c1c10fa202424d4c9b1039a25840a2912d25ae27f42ca89d88e7328541af838708fa251c4be89b1172621f443f8f9b100244944a787d51406070439c499d8c7218c40eb800f002e075404586b1048926161f893ca928f03244e248fb88fa0d7c064839a8e73258493089ee88fb032423e89c48c5f26cc4a3899c88fb0d7c1ca8387019225f416e847d0c5e25842018d3710fa25842018f9b238627ba317c41b0382265c4c28a0288fb268c0078021003a03044c3894f026a047471b435fa3e627c4623426f8bea11f2064c0c9073209ba1adc62f06b623ec76d435b86be0d6c789462f9e620d6c76f44f98c5e2852137d1f3019227c413740c992fa03242098415082e0ff44d18961136226540c082fd18c2208c8f843158a2e13e2064c315019218be3e48a02819303243d28a14862b25f418a80c9001e00744e781c50182) (q (ReplayFast.packedGroup 6 0x26bc4d992df102a3e6c3e38ad5255e24a45eb48ab94fe26bc4c687c711562dca4d9c7c7185d22ae8f887c7104622ac61749b1849e0b5413b49af8386258a4d6c41d037926ae7c680fa8e830b541278740927b02b449e49a7810a04024d2cbe70a3647d24d0c409028a267e08f9142933b3e3c65b499992c6071460049978f8e31724cac0d701b22d924c9d239132309b407d446f88de48e24c6c7c715a9261e37680bf24b91276174849c930702fc94a497f814646e24bec2d90802093c85f8d3692f7040415480fa92e70b749ba4969828a23ba4b3d1f1255e2d1a4b1c94518b525460a28bd8928b1f2462f473f8e7e4482460c429107d22ce2fa831e8b63208c412880310ce481a246c6d30e2510e62ff80dd897624ac06e870b1e8510de5d690608867003429c410f821e01dc0b241f384a60b944a24195891a06542ea8437087217fc0bf8875116616c440f81f312a223049e389e9086636444bf831f09de17b43b1854713f12306460819492a3285c3e4819492870fb431746a98d521d3249fc5ed01de1eda2d8c48d032a17540bf8439086e17fc2d8493b84b213e247dc5332481237604c80249057184c0eb81bc886b0fe44158d25086a09ba05ac0b501760092468c65b0cb224c245cce1b1d2e03d4799448d832a1f240ca895103e612340df896311724f1c460c7cd141d22e64f481810bfe10e421b85d110ea235430b448d92a207cc0df896908221232415c04d203a414449848118b961dfe43591208ac7083401844d38a5a17bc2c9877f262204cc8dc83370ac910d68f58930843314d40a9812b205907ce0ca87d1138d06560ca8a04835f0fe42fa88dd04de01342b184650cc624c20cac1af032a27fc41581c312c506be0f989c6832b06bc2c888c1032a08644f184351132205c408893a843306540d78591043210d444c889f11a210cc21b80ad0bbe134a10cc1af043222e40e2881112a108664b38195918206bc2c8819513a2274c10c88fb13bd08662eb81af086610e421b8d7101961b1c3b1821891f723ec0e2893e927707144a148c18b2227e446088fb1182204445c889b032a24ec21a89de92b3028c94b493b917a207c45c889b1182065464f8d09086a25ca408c5db102123064a881c5035f07cc4dd81f30b2226f40d7895903e606544da84330872070449d85db023e10d4460854892f3130c0184971848e10bc12241af882206ba1afc7e90ae507ce0f989e912e206544ed87cb142e1ba47c39287224225fc1e783f312a202ac4d2838f023a02141af817a92e31f3c5074967913610d24aecaf9200618a40048460891b25a44f981af81b206ba21ac433086a0214246495b9ada44842b0855910d609ba497c0492795230640b889889a311749bc86670f6d07ce268896303e624ba268c60d0f9613444fc8591118227fa268c1810f9e10cc21c84370bae21d440a88b30a8e1d8c5078a171f0e35b44bf8d9112a1086626882190a8d230630388c120b24ec2462c3d5071e1e7c7294195832a165c46289f9086610e44a4c5db023e07c497b48c5918a25224aac801249d25264b1892f8382254247dc5e1086610e408f88f583e234f246fcf8325e922ae40092de902310cc21c88de832b231440881951156070c4b448ab925e070c46288ab0b2e2572455c8c50bc205fc21c84371a7a205443a860912b5065640888c5139a25644dd88fb0c12178421c843702fe21d440a83e30bc2065408f88f4902325244dd8949086a10dc304895513861c0c2858811115620044628959193e165c0e08971137a342449d4955918a256421c84371f0e165c4b881c1137a24ec2ed8d0902fe422a4a4c1c3118a258a408c8c5086a10dc4db89bb1386256430487030a1622ac40885df11f52046408817f11f524be46281c3038a24ba47dc1c1127507ce21984372506177c0f941af886a10dc3058ffb035d23e630687c491eb165c4de48df823e1522462c59513fe20ae30388c1118a20ac15848d1838a2522460c439086a051c2b9454f87ce42122a6c54d0b4a153a457c8af01b6035c56548af96d2036454f489596da1f445b687c91819214e25881bc907f094c1d88307052a24dc0238024907b02b493780d705b611ba408c437087221c23fcc38b071a2e3a3fbc07512211fd62f387be87974e441e54265975e31543b58c64826f011413281368fbb0b943d747738dda0bfa3adc24f05aa30a2322c7cd0f8e3072321c31d0ee6079231fc64f0d31003e00788f48c73003c47c4575801e15d2318c00f0eb518be00788d08a87003c460439f801e0e7a27cc00f115d0f0e00783c28963003c44a41f5801e07d2214c00f10a5076e007883e83b3003c41e41d7801e20420eac00f0ff1072e00787f682e7003c3fa4131801e04c209ec00f11bd03be00787dc8193003c09e4031801e1912012c00f00490086031913e803b45843dd40178e1612c2007c1d9002e10a40b9800f12f20714077400f885205cc12f86390c62075c00780210c86075406481cb0062090412286b10906076c3c1801c83b7075c0ea84290062090447d81da806310a40b980c9039623ec27c803103b70e644e241cb885218fc31883f5017e2752018c6310c861e0c21480c9133a120c27c817304be003c010801d803a030c47d8135099217944e283e9084e4e5c0e584f50b86159401840c98192) (ReplayFast.packedGroup 6 0x4a3217fc2e704a60fa417f40b7857a081c05b4c6f805631d4636c6c7248523061848213118131ae2e885cf18591c262ff870887cb17541f24c698cb24cfa630ce9501e639a262ac0f51d45311e29984f0985f02748dd4c298bda2ed63098bb50b96002c023886b2556131a610ce951e5603d470b4c1d89861c6a605c1eb25892fce17c824897db07a42958faa97cf06fc0754bb58c262ed42e54bd78a662f5a4a0c49f12812f6e87a8bda928312849bd415582aa25025edca650d0a09225ebc797095129961248a6504812ad612293e11fe1292e1198ab5052d0bfe17f8a4b05292f361788448978b006c00693451055191630a86450f923082370c7a70dc2007a5e1c07300d209225dac613037a0564045882b013225da5d6c5c516992e8e0d981c89727062c8064b8d92ae44f25c1c06922b92dee3a5896b0e352dde30085f9121d2d763e48b5c96eb0bc45634b6d9c2637c45b68e2496e7066c4b64b6d8e4a22ba5acc82f03bd2d469ac8e8302752d362e1931d07992d1e01289c701412d06299931d24ea00c205cc0b91d0625da563ca9b158e2c4a59fc0db01ae2b32093cb3b16e2049c51e4b138c2a2252583c3dd07b6296a579c2f324052b9e376929a90c321841d24ae185fa04745bb4ac7a51e188a348c5d50d212ac63e88ab095371f4454d450d88ce1432558c7c90f9a302a54dc7cd18112a5e54b8a9b15612a5e06c80db152d2ad601e909c8a1b17f425d850c9537035c5a64a8187ee16d429987bb13de3f52532c65f0d6129565f880ad14b1292e023909a940b062c86540b7940a02dc0124a1f9cfe38a40788ea494330c2c8c64a178d7e4d1a509ca130ff22ef24f1c9e315a1284e3fc8a1282bb05740aa8024942b07a41798f9694270e3c5c34a11871a2f92507cb8f181a1dac5fe46f187ea061c1e6927504a61c6a370c6f10dc200c2502ca050049283624e80ea9417094c17282928dab14cc3aa858e840346fc10086d51eb5281e202840f277d214e20e8852940b1fcc7fa49f184a60b944f84a03a1ea3da47e149f38c2603844f984b093ff02e44fec03f04dd27ee09d8025016609ba4fcc9d3207e04ea4fbc5330ec127d600d89f38a6a37524f8c3f52575271e05989c693df1bbc3c349eb8dd624da4f4c30706b9279e12982e90525278e3b58aa493af1f243e68ae093ab1f2457149bf8fe60f324a5c6150d82258c1f680c5193e26fc53f8c31139a252c10749cd85e226961cc84489297235c4008961175509c6823826e818b1b044b189a51ada17d48b489cd07da09c4935894b05de4f1c18f93a10dae07140c387a52586109c04b80c5007a0bbc2cd859f12861abc104824484e3258c36089a5278e17d418f89cd27424c6c8b48d6d038a061c86b83ed0f4a0bdc9618271084f109c1cc8fc884e30bdc36b859b0b3e232c4a186af190e09c4125868d226e1d2a4e9c015001204ea4e6c6c112c609bc0e290471ad926964b181c5021626363e68c5c92e7076c3a449638d8227342f389d5131a1ba43db85191f0e258c16889730e9a1d2449681db0d5e1dd42ce49638d8227344ea898d0bce14647c386e90a021edc94383f3079e30044b189d30b2e47244f180a314fe1014212887f100206444eb89a493c713fc27e84c309561d343a189e185da1c6a4e9c9630b3a157427e80a314fe1014212887f1002064408e8baa934b0474579498d8d8227344ea898d1f0e278c600498d939a1b044ea8f87134a031c4f086c11f0e26cc2f38c31131a1b1c7ea83f312c6274c2028d6114fd263653f92830bbe206c451898c93a728b4579840513a527864d98bed160e29544f08d9110361ffc4d38be70a360bb472e49e59cfa39c42a28e3c93c325cc5f68b0714aa2d445f985df1ac9269636089cd13aa3e1c4d281c113c2278e16e8b2893c32b5c5948c451862277e0578998934b1b044e689d522421b1c7c38bed160e02bc5f984bb03822ad430580d9131e264c411882700fe227c3f584d50a1a110c2338487134927761c7811d2541276e055929293af02ac6848191023a2e8a4eacc5d0f9e30024e9c5df1189274606c860b131e1c0c7fc410f821e0b1a4e7d069269d273662d87d11801272e1838384938f02e401249c587b611024e1c12502ed270605786d104ed26fe2ea85d114c926ee37786df006125ce4b989ba937b227c8d349bb95ce0b6458349b98b961d7c29c433387c2093c19949b5a6124b7a4d9c9b3015e02b451649b3962602ac53246c18d82317a4d7d0b3222926760f48502933303642374997815a26724cac08501f5258e1c78baa88671e9c81b419588664612002c195000922ae0ca9178800f065400347e1832a1f82360c7cb133230044cb89630d8222ac28c81c314fe255456b8b29224a20547cd898f18891f7e3ef816092ab0bbc1f486ed114a094c3a6823505291b064b18a7f1156265c0e186c115ae2ca489288151f3647c45ba46c18a32070c1f482f50dda1d243a6868115ae1c6c4ca86c124720a644aa882293570bac1cb92c3076234ea4b3c0ab135503fe04280fe915730c4455896314fe259c96f88151f36070c4da8ad692cf30c496f88151f3622a40e189b91366259c4d749b9a5be206c423874116e9259e4b389b787d20bd496149b592524abc4c78bcc93672a6c4248ac6935f47c4573498da22a3112455c8ab14fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a202dc05b158e02e4452841505ce094c1f48615258602f41cc920b016e095c0e4922b017e464c505800305022e4c638425787d2094c20a8b4d193e0b9c30981bf036612c41d482570b1e0d0450142579f6e4c6400c40b787d20b9c12980bd110e105426c82bd016e1a3410d83a918f200c2107d1470571016e30a8521158e02e41738c6f041e016c12b841504a60fa481c852322820f341ae80030e461dbc37a8a0b0cc64cca291c8a507320fa417392c318e1095e563805b037e095a02dcac707d202e420a82e704a6016c9798c0b0115016e05c8ac7041e0b9c20a8a0307d24b0c452839918de094c291903918e20f341ae87230c6e016a291cac707d202e412982e70c2a4b0c452820f106e10545018c6f0c2606fc8ec82ff1aa611d41e6835d00b71dbc02d864488eb0e641f4875d26ae0c4c505821b1f6e0062107c3e905ce229426c82bd0d1a086c63c8710817302e456382f1041e0b3c23a83e92586327c4eb85931182173c64242cf8dda0b3a23ac0b9158e06fc64f820f0c2a0fa44e683418b2649ec3b4420f958e0bc405c8615068211d4376820f0e8a072417883e917ba1d4c4c1420f817211d41a080eb158e18540e482f10dda007c64f83e917ba48ac4c183c10776095408b8431070e08cc10d86f10d1627546488601041e04c403e813f180e06aa23ac341158e0fa417892c30172185407681c90c2a148c0758c9f017e25dc4eb8b4526063a847498e8d0e4a05145f14341958e0fa417892c3017218540c48613082e06fc21889cd08ea1494376801f0e8a1d2435586a5046a2d041a082968a4b02e464f8ac707d206fc30a89cd0ed2174c2ea87cd151111d61f481bf139a105c5e2861303120bc496180ed19160c84376830d003e4d0c93a83cd0e36095434581d723b10b8e0448457096d0aa6626870b16f90a663e68ade841f035c06c8b6a81732b1c1f48b752586185410781c9017222cc64440cf8f922e0205cc20f01d602e456383e916ea4b0c30a820f03920a64210852104be2d147508e930e4a2f8c06791210bea1bbc36f82e31d322154748847521460aa223acea11d3219dc241825f0ace25dc5b6819b05060a3c90f8e8518e6020c4498229105e2f0461042e388ea0324154c7c11d49033e4eb8b43028a102447740b9841e03ac1078ac7053218540e482a9116627545a183e916ea4b0c05c93030a3a01fc30088b30e3a0fa4210825f0e961a5c11f8237045610c404183bb18160a4c04580a3033601bc2c180cf16ba0b8c42b8617105e236c283889b092102e630a82a90a3a02e20d0c41111dd02e656382990c2a083c0e488b31686275438e8b7518de108412f874b0e9202e44bb86a50db610a477d80b303420a3c3d388b90106141c418907f098e113c5bb8b5d05c64eda154c20f0b7203ac30a8525158e0a645ba820f0392108412f82a913fe022c037806d168a3a847498e991d221c9442a45b993ae2d0c5bb87d285531854292829916ea083c0e48c6f017225dc05181a10552448477d87a5117221ac5a28b6d1d423a4c312844f18f50aa64eb87350b063894709872516f9083e56381bf0c2a0fa44e682a9019a083c14c89c50d5e4b8c2ff87c919022edc5c08a8b0b7230ea4e2cac7037e083c30a83e9139a326425285a085532b1c10783e9037e0a6430a89cd05521abc97181bf19310aa6563861507d2273420b8613037a42c438e8b75086231bc14c842104be14743a587490d5608d4352823f207a1b6c3758083168200c44bb87a7176a0cdc2fb88b90a76141c6d38831276e021483f8e251be20aa4171420f958e18541f481bf139a083c06687cd0bfe31345d98b7d18722a1c2dcc70b1389083e56381bf041e095e2c98c7c841f2b1c20b8613037a056409f861507d214845ba843118de30a4525808b0016010c01e8c0b0b72083c12b84c7192214b42f685ca98532b1c20b861507d227345ba852112ee32446148c99a6fa1da2614c52d18de1e946144c918c2a1682646cb3f16d603645504b458f9a22ba540c5fd1f010a6614c8ac701d60bc40df861507d2273420b92c3106e10c43098189268a2d14190936524ea1c6c345858f0a5a2a049c28768968b0fa417892c3191526fe35580308ed31f245458769176d264675f816b1dc91cd6042864488e719fc239429993221a048a78b7501da1cd438d82570d7e2b1c1f48299052a007c6378615046a08dc224819b034216144b6499196ea2b1c1f492c316ea2b1c1f48615132211244df80ed14961bac0e48ac707d218542248613082e06f409f820fa6fa01fc1c38179101e236410749bf958e18541f4899116ea11246378321137e07224c5c98b09dd26fe1f48613082e2f140de936502b22ad400181eb137d26463808ac7037e03b445989d51686180430b8b7711aa3e6c454906113221c7c5a24c8b9f6e1a248834c8993aa2d0c642c60116ee185c46a8f9b20c2263c5a24c838f9230ea640c7c918a131f63e6870898f703d43344c7984ae496a63bc0ad1ce131ce25b859325d5264630089909687174c2e88c3a9323243c8308b428b07243c06b8990819f3a4c78a8edd1d6a160c79a80cf006e041401447198e320342384d38518722a1c3848c568fa72e043e98b7c918331643e98c5686330c649ea42118422230424983cc98e31054173825307d20c347dd801919b2) (ReplayFast.packedGroup 6 0x1ebc4c0825b0c5d0d2e1e083b3069520fe49d8b52842307a450540b3816610cc373842903b64b02059c2e904a6106c1fa8187126e0a5400f80b304220f3416380e3107d236617b89a4913748042a44709824a4102266c4cd0a911b261c3891a8a1b4e2c5de41838e66448205cc183087a02e40c184d38f9a30e21f2c8cb185902e602d81830bfe1f2461d80b9037e236c5348c2d1f160f9205cc0b903061f2461d805b0c2a07246b691210dae1b8c28684d318d514360c18ac5082214344b48bca8a1b185454080b889a7134c29088ee877b29a47298b9a83070ef454d83bd0306016c3e487cd1382250c62681bf0e1227142f6918f1f450ef644d83bd0a1a02bc2ff87d10ba22fdc31191210d8e1b2244dc3bd00b610da286cb13077b226c0c180b905de10742ff8b4511b60fb421881bf0ba20ef45398a79015e185c46a88d711b222a444f880f222a1b1c8b493cd25860e642da8807149e2914286813f13850ef61f68d91077a206461f885f1f461b1c9e692c307321d8c5e987d7174d2d160df87c90bfe17445a0c4e71515226e02d8183037e1f245a088db0ba22c9444d8a2e9683016c59949c38716270a286c613037a163c066850c967707bc1254a4b942e292c26348db8f4a184c0c485ed11b645a436b89f496430e345274b1d80960912552c6630cce4f320c1c615039a060c14c80b90306016c2d7c61513aa482c0e48a951ada1d8c89086d70dc60fb493583870bea1e9420a85d1087e0e645578aa50a42102c17e83d911de2b443c38125003a09342d74b0787ce0e6498b41838c2a060c0e6498185da1c3c92f44378fa22c2a0c1c4370172105402d861511820fb41759317073231bc0e491211ada05a414480ef0eea45040c18947a0724d924a1c7cd166123be177841501de250c38786a5048a0b2c164806921ba0964098826e886f02e421b8947015e18540e48d6d0ec6448436b86e30d8e0fb4935805b08222c1c1cc8521163a18042e8861711de235c0a2889f102e2f4c4c08b86963b0bbc07789430e1e1a9412282cb00fe03344c9494780b617442088947160f1854540c1c905de1bca21bc0b905de42ec1f5926b0de618043e48be520c2209c3f58399086e1f045408c5095c31f245994a8181b22a02563cb210d9a2c72558c4192109250e1048942945302bc51446a38e1e1a8a54cc38d155d2a261c78aa49497096c1644a31840a286e7f187ae940b000c10849ff8fa22ae24fecd69048927ae4f588cb0fa22c2c52c83bd17f927ae3e88a590dee2e3a4ebc6010c4d27367298d9115ed27163e68a8693831f34633498189ae049498045b987da10fa05cc0b916c6174405c89550b72033c02d83ed15da17fc4c08a3d037e2a84208843f12d22d2a4c0c3ed1b220ef440c8b7110be232c2f68b3b0f761d8c17b92c30fae2d2a4aac7cd16f9238e16a85d111c5252e2e885d514d1226e056811f07ca064c2d585a91036206445188b709ae226c2a5494792d22c0244dc6c71135128e6c880b1254909e61f086d31b2202c440a881b256e21bc4238278886f2edc21b8be48173016c05c85b9162e128c56281bf14d224d461344a385aa128a0d1c17f03464702483c17f23820f7c0d148e3958a128e00b8c26817316e405c805b11820fb425181bf0f9a2cc4543870905aa093c2f691b30c89128e05c805b0f9a2cc42518ade91831f343e48c66817316e405c81bf01721f2406e85b88873103c9b540dd81ba22cc21c8a950eb62b3221cc4a308722c7a06ec5ff18a2037457140b9817222e42ff87c90b7218540e48417178a230446d88e307ca29cc3ad8a2e91c730fc3ad8b2491b70fb43d28613082e062429688cb0bda3f543dd85cb0dae131c04e809f21623f22460cc510eb62cca45cc0af015a28ba44dc7632799215e0578a1a855701dc0af42a790ae0aac74982a71d211b0e36184c68d471a8c3a546c38d860f32449c7031531215e79e8f21054a3a82418c7f3168d1f7616f89c0800b018c00242cf85e60b3a3ebc3db15c11f4e1f790548a9f104c2a74677881619da3b7cab118051d4e1e88b068e6b0fdc4f5472380b6252a24bc497205d1c4612987dc8deb10644a341e38ca6078a370c3990dfd001633e800487870a3c1e141f585da07d233bc149130119161ef8906873f0fe41cf463787e605cc3dd46258fae2df21dec5d1077916e63e885b88bef02bc16a93048b7310f45fb8b550bfa174430b807b11a9160e08f8b888a4b13b447145238a8609ba290c1f70096011c13744ed807a27f20b3ca31160e059a26cc043048911d658681968753090c8a582488423094c1084341805631b49e142578086119205fd0ab0b1d02f623d8d53052902de46886b080b7016c56380b9114a1054173825307d2185467680bf093a1dcc05e80b70dc207244aa84b10c26137c2768a04817f2b1c1f480b9114a105430a805b017e072445980e5057a03344ea8b430c02185c46a8f9b2471039667682530436081c4f392ff138e0ea421440bf958e0fa405c88a507320b9c9618253082a18549058b4d00b633b430981bf017e03840d982ff0dd61b6c21484c70f4e0f342e584750bee163c2c98a02817f06fc30983e9114a0e6417392c304a610545a68ced0c2a136415e8227043608a410389e701ca4bfc1bb84290f4e172c2fb85930e62094c8f38d530402)) (q (ReplayFast.packedGroup 6 0x104c18086150bfa482c106854f154e112c86b825d042e09bc00990de8547017c3128a8110420a8c2068cdd104e213c2b3816307121e742e988c1081a185406b839922d60bdc570824f05aa0ab40fc835a8713017c2b3861511b10a8e06e89d5278e0a6202fc2a300be208442886c085471c8c54086251042017c15180c50c8a2ca42ea87c90712310a3e4c2d71889191653e8a2d05ae29b2151c3e715aa03143608a2105b61c8c548872705464c8455f460185aa24222fec3e715521ef412782d50c8a271202fc05f167917e6372874c8ba71f245f243898c0217e449540b98f92316202fc8210c4a2a0402f86250ba602e49e3805b11aa1754570838912fe27022e9c05b01724f1c46a85d30b9e26942fe8b2691ab18049378f9b11aa4f1c3b2c76519010d1616a90c480bf230405c8615039217cc55491691ada1b740b9824f01ae0b54206860124de209c42782ad03f243141f389d919c2028c03f80850732069402f83450d4e091a565c70b159517f6207870b0bf92cf64108a8105322a0405c93c713a92b2e3828aca96732fcc3a54b358e361a043a649a58ba6173c620404f809e4b62312c625167a26943128b41278e2ce24d2cb410842189454089a516691f563ea8eb690432a0464b46258c4a2d144aa47d590421d92312c7d50c4a2d523eac0dd25461f545aa4b398f9a2ce2540cb43150225525a1ca81168a2d0a59ec7c916792d1606e93c7019d2d0e5408b418fa22d52597c63526692bf63af830c95032a0457e8b098f9a2eca57eca810fa2257c4288b8e92bf1f245db48c9993e0372428d3c701b91fbe121895f26c517462e892f48d53145c35445fd85aa093c2fe80db218a1fbc42885a711921d92540ca8115fa0f9c06e8b09250e06fc4e24b098f9206fc5454afd96260a961f982a501b92a9e2e38b2e95032a0406e8935155224d45534aa987e6327c9438942954f185444a916b15c12a0606e87cd19020fcc64f87bd250e2cc43638a4185aa0a8a322c6c70c891f563ea8b8090cb00f485e45b18a020372152d28715350a8e1278644835306040a285b103520a94151886492f3072c22c42b785fa101c15b445989fa40d422c897894630ec481d4a0b80f205824ffc4f3048d27ae084908291871c244618e8693d31a24018478b8e0e1e2a09ac00902691c263028708939b1afc3f149c38bda1edc3a4877b0eea076a321c643200126261d8898889470f7c25145ff8cee05242ff492188223e6c49092392626033409f91bd253a216a4c6cf6920221d2a2ccc11d02ee16942cc880a917722ec86246398c720b2a42dc419146114861fc85f510b61482439c52910e63a1a4bac5ad260d25a630191aa86930e541a44263a21e098a4b2c681016d252e373874c928f146c8fe48e3a6b641f239ac77703a916ee9bc88910e99053e17e814e86cb094c17a83e90f4a22cc18f86eb0e6a13bc93585bb05fe0c4c1b2842691374a3c0e740b18bbe1b440588d911bae44521aec0cb1ae219841f685e70f4a10541738253114a0d041ae801d0386251c4b247bfa3f60e6a377c3f70dde196c3df47f184a610644f446438d1643d416545af87ba25d2108c3ef042116964b48e528b3316943f844d38caa190a21ec149028e2aa21ded3a1263605820d0c1a11482049453141a1823a047c5cb40dd8342037426941a181ba0ef42cc83bd11360fe40d085cd01ba10f463587bb09d2232c58b877b11c614842d78b6291372d0c0d0c3bd01ba06842ccc1bf087906862cc80dd03422b122ccc3bd017203121dec94b0b320ef22e8c5d11029166606e80b90c2a236464143bd8b3218540e780dd19060fb41de8b9b102a218c33b843f1795185e0558afc8b33037405c8c3087a30e3c1e8842485a70f4c20082d281bb1f4406e44e7871a166206ec0dd153626940df84e68ba322fc7d244e78172037430b85d1131a250c4e285fb09cd185e06e89c30f9a1c8c2fd85d10c2e235446b8801102e2714729889b1766232c62b49c381ba23024d2c0dd217602e406285d103420a624b4c11d1611150e2a181a4928b03ac74648ef8292051c553470982921e4c7d2469187d610fa2ffd2bd1385037638480b9128a1a4406e81bf0bfe10dc89086c70ba202bc30b88d7113e473c5fb45238a72006c00a93a10a452366465859a8b5f448436b88ef1ad9037605c87090d22174406e89ff180206860a381a081bb02e42ff89450f561744062861711aa3e6c15885af01ba2a82348c0b90e1225142ff869113d602e44a2861507da236405c894507da17fc4b485ff0ba2291430b88d510c619dc21f8a4e92d317449e789cc8d2317fc6008b2914fe0fb41ef8d9110321a4442f8c530bda232c21f87bb17562f643b187d6928b18545708895128a25a42fd81bf134927063e48a8a934b17443e48b408ed30ecc21840b385d2106c1fa818904a602ca384c9a50e461da427485ed09de1d8c37591210e1229645fe811f20811c263b486eb2242185427485ed09de1d8c8b585fb0ba2185c4e08a790e1229124e0c8d7102e200446a8e5311362e9a3b4c5d10c2a22540df8615112a45ac3b449a5934a1bac89090ba934b02e44b449538716254a4b4c5ff13aa251464085d10c2e235449dcf9b1d6d24de1ca92d892370b7c585439d873a323a44dc17f0a52064c08f889a91b70964558425b87f2) (q (ReplayFast.packedGroup 6 0x16c5264ac180b62e1255bc05b17912aae02d8bba9553016c5ef4aa780b62f82551c05b17f12a6e02d8c5a9447016c5114a9380b62b02547c05b15552a0e02d8aa29503016c55b4a7580b62b6a537c05b1809299e02d8af49487016c5cc4a4180b62e9251cc05b171528ae02d8afe942b016c5494a0580b62c6a500c05b1629278e02d8b2c93af016c53349d580b6290a4e2c05b14e9270602d8a82935f016c537495f80b62f3a4aac05b16c1250e02d8a38926b016c5b3492780b62b22492c05b173d246e02d8c48922f016c56e490f80b6306a3e2c3df135112c603c806b096d07ae37b84b6808f0b9402386f1213e1f140f583f507d24f0c1298fab09621c42464c6190b9512c61db8a17040a071c0dd80e1096213e451881550ab604e20f5d09f008e0b9437881eb26aa0a5a0aac68921e605543cc48c19d7e3b142428ec28de30b9402393c304a6427c3888205083233b438680a903b61fcc18484330de20fa446488c091af15ac52c48c9942e1fcc0d981cf037628c430d86309183106417280472786094c84f80a903b610cc1f48ced0fe60c2437881c68def165c22642e98f96308a054c6e726a1011e1728711012a011c0c383f5015223044b782e88153011c37b86ce808f427c02383ef07d20f3c38880a30e0203340548a5917e20a6c5fb40a98ad61f2c05488151152314461d86091f0102a699e80a88ad71f2c54540478e22025417282530ad6230414a80470185230636386e700560ba22b5c2e5213e1c441028253012a255c189909b247e15d40f5856b0cb209123e2c253269a3eca285c6030f8a249449387e90fd6142c2b8485d83b60f241664829905218347f748518cb215aa3f9c7a70f5200c23cfc3d50f3e4bda3eac9af10911f4617986ed26851f36037847e8f7b0bcc50a92771f5509ae1688a0104d209ac72846cd8d9a246c604477b8a2e131a0a5c05b02950b4e91982d28ecb0fd43f989c705251ce64f18ae28e4717d4085c05b02151b3e36787cb0f8e3022367cc670f9e3032366c2e105ba2cc2311c5dd1046209c48b87eb074a43847c045d58bea061c6b69121239221ac2ea410b89d2042a30ac05b175d024602d80908be32c8c36786cd1621175683481d48ba7016c5ea440185b210047ce919c8b9f016c5bc45b180b6042a28ec7050e16313a21bc08704890f66543870314e50ba612984190866076c1748253083210cc5478213140a10a414a429993764bfa054cb9d2506291a02fc10d0275016e02f805b01521f445c740a980be02a402d8b088153214402f895f00b702a402d8a9a81bb1a1c1c040a980b610dc4e2829900b610dc4e280a911820fb406e85f10f761d8c64f894307b20604175931725860e1c54082fd0e721024411885d0646045c13780a30f9a200c7c29293189910de054805b11820fb406e85f10f761d8c8ee881910be0bac3eb92c3150102a602d88c101ba0fb44aa80a9138a10dc14cc1bf053110de02d88c101ba327c4a182d50f9a005c62640a980b61ef464f86c71482250a02dc05b0b6202a4311426d94562c0a05cc2ed0bda270c3db851d0ef61dd435781d88153214402dcb1300b60bbc05480b9086e02a405c85cf138209b499b4437837e1bcc4ea89d70ba502a630a889500b610dc2ea86c105de06fc1f5841508620e1c4ea86f30ba61ce40a28825101e164c96b80a88bab10dc1f5805b05de10542188387037e2754640814701ba1f5475b80d90b4e209443b880f08ce11a40bc80a900fe145c22a91f4886f27042ea91dd04db200446b876480b709b4464805b162509b602d8b4100b6185444a85b100b610dc13689350fa22fda136c7d114b1016e02d80dc819f236453f405ba78e016c067826d07d64f1c21f81bf15c227542e98181081a243c17e8e608bf74ea489e426da78e270406785fb0e462b8449a8c808357036407e826d0355068e12781a28def0bc437945fb8bf61bda552c6f30391016e02d861501ba0b3c2cf4a91886607524bfc61712fd2a3e1748fc28bf31aac2fc4a818f9a2f8a16bca8705ae28ba1bfc3b106fd29f63ba81d48b07160c529c11d024a294a285c5ad0a15224e5658893153d29b62b3850c9493176c97646a98dca1aa2516c3ed24d50d969e383648fe3062c3f846258c4a2cda514c11315f927ce0c489f2884f10ac21340e587ea03924fac18b13e900763d3801c89a700dc26943cb8796020a510d38f04952766105824691272b2c44949a5a78e2a9422e497f94522922490c2ed124124e644f8817127125ce0558b04925738f418e8e7c92133b1c1348eb491b705a46a046c587921b1246cc793149d2356363802b09e1215e2fa91210dae18da19ac857066a2a3a427c55109e120862b78f548687063446d429d86860a7230bc0ad0c2d1f261ef92a527711dbe01681e489bf137c27287428dbb076c166898107911b6e278874c8b6b0a8c01241f584a6285436d81f4854b16d4811405f81ba0c3c02f82a50c2a4a8c58388948c8b145c35181cb0d5225ca152c30f00be2c1c30a82a50edd01f6103808700f917f61ca8bb08a9f1a9c356803088970624631438983de4ca4295410f8782043a156d0f507510a8e12c8ff48433107410c827b09624b34415405f80be20841f385670c4a0a8c156843f11810ab642880dd0be20f9c3de86dd0c6e1eec64f88cb0f4a) (ReplayFast.packedGroup 6 0xc360488aa912c61e4c3ca879d07363cc202ec05d039d018645c8a5d140101762d880cd003a184c0c480910a42018402e8009064901760488521029616c402e8107802617d43d291210a021b5c98d84c704de22ec2e5405d8ace16c43ca839b04aa3bd41868edb0a7e3fc4045822b00ba3ca43368483020e3cb2030c5210296159c2d88159064e1e541cd82551dea0c3429f8ff1011608ac794866d09063cb40308106864f1484192c4ed07360c365108254803b184c0c487a5083a26049968153039e02442fa83f90a420e6c00e882b09da092c468885d0c7614cc2e59287098d00761fc85f50f4a09641e6801d06190956120824309da1922061c07b112902e6836897680f72b7404885b103f202e445984ef063e1d8c2e6842f00f6288c21c8a8280f722cc03d832705fa26bc25288b3064e016c1b28943278e275c1f682f508920e1c18f85b309de1d8c37580c3115a2122061c41705ea203c42f832503ba0a5414b82550186455c0de813f02ed01ee18f85cd09de1d8c1b284a5278e10e45218a410c4a02b40c9892500f6205221ccfcb0fad10be2d880b911664f1c1b28ab7158229345648961102a22a445843ad942a06fc5174327950606fc4ea432394ba02bc0df8a92817302e40fc8276817316c49e3818f018e0fb41918ab7158228ac30b89610bbe04741ed881b10321ffc451885f12be44542fb86c705d62b249e6844901721d8c1c38139064e09a471b4323831e16c49e3832314ce28044b088b90bbe206c40c88a310be1f5c3b193cd0d8e445450243238c2a0f7c2d893c7031e2974063817f07da0bf41c5811d0b8a064440c8f9310be0c8c3b187bb0bda04e471c842f1c6e098420583ac83f316c42318add03f2024430693c703022b3c83088231002173c5658615087225844f188b313812b3e55b8ac923e2209c3f588b19092257a0fcca2d073218340d381c9155207e430a48039046209443383611162200a561c409030221bc1269056957f009c5618e111be6013402580451c2a381455f8de69587009c01e803f0082010c71c8eb31d563ae455fc0ad0cae3f3c8b64abb878242e2559c29f05d610641cb8ab3076210c2559cba3072e34ea4e6c25923a602841638fb91f762732482ceef17c510f6482843d178d2ab63e38ae2953f04740928a7894ef18b48d6426b84d64a42538c9f7186e058250dc4191435297e1f5931694bb02bc05589d694a7097c45c80ab14b9294635c920d0e3509b645c826d0156294251fc58314a628fa52bc399068d19f61748bea86e309141258371194d000633e8000937f1a944df47db8fb63c8a51dcf451e92121c70b4a379d7e05b47724a35818e04e4509839b1d66396c45c81a093df1eec7ea801d13dd075e299861303ae0094879858e9467047c52049f998be164462c49dd8f9e307a4cdc4a120311bbe2f386ee8a4f11341a786630a4d1bde37b847a920b10f40a28abe8feb2d3c2068ab28ccf199c3fa45a58e062daa2d1c3d513b916662cc85a30b4922ee2968535027522862f389048a171e4c285489387fe0e344cd48878c1a104496a81ac89c70e3c09284e28f072cc43e38b328be317c4593427794ea06fc4e0419987be066413b45c5823a4c8c45045bf82023e340c842eb85d6173c07fc2eb038603fc17b861f01d603b44498c8d1d4103fe16882eb0b7e171407f87830b8a0bac5af80af08220b440e28a371b22205440d8f9b0ffe33744d38b650b2a2d5a3c1c41113a24a4c05581c5146903fe17581a701d60bdc07685c50b7e0b443c181c5146e1c0c06c898f1d42209c28a87ff01fe28ca3f6c3a70fd91e0e055841125262daa2e2c2f105d62bb22dfc2eb05ee0bc45758b690b7e2dfc0e281c314762a7c1ef80ab131e208c4008d0903222dbc08e88cb176516fe57581c316d22a7c4c78823100244940e28a3a878f103406b88bb2339062e7758f4d02da3b12049c2eb18ea10541e382eb031a062c92c802500e60b2403a807100561b1c1da81870b7e17140c493a912ae0a5444381e9039235c44fc8397046a264c049858f1f763eda049c6c100561b1c4c981891f761e0c5c88092944b051c0a48aac93f30ed47f449938a321d32049cd31012634a249ec07301cd124e9088493078e0ed401586c7247907e61c5814508120bf48308825101e219c1b081f925ae05e403f890f0bea16c408586af05ee1484122490d883642c45e289f891fb0fa417a928491430bf408e920e908b257c1c589248f2b29bc1c7854d812218522a3c65d0cc61d32293c04d08c912be2438f1a86b312bc021918480030d643a888fd0f2a0004486912b211d041e880810682830fcc3dd87630a4e302462b8c4d0386151c0bf85db023e050408f85db08220a3462e414195aa05045614547838a2a1a293c3f30f761d8c7ea86c70f4a183c2ca8527038607142a38acf187a305c6158a7701b2021405689928a8f151c55d8c1314be303c4c785db015a21122a3cc390a8e24f45384547888a175c7f2889d11423e6c45b854d023e263c51245278d8e147c9bc8bf517f62fbc5f485d7088a3f946ca88a1116e151c993854d0a4e295c08b85cb10d626124cfc607028e267a02dc05b1cf5099602d826495a7016c5694ae180b62ba254ec05b15392b7602d8c6495b7016c6124acb80b630d23ecc05b0fb12b2602d8b48949b)))) (q (q (ReplayFast.packedGroup 6 0x84e071821284e3120c51d8213a02207be87a824882b31c7428c8033019a00740d380bf0122229430a89e3010a09dc4b393388173385c9388f48806700cc05c81c30906167a05cc033090610740c482ed02b21e5450981f501710566019848305da10740c48159073607d404880b98c2214640e081bd23d21c1c06080b882b300cc24182ed083a054c3088519037a244c61041538e3a02fa019c2ed006607040df8501112900ce20e8613265a04fc22285190bca070c109898102b2120c32181530312150c50981f5057625dc01986ab099a1fcc29985cb22ea13144358271004a388c0f78e130846020c1348b0a85771074996813f088a070c0ac84830c86084c28c85431426445c045913d03de010c29582c704560aea2a1c483184244f425bcc611e55111638e81a7003a02440e7827715521854042838b1bf5084e20e932d027e1c740d3838704260e6c0e1801d04ee18540428dfa8427107499681590906190c0c481f50122146495182128067146410080330afe1b6a109c41d265a05642418213088a022a109c41d043202442f2932d031225dc10980c1098a0964163822900661612109c1ef0425111601e8043047e0aee15d877d01e639cc73b84851ce10aee74b8e99090a3a72109c9770092080411482cb11a6084c138d3b701ea19a474b42139c4637c470980831c3638741508e0e80f301e48504131839e04c4176827082630bb437183f90f561c7400e841b03121e9409884450bd608141e689ed04b225dc27684f882630fe43d5871d003a106c0c481b302620aec1098a9084e3073c3d5871d003a09c40ad8205026109c60e78271126104c622280e101c61eac38e801d0836062404887a50bea1404290826f149606ec09885cb021a00942768d6d20d21e1c4688244888b1eac38e801d083606f40e785b307f2081431c8a1a840312dc10080fe8713111407f43258af216a42bb431b8736090a188c3f10a850bd67eb813885d30bc40f493a4859b027c26341a3815a46a20cbc6ed132503fe07f81a317d503fe487873f121e03fc60f82e9161e070c55e841105ea0b3461183e30bc230540cb8a09014630443b985e50a321bb44c984ff0e921a0460e42e9859a308c1f185e1121e02ac60a81c3032f2af41928196859b0ba41668a6085d3071448742cd921e070c55e84110bce03fc60f831f161e4f1c60883df0bfd03fe48787c7184603fc0e18abd0822327c58782df038a29840559293182903fe48781c514c21f1c61181c3157a18346b880cb0cc21c7460885df107a2d6c20a835d161e1be466986b90d7a033407f82cc8347243c0d18a6105d2070455e42e993ba0ba40d18a610a0217da0d1c18f121e27741748f87161e0f4c2f384050cfa304452982dd191e35842ef881b108e0c6c5ad81a30e260c443638fd717290c6e4ee82ed121e27741748f87161e1e9420284210ed62af40c481c114c20b7433e8c111ac2177c1c388c506362e5418083f31562081469d8389107d19f648789dd05d23e1c58782dd01561014210867d0b462e523b5c7cf0ef620544ee82e9121e17dc3b585010a321ba453089c3266e30623bdcf9b24fe30523b5c421183e17dc33e8b948e7f07145304723823e4ae497a467da54619f2378c8b914c602ac58846dd880a34da02dc05b14662752324ceeb1dca12147734617a2424f3485781ce8bff282460a45f79822243c21089dd0cfa3e1c58780af05ba266460a45ed815610142d144ef8b22117a266c41d0db9129621f801c8933177c40b811f0a521334438446380ea4282217c2550e72099421781c114f1042e12a810b0e71095612a826508c612643b581c515160f6c97a88151f36263c628449988c6099421781c514f1118e507832704aa1dac30684630c4e2f92231c2550ed6283c24c8b81071e100c23188231f36200443e93371a6e2a2c599849d0de1126620182d907a221f47cd8463a3863142217cc5904aa09942f08e53102a3e6c3e58a0f03861ce420891c3187d0c9e3e58c5884ab48245078ba1176e1ec45d3826504aa29140e192f50e720c96542881484ab0714132410b83860992061cbb318ce1dac62b40bf803a1eac44a407b942a0b5454e405d8b9e0b544f1401d818601ec02e801d017e17d40858a6f0a9a16c420283d111061ffc28081f993c6467c56540bf80f6073a00ec0c300f607e42d881cf0e46007416e89e2803b02442808d6d22422a040a5841d0dae0c941fc85f5030e0b443d28521017e09544b18613003a27d407089f31f42131c27683cd20d20aec95381d484ab0bf41c585ff11c22a8c38080ef24460e6c1048254817f28e416e8a6680bb030c03d85b11136030c03d81cf00ba07342d8873f01221e541cd80bf061b174c3ce8f54817f16c46b681870f4a184c05f826f061a16843bf8558861b09bc30980910b261752088c4c7089d02fe6b680911116184c1cd87950a42253c2fa8187019a1e94088878d0ac2274c0a68b2b2392462c05f830d009a0c9c99685890b0a1dec25b43279d1e091a186c7a5117642ac09d858f13ea125424c86e909f902fe27684a1117602fa0dbc09f079904462b089d3100e39bc0788e1915b23d5202ec1cd00ba073c4b181890f4a17d4048830d01ea03cc3ca85d30f3a0e6c7378f551c3213b4827832502923b8c0db8111258d0c9655582dd1455) (q (ReplayFast.packedGroup 6 0x53c042cc5d071a16c40a2859501fe021444343399faa25343db42cd92c645a4360428b840216542c8845c8513094c1f48415079909fe36185ca8463021407f42138bae24e20b9c93301fd050679582131c2d041e34085e7125a18642cb86b10e5e1edc49f855323bd01662f3892d0c320fe42528059093e1a1435888570baa127c34293cb13a6400202cc4a51ada44842f3892d0c321e9402c85950d5e1a9c08386f9051218ec35d85230b95041e2f38d6d224226ec83483f908d2179c89086df0c6e0b3205bcb5112ed016689080b7094a16740e081c50bce24b430c861f02e60164276822b047a41f4836808b020e1a0c352838105960a9c5a5835b26c22a5c17088ae820f448435886eb10ae041a05bc72f12c9016630f80ff094a06bc6b6912103820fe40e287a5010a05044a78225046202dc257866d2392097c145827f05ca4f2c14e841f1c1e38740418e1b06a6019c32b80588283187c25281af01fe05cc0428a3b1c26108c19c84a51ada44841fc81c50bce24b430c81410f0e053417a90690baa131c59593ca8283179c3bb81410dae1e82166cb2b098d05ce2528d6d0b3a44840e083f9038a186430f85e70f4a08fc25384af0dae1a940b989bf073e0e6c299875920d2163c1b582cd079912be0b480b6894f08a411a80ff035e35b412f8f87016e47241ca8879083e0a7c0428e1b1c1e387404193e7057112966b6912107f218643d285610ab211a643593ca88b7053426344598b2e43c42b080ff20322302222c11f17f90f2638285a4874328ec07f43638f9e2ae219cc7251c4a3d8c2438f6e861b1f3c5c7430598ae047c54342f597660e3c60442ef88224db202cc05912164f9c70d42c99df6199c23042bba2420bd2156c66320ed0a5627990e3058d09c62f783a0843311a407f41ff88320b241658259094e2aea0f1c8491409077e00f93250529075e55987ae82b316c438e84a481f3097c0c7811d01fe073c1ed81911036228c3ff80f91596269c16a85cf02b2469c48d41598e3a007456e8397145903e69e3818f010a278c0558add039205642e782d501f2065606d891a82b3105417b8195040a0e5c55982c707664c5a08dc11d023e2bc2031c54708c900be38e811b005e184405f402f82b2046c03184f50dda00bc07f85170e3a075c05f841d03824ea40198fe7037a21948fa41d785da1a8a0acc06309ca13dc372802f01fe062430982ed02b1015e37280570395046e03184f509ca13dc37686e50dd200bc07f8517099206240e182ef0236184c0acc5170d46015c322411b837e0bbc07f871d083a174c3ce81d723ea00f443280c104b2474c16388d3044e08740ac8f571e8e020c08d8f4a83af4ea417780b98d463f9a031c02f01fe145c17691fc80af1fcc9404033a3d21c1c060402f883a0624241803301c602e40ca85e50a32070c1cd81f5005e400c3ce859d03820c1402b81cb08b244f485e804904023e244df40578e1e1a948f0402f832a02e428c81c3083a0e6c951818903ea1844176803301c6120c264859104322634031823f005e4cc402b8e1d1e6a06ee07b8e7280af06240ca8611017214640e1841d00c61a9435587f3099200cc176839b2546164410c848301c6263401781bb230a009c0fa9331046a08a411f830f053e020c02b83cb03be20b438b82b91e2a03dc72c41bb988e072a02bce0f1c2637ac15c826716b220ea017c6a50d5608d4114823f07360c3c20e818903ea0a7c0eb81bb005e078c70d808327823c6432a805683c7194c24380831c1e00ec02bd1e3057100be11f81bb0fe60c3c20e81891eb6194c79a8057095e00bc04181e5105a20d438b901b23f2078c7b783631d85015e32987f3061e10740c48e0d1c1200ec0f2882d106a1c5c80d81e31bea0cac04d83c91c3e23ec87f858b00ad075e7de87810eae20dc2c741bb9ee23d942438e2680c71074241803301c60bb40ca8519131a02e40e1839b043206240fa84c9053e06ec38782c3057e0ca412288650116462402188c109fa020c0e5916f03660ce432480631ee23d942428f7c80c71cec41688350e2e406c0f18f1900c607fc15c86751eb906ee17681950a321d2a0cac71d017e1c7400e80b901220e1c0d382770c2a178404281679ca6047440240b9817200cc066841d031205640e18a1303ea4a8c0e08167164229620b3c08502ce303458580ab224a3e344ca4167871a284458082dd261d056604880e195520e2c30a40b98e3a038400e87ab01720564176803301c6120c045913d0fa2010c27e81670f1208ac4698ccf017d0386176803301c6120c0708167a0220ab2070c5e502b2070c30880b900fe0bb401980e3090606cc0e0808b231244f43e88043008213f427d86e90dca170479580e10d821e742ce853b1eaa033c2868abf023a0b7490483051666076c3e58a6d1dfe2c2c1338e6e81c316442c78fbd069a059c07087cb14b21b2c5fe40e181c20b7459940e197fe1b2c52d40b982b20bb401981bb03ae070479580e30906385c1098d850172263451d40b981c2038c241841d031201248ba9331004a280c29a85310a6e02e432e8194842703dc73441d782b20c3401980e305da05640dd82710906084c05c865d036603840c482bb0d0e1fcc89985a10a5a116c8ba84f103ae116215dc65d012210741208d69204244cc7e18a1903b5) (ReplayFast.packedGroup 6 0x3892216c487085a47e478d44e98cbe132428f80830cb2196c3148519215e133c264851f0712146c27480c70aea09a42e2ce13090e3cd22bac5e90992147c56385f10b220b3410c85218462387228dc35120024c6c4bb45199e76388c28b835101ea3a7a28bcf6d090e388a274cdeb090e39ca240c6ab0b6111163a58463040110e67a28e1709163d32216c4871edd103e24084f306f90eb657b88cb16490e967b88e27090e3d920dbc1b70b950e4604193c10076386a1b2ca3f0272283c75e43459bd639cc2438e70864b3d3c7344323871a2c02169ca7b023a09e65d4811f148d046e08d8a2e84ef111452c4261a56e1f2c52c41ff823a15320f1c2190649077e7a68f45090a3d220cacb391841053e3f0904882970bdc2d840bfa726485a03dc3af22ed018620780db068a45fc4d8405d80ba01842a683db023a064440d87ff03f206542e7405d80c207242a68637023a0f6c0c888151152173c16a81e31401006628d807b039e146c28b805d003201ec3578895012229bc3ca91210d8e02fc20285cf13c634dc43e824f05a6213405791a515b502fe38e87ab003a0814176912113da14840e6824521ba04c203dc2f700f61bcc02e82f70032145c063851b00c21abc72f807b072e396c1a984210e3a023c47588ed1fb640943ec83912476018405f407b8a36145c38e801d00ba006403d923b00c2153405fc9e315961b4c31c407b837e29d44f1891b13be2b2a00cc51b0a2e1c74179834100f60fa405f841504a60d940fa8047003a038c00c81bf0e020a6a071c341247627042a68e531236206c07088a303be1b1c0d18aca817f01ec1f4843f00f602fc28b851b034e017438e801d1236173c06d8277132e2b2a05fc51b0a2e29d42e7860d24de209c48d87eb10922b2a03dc51b0e3a02fc28d842d0a2e146c03d80e3029630cc190814f0122262c274414f8a3622520a5c2f30d5e146c3a286eb1129038e179909f04a6011c38887310fe2038c2ba407b8a36073202ec51b05a2017403d86af0e8a052c37589b71129052e28d89e30d5e01ec02e85170a36052c21c81cc82970b443a286c7029e052c10291bd112a024409890dd0b89053e16a82d1029e153431b893512aa04742fa87c4829f0e5c10281fe81cb082c21b407b8a36098438e801d00ba145c2fb814f00f6257c55b84bb01ca2b2400c93a31455039628d807b12be09842fb81bf151e182c06c80911582145c55b814f0e3a0074168926f0d5e188a03dc2610bee06fc28d80910e3a007402e851700f624945218a8301b2182c9308823104e227c3f591a71f02299c00c870b0c4901ee0a782610bee06fc0c7851b0e3a007402e851705a20f7417e838b04f2039403d841503522a4c1d684bb064624720d4c181028a4984204880280f701ec93081a9104625544de8ae081cb17dc28d838b05fa1c7400e83dd0a3609840df805d0032173c0d48a7480330fac20a801901ca4c5a13cc5170a360e2c17e871d003a0f740a782610bee06fc048805d05a22b6c4938631126a177420a8ac3122a0e946bb86c715e628120a7c14f0a362aa20a7c14f0a3615320a7c2610bee06fc28d871d003a1eac13c86c114ea0e2c0a742798a361c7400e85f701221eac2c9810a84c3145c28d854d00ba098457986c704f22b2c05689c084f31c7400e923b0c71098628b851b0a9a1c7400e923b00c2190c1308279114e207c65b89c084f3146c8d389e284c3257c50289af0816146413082788c87018455b8a0113ae0bf4205851904c2241a31ccacb1236270425d8dd912c118c64af8925108a0bf41ee81a880bb1c0428b851b00ba0a6a21cc2d115490a6e53a8acb123612ec2ff405d8c621c0428b851b08720a6c02e82d1249518de0df81a712860b541d6429b8e3a00740d385cf1236036c2a6827715960f7414d44398c6206fc0d385170a361c7431b801d2476246c2a68aa904ee2b2c08e80ad259210e425d881b0f5a233a31bc631037e146c16881d7887e0ecc0eb46318e62146c97d88948bff182406c8f43131d17de28d81528beb375c0d145ef862e3b2a253c2c5094d17ae5fb80d91571174e16f82db15d9171664382448b671cd420345ab8eba1e622d4c5a905ba0b6457245a9960a0b545a740c381860b8450745a58e2e167e47384828b07070c075457f83364cba2bcc47927521f7a2bbc86d24ba04e2253c70d094d154e34593aa8a870f8c1f08a2e89231d544f442138712124410988988a631f2c59940058d6a0012296c0ad01b203ec3fd87fd1f3620041cec39d238514ae2428f648907120c34d45238906401a247c48320e511c62418470811f120c04740ff891e03fa248c49101fd122e24580fe888f111c07f4489891203fa243c48701fd121624280fe8357182c0d542959ffe0a521e3c2d5078d14661ed85c48a27063c2c1410f8772043a174c39905d1143e1f38a56884f1cbc42840a985e602a21acc65d06b1101e45080908353101c0d44375872e109a087c375021d13ee1ee886089ef181443944cd8c1a248213cc17f04f1096e176825a897b027452544af8fe618c2253c7f310f5127e3e58c3a88d3127c23484a58f962e0224fc7cb18a111a63e5870b15c612f45994135802a04d21b5c5130b56143a1adc5d90bc22712042c6cf18120d6c95788250fd2232c62b870901090d6e5d98c09071a))) (q (ReplayFast.packedGroup 6 0x3e20e6c0e302a607342e7812d049a06fc4e085e11236036c30089e2849b073453a412d8b621c7400e835300b6093409641cd839a173c20685b10e3a00740c080e301222aa430689e30c2a0ccc937429b8b621a440a9424d82a605640e441cd834e16c40a982f71549038e07185b102a60bdc02d8aa4801f1d2c007820081c707342d8871d003a054c04880e30c2a0f740e480e105ee48ac4c1849d17ba045c0ee85cf049a2aa415b818114e9073655481530b621c7404880e30c2a0bf40e480bb01c2097c2108a7512362b2c208860d028a4abc06c88f3104a0a6c97c886710aa0d82071c153012203842d8871d003a0fa417b81bf082e15344e083db267205fc2f08aa9102a163420582fd03ba21bc12688fd01c5054e0e685b100b6054a12dc2311bd5052e1188100825b245c02d8aa681eb2ab456f40bb81760fac0e2825a817707140df80bb025a2b4c0b1823100fe052c16880f501ee16c400c86af1d1a392c17c874c829706fc0e280bb0296058c56982310b62006476e42f9888a13d494c412d838a02ec11881bf025a0e5c569816305f2127c2d882f100fe1abc1228edd01ee392c147874c85f302ec0df839702c6071456982f1046208a422a80191dba03d474682f90e9504b60e280bb0b3608c424f82f1038a024405d823100fe05640df8455130e1abc12484eb09f605c4070804705f604b4472849889f730840a08bc3212513ae03f816f15a630840a0804704164292096c12d033637144bb42fb9dba069603f80f716e6392a05dc0bb038a056404881a505f6099437f814b18aa3cfa17dc1c5093e08c205dc0bb034b164c11840bb838a02440a5807f037e168417d85170be60fac0df922b034a02ec84980730b621aa435781f712e10bee5f38415038a02440ac82650b42052c03f83eb037e061c22a871d00321abc28b92c314be1d343a5801d26b60e1c3638a17057e0b0c30a84eb175a25c42c081dd0006321c80283cd0b9a0bec27d45179656274c07344eb80321abc0318200893f00642d844999d0a03d475a4455838a16c20acc3eb0f5607140ac444993e2081c0124095813a02547f0442d846233821e8c52912910f2657b8b251bfe28ba1a0c49f17e10aa61e482a881bb0c5406e86b084ab095439c4315800a3f02175d32f231107fe7c3902a83af2b0c40a41cf871a2f42059c06b0859017602d81c100ba2edc59985ed1515017660681c300b702cc0df85b105ee075c0ff80b3037e270402e81ff016616c417b81cf012206fc4e0805b278e0c54175854c862b0064357831508aa15dc1a085c1098616f4597871a85d7278c05580f8839f073c0ff89e284b710fc2d841ff816606fc1cb83e9179901863858060839f02cc0df89c101560f7c1cb86c7039e206c42389b105d6173c559820500f611220fcc5591ad9073e4e081ff135102ce0e78a6f0122185420285b10166173c16c83d110fa22a448d8a6f0f96212456e8501159502ce53784050f2a16c402d80b313c60b7469b88830ffe2254280825b019a07e21adc7010e860064118897a826344f43b3405b8b6212643d584eb13820d6c1f1809100b604c417b92c9103e247c13285a10f66006436391fc89d706fc0984499826216e456e428d8bb6047c294860502fe051c20882b12792240c1468823104a1e3c4008817101e1fa40c9854902ea15cc24c8653006a121c24787e50ee113a6208899e8263073c04881cd02622254137859b0c261752098c19b02a602440e6859b121a22540598130890301d410042b58aae0ad213fc1b704fd11ce7e9882f09d6148a0ffc1ff13810ed61da83b3075e09141948248885b022c2c8870687df179488643cb8c423c3a1a0c7470b6108967b08f79090a3db2002c3410cba196432d86ab0d5a16c48578005044a08ac87a83a507de1eb417f872b18cd0bfe2e28f32800b0d04002865f0cb2196c35586ad0c5242bc70586cf05fe299417582311c46389c71287ad0a390bfe367823d25de07143c185fb07950ae61d78ece84d311e483641e78076114a068c38d17a5008e2e98b7d05aa2cc2002c6ab0b62187c002401f80ce11ca002c005045208fc32f865d0cb21aac35680830722007c1f780d1105a1c5c011401f803e08fc32e916703ce264470d41e78572007c32f823f0106001432c865b1c46389c6fb8269063a15140f382ff0a990fbe28b8f608047008c15cc6ad0461007e114801f047e196432e865f0722020c00286ab0d5a08c471187190047386c70e8e0f085a0ae414f90b4803f1ab48bd865d0cb21aac3568629003e13f49e290010b6216442bf401f8d56196411d801f09020fba00fc7a5003e008c3c14481847631ba1f7c6ad0a31001632e823b047e1ab41a08f330cb63cfc2e291671dba191c355865904523cec3148aef06a23d0470580048683187c24040059e2a0a9c0028f3c85ff1324114823b047e197c32c86ab0d5a147c04184e904be007c1a08507105a1c5c37782ff0a36146421690b512de011c1f483ef0735146631586290a31146e31586291c26121c79a8519a78a40049f2844e85ff1ab4355823f047613a43778c690992147c31485e90bc6255c80085c50d5a1aac264851f0cb6197411f8629047631a44ab9001074a197c041825f0a0e20b438b82290cb210b485a896f07de01ec17f80c2885b10b470e8e0f22e6) (q (ReplayFast.packedGroup 6 0x14ae3a6874b12d6151c34687f309e21bf222fc52b1d890fbe1f7935b08bd0fbe9ad909301ce41441f7452b8a563b0a17ec2f705f916462709378860f282c0b18307108116367008eeb09163b922c1d3c7063e031a2c0c7c718a115fe2448eea8aef0c9458b45758dfe0e922adca3106d5155e784874a8aab0e6c3cb89be878306fc1188e2286db00c40c082f30e920db437f89f707720f0416380ba86db0bcc0f491190e350d7600480132242327c06042a192ba0d7400490010c52060422e41e18cba4f1480880090302461206ec22b046e08fc0028ec31d0a3ac475a80831d7619fc6ce883b105e03cc71e913d00d6078475f865700760a849f491a303ca3b1c12f8ecb061e17ec9298153142603741c086e906d9078611f8ebb046e020c19b8ec7121219440f090f106311536568838707320e5c5d38bd314f2047493e453589ea3ce2295c4891bed147e518839a82fb2ec40be851e839f073c5fb451f976202341c0451d89b6020a28dcc3717ae057a28cc7cb0665145e0c093c48a2b07647ea44618a8e118227dc71d1e6a1cac392872d1eda3dbc4918f6a8577076415d44d38ea2134a24cc4991d8913d679a84851e6513be7be852b1ee113ae78d84851e3112ce7af8f6b1e723c7c9f48e9c893f088c1be44999d86121475f445983fa0e6a22ac03103b61b1218cc3190bdd112606080c701320e2a21ccbe30f9e2ef2213c1d7031a3eba1cec1a3113a229c7cd881f0739105e123824b05da14fa04acf3f1cfa03dc713401d812a00720ffc1ff00390fbe1f7801c87d73f6400e40b3816600721eec5830039041e083801c80b3016400e43c39fba00721c5d06b00390dae809801c832f065c00e428b851600721b0c45900390d76277801c866727e400e42fd932600720f5c1eb00390bee4a3801c85f30d7400e42e5930a0072065c0cb00390b269e5801c858335c400e42b79f0e007214dd0cd00390a667f0801c84cb165400e424d8bc6007210fc611003907060e0801c8387070c00e42098a2a00720f9c61b003907b62f4801c83b3179c00e41d78bca00720e6c619003907264279050834b3d9c714848b1efd04b67bf812d090a41f40218f66825b122471441218f262f92061c7a90f4a468202fc5cb0ab6017a04ec01d226624bc9c64071803a01c42f489f1040a081c04e849d0186183c09093190c761e9c096859113ea04ea096c01d0f4e18ec307849d07ea17a49e589f5138d048600e80c3013a3e1c038820713e20fd42c881a50dfe30dc4e3813b2795030e00e809d093a01c41fa80c313ce087c10e861f0dee04b2061c01d00e2027406181c1040a058c10383f5138e00747c38121034b082421492ff043e25bc0ec41218a6e0c2c3b081150ac21bfa061c2050f39027600e8071040e0b9410289f102a60fd412981c1030e284c1cd809d024217042e183cd058220c429a80c2824300740e0815305ca01c41028209040e27c41fa85e9024245243dd86ce824300741cd8a1307ea17a40c3812102c63fac30793cb0d9e1e944084121803a030c307858f0b2a022c5ed409d803a01c410281530736284c104820705ca0fd412985e9030e0ee41e28a2902422e4c22489c7139a02744644121803a0b944f883f503824f2c91580c30b22187c2ca81d70116048421c40c3839a258a038c01d0c3e0074061807102a607041728a13073606941188e16834b00741cd8a130b2a258c0b18b911bfa069476d40c3803a07240388153038227c417281f30b2a021c2598597096a0e6c12181ed0186093459580e70595093600e81c90dfe0704038815312c60e6c50980c302761e7461b81db0399030e00e839b14260fd49e5828f0e9a3cac37f80c31ea507ce17289f1039201c40a983f504a641f404582cb058e0054126922b03e60e6c13242959dca3b9c2428eea84cb00741fa861f27960f0c3a686ce849b00741dc801513e207240388153027616442aa856107361e743b0824d000a076c705424d85ca090c0f681db0d9d07ce11b842725fd075e8f5844d25fd0726038815303e60e6c0e481d7003a13b41fa81870b221654045801513a64f2c02c83c32241075e00e81530736284c7c381c112c60b940e6c79d02c607347718f3111de0b8451241cd82c614344828b9105c23b6a0e4c01d00e2054c1cd81f3030e01641728248837f187c00e4071803a06fc3f88419030e094c1fa85e913e21c4403889ef003a1fc44f88711213e07cc17283f51f0e061c12984190866060414a8ef70702075c0e683f50391075e11a86810531072600e80690392351a0e6c01d07ea1d9411a82330393187c00e820103d60b22038c01d00e237142c889fa838b41ec95f41bf82a6011c24e86ce8353165c00e41818b2200720a9c1c5003904b627982008243001435840e387c60e2c17e81d726710386355894a81772cd43a4409192220024818405b898e156200ec05b03920a6c02d8a750b621c7400e891b01c610448e18823100202444e0912513c5024648d84112386209443388270fd6208c06c81810b621c7400e8153039a105414f80e301220bdc05d80e10c2a0f7455489e305fa49f40a285af03520464090836104a21c04014836a81f318f43f7405b82a606fc4e0854d034e04b42f08e531032217c40a88630f56016c2d880e301222aa44f187d7015619dc1328a9b0b26) (ReplayFast.packedGroup 6 0x19417b842b038625ac1348295066a065c0a985fb1ce6238c120814702922a340558a1c866b11ec0df81c304d20a54032833502a62e3219ac147029206fc0a98485012239cc19a933b015a2872242c2f707da4b0c5c8447b80ca06fc06286c10c362e3415b89b31ce501960df80650c7a18c406289630d822e3417b82b707da070c4d992c302c618047254271856e35b41fc925304e10b3673b84851ce10196032859d0d4a18c412686c1059a29f4230c96301961b02032c63708ce06fc2ce82010abe117c31c8e210c7a11ec0b5824b048a15fc03284608c73119c0df82010ce618e423d863d8c62186a31cc1bf0b3a08042ae85c50c96157c22f871d01061cec41788e90d3118de17b89630c6308640e7462f837e1c74416882f0e2e23a475687da896712cc1338e768acb072c29788d50ac9189606c87388c47070c1c990d28c37258c9e386c08a833a04726856f1ce910ee007874c885706fc21d427385ca071a136c42b0a810016849800527510246048861b1871086e0f5866504364e247ef90a681230d040e1809102a606a4048826503df30ec5348c2d158a13a461840f9a41a03e2053c2f707322fb40f740918682029c04881378386238a048c0a7037e0d0417b80910302054c5c68137073209b47d582eb03df0bdc1f384310772140c1398237215210ea09bc153171a0bdc09c81a11c7a3a140798eb4814f0d040df809102a606040538399034204e41188df6814f029c35281bf06820bdc04881810b76054c0e18231026e0d4461d8a69185a170c56283930c1a26845e5413792ee04dc0638df7133a0682053c1bf06820bdc04881810b7610ec100868b277a070c2c681ef06820e5c5628145179502460df834101220bdc0e186c1014e054c5c688e3039e08642a9ce7309b33a6421ec0f31e69029e1a086c1037e0a4c048c2f7012210f448887f7014e054c311443d92320bdc21d868b0aa61f340e182490b1a0e5c21e4091923211ec230809109b1188e4ab89768c4332348638df08c3f3a7474b84851d310a4e14981ce8c371f1c61d46138c9e1dba2d7c1d70fe63f9c018801509864b3a268cf390e423cf2237c1d909a1108605692fd25c10f8e545878514890c7e3c98bca84eb386c9298e7084830e5c0be41cf839e2fdc120815314e5090613a831f04820f8c411811d10022e8464788cb184e31448928cb712b22c7a1f1c275039e2fdc12088231002323c9648c27278e3142120c31f0302311412082b115990c7e0e78bf7187e09d412092f5102a3e6c18f8acd247224a4646431f959a4abc5e84275839e2fdc1f183df18a22c7c0ec831e8483073c0e18bf6839f1f2c62882b7163e10140df82dd039e2b340e08a730156168c5d083eb25461b1c61380c70e2639741768b6a839f10840d381c7034e1f2c62882b7163e0b742809121184e1b1c057846f191a16bc3e58c51056e2c7c05782dd080a10843fd884310fa040413a8d3700fe07741c381cf040a0bb412045af9f364abc2d745f38386058a1ddcdf11d2e121c74c426d87761da20ffc26d0f9607fc2bbc577117202ac535457791722c62297c5330a5e16722b5cae30f962ae22a4c2b7008e1ef41cd429783021e8a135c29704d514761c79208899f482408e856a84d709ac2bb44b5837e3bb2247c5290bb6047c4a481f10a9222f4409881f02ee4b24684814915f62efc0568c9f17710cde53683d111b103268f581a9066d006613289630ff2284c80481c7094212b425a81a900321c74064848f1ce239cc3268673090623a4473882f0e2e3ab472c8223040a087472e874b0106108c380803b0be62332064c0191ed6032437f82551ef9032600c91211ada0fe436b826f239242b40648eeb0ade3dfa247c08900321c7428e8f5b0c9a00d404788e91fa620bc24780af099e141c7b6808326c60adc37f82551ee1147600c871d0c26023c47488e7105e1c5c7568f190446087428e8f328c2719cc00c871d0c9a00d424188e911ce3f4c4178717091e3ab40578507010608bc10e82fb1e2a1fbc079807107ea184c748461981122c7230ad20d24421e62309cb51059118462848e948c1f03ac6468e948c0b2c3436546019722254456b448d94f22ff462c8b25185a12345b845f785e62a522f9cab9078e2d52191c323161517c61c78bf08bdf17b451e80db14e517b65178a5912fa28f22f4c0ab1649179e52780ab160117961c78a448bc7104441482b087ff0ffc939432b865604e22e9c26d071a25fa2e7c63b01de350c1d8862e89ff075c27f45cd871231da2e2cf7d1ee2122471345c38dfe09541d245bd83ca407c24145b98d4208ac4c4836a8b67323475145b18b660faa2d7c4cd17a10086338869920f600822abc23900de155a2d0c21f03790ab611c82ad0e9913d6396872109ea20e479e457f8afe380218ec4ef063a12620f8c529023e064c2ed81f08a17102c28542cb847a08ac47182ca8b3707342e54597a68200c22cac70702c60704831457f8afe3b9a1d4c9d323110c6618c93d685a701bc0538919075109e616982788b273b143968eb485a70c3c09282d285cf3afc6fb84871d850a4e10c8235846206fc70e40939da23bc40b58e2c800b03ac049841505260b9c1298cd90d0200143f9828920724d6c0a9909b114a08d49b288fd1f750a4e1f480eb05ce094c14982351149))))) (q (q (q (ReplayFast.packedGroup 6 0x139e1ea84e680b3061c02c454785da191225fc1d7097d141e0df86a289eb104447c44eb8c6a173a274c1bf0a8d136e00789a489b306fc4b544d785e62f7226ac1bf0e9113460eb8f88899f06fc3a644c9837e1d2a25ec0c514fd128e0e78c3c88ff073c626446983b21a7215ac75705690be664f82f8849b0934478400f85ee0b040df80cb0eea157433086d7137e003c0d4874b030220e4003442187ca0d0c11888ff039d0f960a981c10ad50d0e0a981c1082215aa0aec20507e224dc1ca83010686312c0ae43ad839a061c1188181075a1e944ad43ad80ca03140a981c1037e0eb470e82690cd615aa03ac1bf00ea1fdc231847f0e861d2c179920c875b07040df88f715f2266c4c08c8d1be10eae3818ec8874f13a414643a385be276a128c6cf150e327c8e08b30842714c458540ff8d2e1abc118821901fd06de1ca811a831b04e419f840682d312c485b414b9eb20b9437f40df88d2283c2d94055831a06da016c193103222dc40d88a30bbe135426b84430b5a12f2011c6c7004630e45438b311b22206c45181a31899008e81586fb005a08c40118b1714d20b7c1ef85bf023a047c1f28b9a80471bec0168169070e08c4063814b145e015429d83ad071e0474585842107da4c5c0114055a6f22c940df85cc805b40ac37d86c7018e09940d48213005a28bc5948b250bbe07c429481930886206445b84bc805b1b1c37d82650352084c81580c7005a29fc02a8a790bae14a481586c709ae227445388a3109629cc30183a30fba0eac43a4055897629ca016c2df035209942ef83df1b221c9c78080b10946334c95a88151036206401683a704a201547cd88a3116e135426b84430cae16b425e852318a6222466e80de897b047c2a58763080e04e40df89e4842740ac58b8a69186230b416f83df0286176c3b187c9080e032c1d38b9b0b462fc20b4d02b046205a458b8a6905be0f7c36585bf185a04744658b9a82d308c40a58a2f0bbe059c1d6811f04261cb4210414b91721324063871d0da20b7c25e816911b6052c3fe8801113e364426a8443071229e40c08af9000d12f60df8e78896717c45cd44859a6e2a521b0c36118b111ee300847a89032e4430d447b8f3a058c25a425784ae018c2268009156910be18f8c3086cb1bfc1b28139099e482475e875307c61b2c21744738dd20dac25e906888e316dc47b85a088a71a3c2d540b9837e099405c4063837e018a21ec1ed030e29dc25743c39be238742848e2486c706fc3a1431183da0c421b0c7cb17f90d76545811f18b10d5e31486810d160a2a13ccea902f22a7c13c880d10024b7c522433d94f22dc456889b518b10cd62e385c90b8245d49d0804911b90cbe044808700490c7620c89ca841f0ee420c9380803f083c00f43178cae11ca0f3d06f0e2e19fc0f3430d872a04e2166c02b00ad0a5619e840684e30e6c3c3855a84bf073c7a486111ea1093e32785bc843f073c5fa41fb87963a5c74680ef1d4907e626d901f0c7d079e485814908e1071633a8357038a433a0f2ccf717c5011602293bb0181077e034848083a74d740e0933283a34da476b41998a52176c1e8811f11ea30320cbc7cb1421053e12780ab0331050e46f8a48809f106c0279098826712945aa40ef8c9a008201ac7cf171e047452c4007837e16741008007006a09a414a80ef08f60cd40e3814704e215aa077c201006a09a414a80ef12c6051c096c36315bd03be077800704024cec9298153023340ac01f40ef806a08044898601052900d6100800703822e3407780651ce640ac10082f3006903be0e1820103822e3401f80d5187202b454340d58f9e295201fc2cd1ce5001e2ce8201000e04640e081c301aa04b414a906d222e06cc01e804109321a7c1e1808309861b3c46580ef041a050c01f823903be0c5c186403f840200fc27a8f38825b046406a841b043e070c4b182010382001c09f81bd00d241f48c4849922ae05b410281df126e1b3c11c8c9f028604cc27d8ef70ade04b20a1cbb3023a2a1a099c6cd09a1035608c859d0386080400380d511961b3a08cc2010b3a09a414a811912c611842b0849902da077c1cb8600823308041348295000e051c07a820104d20a540e6859d023204a40e380cb06c205b40ef8397172104a6197826e8233327c3d2913d06ba17ec272818703f100fe39684b2806b06fc3a5821f0b3a019400381c1171a39cc0c4853b08f6097c15b8091006a009c01f8041093202b421e8f5b1b52020c74c8507142e06cc4198559052a202418e8143025100d60df81c1171a39cc83e84d8800f001c01a81c101a717ec029c2f3032d00d619a81c7000e44f403481cf037e01ac14a806d00a6167423d8065006a04cc24c81051eb63a6478d81490072036c06981d3029d00d60e08007227a01a40e7806b00da014c2648335037e167429d806502320d4c7ad8f6b1d323c6c32680db191a07ec1768bb1107608cc7e981e70105001e0df80651ce6001c0e088e3006904660df80d594260e6c0ef4035837e3a6464680f305da3cd2003c1cf037e13f437680651ce6132419a859d0a7611ec0e38f5b1ed6193401a84531112223c38b87e7090a13ac8369117116a010424c80831d3207440f280d501a6046400344eb88360d4c0df82950b42433c5c1820509d5121648982950292179a19ac1bf08f6) (ReplayFast.packedGroup 6 0x15c00f80dd034a235c118817f0bb62c3430292f5102a20644078175027e163c3cb81970646303405582610c1214f206ec0010e5e015c00f853b037e070c08282eb047e08dc11581370596140c06e82a7024d04160e180f7015200043528029014a07cc069872f09ca1ba40e784c500ae007c29d81bf05fe04141e183dd01ce24f4667932f0dc20b9c2a283a4820b06fc02b8487037503de05480010d4a00a405281f301a61cbc27286e9039e015c0df8f5b1e663d8c73885091d2e041407b8e1a820b00a400f853b037e0bac09b81a51d7d034e0e681bf07161b1c16640a9839a07cc052802900021a9435587f3037e02a406986c71a3a00ac2e585330afa075404883891ec61f047b340d3839a02a40f980a50052000435286ab0fe6007c29d81bf18de08c42e585850a660ce404883891c360bac11f8b8d146e0c92054c1cd03e606fc2e085c901a613548ef8a1706ee02a426340d3837e46ec617886b0153002c009808b12ed029629d859c80af14ec2ce80a500021a9400f853b037e4044446903d06a24cbc4ab805712d902960148001003e06fc80880a509fa13449d482b70d4a0d4487a86ab037e2bbc1b640a5803e0004808800900261a941a8888d037e1cf437680c112ed00a6000853b271a0024808802880af08ec4bb40298a760004448801f271a4e6402989bf0052015c0e381b3039e0d640df89770e6e01be11883c280af002400681c309b60c640b0858b0dfe146a014c0010a764e649c6800906b206fc01482f703860fbc4bb40298a76000444893990052014e0df84c30db213fa014c1cd0a7600049c6804d050a1a944df805300520d3409e87570b1e1672014c53b00024e34004800b27320d640df823b045200a40748976805314ec0008891271a1f44026802727320d64142801f053e06fc1188083037e38046f58df71c3a383c70981050052099c0528a2e80a700044df801f038e14ec02982290736106c18483850aaa1672029c1cd003e071c29d8001271a014c509841b061206f469d915680a714ec000938d27320d640df81410e2a0bb48ab4001839a007c29d805305d6000414287a30206125c021906d230a4144045907d0c5218ac17e8015038e214c2d0871b08364ddc1cd8a1304bd000600f853b00a60bac0df871d0002126475f8ec5070643d463f84471d9a3ac40108ea88003007c0298001171a14ec05480d303b21e942ce8119111a01bc02b8633011648bc0058110823306fc08c40d38002047c00f80a9145e034c0298b8d0a7606fc9b990fd111a089401f80910da615da054c0d3003e014c0008b8d0a760bac15b80a90dfe43640f4850f0349034e000811f003e014c5c6853b05d606fc06982f3056e07f40d083e307123d92069c53b037e000400f8053171a0bac020d02b13c9000600f853b00a606fc06984fd0dd21bb4108888d00de0e0c87a90190d164dcc045842b0082159c00f853b00a60bac03f81bf11ae069458680831d963ac476680010d9508460df801f00a6034c27e86e9039e14ec1758499034a10ac0e188e304221bfc27786250c3d084617b8399160e0f9c21883210f71069608f88d681af06fc0538a4480af216421540538a7606fc0298057099210ac1b182ed245e09348288591039e455c2ce8231192a113c1e1405780a614ec02b85910d7e035c267868d13c1015e29d8057099e0bb40d24057839a16740f98285037e414439993790012124c9f08056834b14ec26782f7245e05760e681bf03e616740ae871b0c56477c22e918500920a920aec62906ae461402484fe81af014c00f853b050a091417686bf037e4fe439983c10e360c843148339230a4dcc02685c508be1eb41ae4053839a007c29d81bf040207cc2ce857b017a172406b881d1ed2477c9f28053275213f4098c73312ed035e0df820121ea14ec2ce85890b1a161c0d280d70f823dea06bc1bf0e3a035c223848b0042383a06bc1bf0f823d8a05ec201017a36e46db844e817b02f42278c930916365205ecc950916365a00fc53b003e0adc2808d6d2242167402c86d7013a1494057c1cd0f4a07b40c3844f237627d443590f50016098c137409d837e140402c8d6d224219842ce8435056e0fe40e081ed051613b4098907d24a60054137910f23aa340c646861e803f08c40e0853b037e02bc17983f5003e48ac24e8ae700a628341d4809d0c42170a00fc53b037e07b42ce856707ca08c40a983410aba0e2470d813100d201bc0368e971eb63c6406c80d7003d02be0578153017a1c74118834307ca23fc10f40af82a602f46068b0b07c214ec2ce85d907ca183411882d105aa2d5405784ab02ba1bfc5078b8f0c4e2ef42668bd7122a076c3d986c709a905762ce83e5046207040a981bf042232542f5815d1be22ef441b879a842309ec0e08153037e41f483685fd0bd619e45de40af8a7606fc1a0855d015e0e2413a40bd88420b74298842105b2129416883e5046206fc12983f509ae01c405e8091008e08441c486b31c36051489e806b1dc906560df8194888b08fc2ab42ad847e0ab218cc2f70c4502ee0df80ba862f06fc22241e7837e2dea0aec41902b900e601c831680cf019c0f3414f85aa053a0eec1dd06310ce60ec83388abb06fc2dd425f837e097a2adc1bf12f103860df80e0895706fc2fc409d89560272171c20905c5)) (q (ReplayFast.packedGroup 6 0x470428181e9164900fe01f802100ae070c134800f0d8201940df805b17223b9a02dc1cd007e008401e81c304d216740eb8153000a4cec21f8397135617ec1db905f06fe014c036820d233602ec8c48564807f008403281bf007e10fc1cb84130762016c420852080b7008401f8005072e003c360905f12320a4a01fc021001e1b040e181bf02c62e441188e00807b003c0108153007a031c99d81c30626255c0af8b8d037e08c4700803f17221b0201fc02102a600f4063933b038600040c08ad1028a2f4a01ec005037e00f40c08065007e25dc2a98057800a06fc22282d2807f06fc01e800f0302019403a8521026e008201ec021038600f44718021046200040078153037e02446f580ad14f100f601080050aba003c0a981bf12ee0bac053803d099220e429a803f01e6187a01ec00f0dfe00840a981bf000a25dc1758001046e08fc04181dd174d003e0e6802102a6070c0028001037e076415b93c7001e160c16080cb15a21b1c36b802b007a26fc83486f1039e30bc06c8e2e807b001401084c90582136c9e381bf007a46ec0058013103a022c100403d800a008416086c70056003c2ce815303b2160c26d93c7056e1e9422781188043008402d8069007a001426780570dd20adc063811880d307340028021099e015c37487a509b207cc917846f1df6154430e4057839a001401084cf00b600040df806900ca167400380570aa236a446a40578042016c000805700d2001c03281bf04624dfc70e40698ace06040374057800a0084267805b007a06fc33186e50dce08045c68091117200fa010c05b00d206040328235037e01a40c0806500b600f4917800500420adc05280c7205639ca010c23f039e00840df80690302258c032805b007a001446b80ff1d323cd47a4889901e6108c4008cb7181900860df806903020194352805b007a071c0dc809d004208ac11f8059227a022c8c4855b00861a7c3bc828700ad029608386e909a9008602d80690302008204ec1cd007a071c0d980690302019435286ab0fe6016c0f9922f000a027426a8a170b9614bc22a8b83046902760df80690302019402d803d013a235c04880ad046239cc5c68e1c813b06fc034818100ca1a9402d81d509d6027411f8520813b01a40c0879d007a0adc063806500b616e481582311bd101a60e686a50d561fcc02d81f3007a071c9178005000216742b3806f00d206cc04e80a503aa30bc94040a5839a0ce430b84d5142e41a204ec1cd0dd211f436a833880d31a9400086ab007a071c2ce856700de16c402d8005037e42c41cd8a1304be1cbc19c863b0a6601a407b84b680d3016c3528001007a071c2ce856700de16c4858839b1426097c39782b7000a06fc2ae80c7074208dc135405b839a00f40e38005000206fc02d86a522ce0d440de83af083601a42ce856700de0adc2d89287018e0e6c5098c61146901a628b805b839a00f40e3800509921a2c7b493bd037a10740f3405980d201ac2d0403d800a016c280912100b21b5c01e84c880b70eb42ce8567000201ba01ec3ad0b3a0adc2808d6d013a216405740058462000417b82ed000a071c1d6803d15a20b4438e805a80df14645fe405b91fe128a01ecad108061fd200fc2f705e607fa002c1cd05ee00140e0922f05e6167400f803d21ea406457c8aef18fe400c77988f708e218cc009800927520d8c1d783bf00de1ba402d836a80df073417b922f05e606fc38e920d0462287c0e48e0f1c4238040778e1a807b073400f800505ee019417681bf000e44148cc803d047208bc5c18043069a41b40de841b00af284c7a4403d800a00860328234803f0014032823d278a08d2002c1cf03820bb417981bf000a031c9d485fb03ae45540c0801f0042404440e84df017900861768001037e0eec06d8b70803f07340e082f3000a4ea42fd818105ee48bc1769399066a47ac0ae8362800b06040028567038200f463f8aef21ea00040df871d004213f4029873d003e39dc7388e591cfe03bc725402195de31fc87a82f3000206fc38e86f10462396473f8e4b1bd60bac8638239045e062c041864f004100f60e680050542014c2b381c105ee48bc1768001037e07842bd93f9003e0d8c65f84f0800b07041798005007a0a5c00081bf046237ac0c086f0807b073c00282ed037e00f411e873703024e348ab806e807b00142b381c105ee00040df8181050a00f473b8e73091237ac1758103055a38f423e834d0a3228fa01ec0530ace07040008181003f0bb400f80298dd211f4951836323921c6a00fc2f705e6235c28c8972800b159c0e082f705e600040df800509fa060439e86e911ae14644b9803e800b0bcc00081bf0302001411e86f1007d00161798001037e1bc412d4001837e007c000802900ae0014179823d0e7a00f427e902b068900f6000800500ae029400f82f7038e073c0df8029047a08ec1d082ed05e6031c9d49155077642c450992a301b604ca002c0a500ae00a400086a5003e14ec0df81f30152034c2e084c3039e26fc06e84fd09aa00f407b81c7278e001438d83bb160e18942ba40f7839a1c6c017815b23ed00f601480a9037e037427e80010d4a02940f980d3098a007c11f82370bf600f48a692ef057220ac0e340dd839a03dc05480010d4a00a405281f301a6130c37686e90d8e26fc0e785c10972) (q (ReplayFast.packedGroup 6 0x7c029802911ae06642f44049800a0bdc4b181470002003c256856f009200e4000800f095a0bdc17682f303521abc05280730382026485e8def003e014c9a280292106235c04e811f1bf101ce00081a9038e01cc2b540a5801e0bdc0028001035229dc23280a5038e14042b540a58002003c0d4800505ee29dc23280390886258c17682f30d5e070404c90bd00a600a446b8199013b0bdc1b04049828e0bdc00081bf08ae0134024809d0382007c6f5409d838e09bc2b5409988361682049c3211e4d01ce9c391208073000417b80050f3a258c0d481bf00722f4c0a480658f263bb201cc065000a1e7400782f70072258a037c501035d00e617b8443091e000424a82ed05e61abc049803906c61c0403791210bdd00e600086af05ee0e6c25682f31ad2091c221848f092a0bb40d4873323d6097c0398ff12392026401c88d681330bdc3748d6d066e007c737409385ee110c24782ed05e600040d486af00ea1ccc8f580930dd216c40d78695066e007c1108e6e8127235c0e0805705c901d600086af06c60fac380806f91ae070401e4065801e001417b896305da0bcc00081a90d5e284c010806506c60fac380819711862ef2032c00114260084503879d095a110c4b191eb00ca071c172812f270e065c286804480cb070419b84b5029205bc2f38dee804303445fe400f839a001417b896305da0bcc00081a90d5e003c010829b097e014c39986e50dd217042628065038e01d40de841b00de1e74111823909421a5412f8031142649043b188d7161a050c1b0407580021abc0df81df01d101be17b8065001e0004010829b0dd20014036c1c708361e740dc81bf00b6287a032c00f004212fc26282f305da48642e3800105361ba417b922f03521abc0e0806502961bfc172812b06220a748ea832f13b2107a032c1cd05da003c01081c1000206a417982f7000a258c14d86e9097e131490c85c10dca48bc35781bf00720fc4172812b06220cbc10084770b5e49048b7878d07fa01162b5890306c100e617681c101d60bcc17b8001035206fc06f4021801e0bb4179800103521abc05180390986026426f80290e361a2c1718021018100e60e680a3001e0bdc91781f3000206a40df838b0dd200e4834802105da0bdc179804480b7258c09087cb0a1900e600781bf07161ba437282ed05ee0bcc00081a90f0200e4022c1c7275201148aa81cd0e660bdc00086af037a0ee41d7841b042a0e6c5098c8704be128420b4039801e06fc1c586e9014600860e081cf000a0bdc4b182d10ad6051c0d5400f839a001417b82ed05e607cc00081a9037e003c06393a10382067c0cd8039044608e4117832f013201942ea805b00420e04509860e80b70bb417980010d5e488402d4069839a0f144dc4065839a0c0c1a3403985e6003c063819b0072000435781bf1dd6000435781bf00ca05ac762406580021abc0df8e208077000435781bf1dd500e600782f3018e066c0e0800505ee258c00081a9007219b4338866f0076178c2b5403b9ada060c8cd809280730bcc06381c105ee258c01c81bf05e62dcc0634039837e0e1c11680651dca0bdc000871d0c9a120c4748fd300da00ec01c852305de01a42b5406d837e020a032c22d04420bdc000871d028e0524568856b00d205ac0928123049e381c701864d0b4a433a007c00f00ca00140df806d0382007c03780751c9600040d486af013a37b4735816b031a38fa04ec2f712c6052400086af037e080438e808f05da23a4473882f0e2e433c04e8221045a3794727816b0c2643bc71a409d9bce395c0b5853f041a38e42d8813880eb0004357871d044608e42508e571cd639947238e670cfe1934033859e80df0004357871d00de05b40b88e4d1c92378c047822f11d200e4721406f870e070417b8001035201bc1b5840707620ebc09c8a1306f6088c03a406f870e0704179800103521abc03784a100ea04e48ea85b10d26091a03acde102de38c2037c38700021abc0df8201044601bc7188e351c7e38ec32681c480df0704002800103521abc09c82bb0b621ddc3998695009e1e72036c2ed039e17dc562875b154101a617b81c71ada1d8c00086af00da2ae4037838700d22a64123820d10ad01be1798405090901b6294887f102e152c2eb8ac480d32a2455c4065800a0bdc4b182f3000206a435781bf034e181c0a38411038e06b41378d6d104a045c8ea880f0fd24db40ba838700fe08041238467082e08342b988570a522e9c1c78bfc801f001417682f300021abc00786150042016e190836280af045c01fc2ef0ad5003e17b800f038215ac179800f0382001417b896305da051c01e87c1096900f6099856b078e084a010c0010d5e18547938362801f000417b801f038e0bb417982d10352003c20d85a1019a123404888d71f1e1ca2007c00505ee258c00f82ed05e600040d4848d0d5e024446b81330bae05fc23a8199023e205440d88bf0ffe211c007814f0e821b1c2658be506b613da007c709160100161328001839a06fc0028021001e00f40eb84ab007e0604000933b087e0e5c2098393017e0ec41db86ff17ae015c4c4837f041a15f42cb405783ae162c2c2837d0986158a000c231000200840e1803f03022b440028567001e054c1998a790a9a2f4c2f0814512a64abc205860d174e208c8a18801022e) (ReplayFast.packedGroup 6 0x73400286c1000206a40f9800f05f61b1c015801d002630bc03486af0992136433d80cd037e00e49ca90a7048a090c331807f0112074c1c3885303a22b442b5803b8002003c17d86af099200748538663035243f40df8153160e04e4020403980021abc26484d90cf60b1428382fb0d8e00ac0708281094e1fcc12182890735004e0e6800f0002141c00e82fb0d8e00ac35784d9099207cc0028039094202e4279801300f6092412284c70006199425785cb03b6216c3ab836b24420af43df40398092003c00081cf003a0bec3638005037e00e415b80470d821e74301803b012212ec5c884b50ad204842ee8d231dba3a3407991ae809307344d6403b800200143ce801d001e0bec36381bf1ee61b0430181bf085e048425d85dd1d32369479a8ee701e615b48d74039801e0004283801d05f61b1c01581f3037e00e442d803b00ce16c40ea804914260e6c7a44067839a019c00e80010d5e003c26c82fb037e1bf433182010112214c5c881bf1dcd00ee0e6800f0002073c01c885b00ce180c283801d05f61b1c35784d903e606fc38e846b00da024437e93950976198c10080890106214c5c884b5007615a409085dd1a463b740fc91ae80db216c363802b037e16c40ea804914260e6c4108ee0809307343d2841501960fb40244067839a003c000801d05f61b1c01581f3000a06a44b184610d82105458380c30f6a19843c380498eae3e8413f4039839a003c0008507003a1abc26c82fb000a1e7430a89ab01320e7c0e3401d801e12ac000806d0a0e1fcc043806708ce0b3c17d86c700561abc26c84c903e600140d48039009201a403e82c5013619ec00e83cd095a0ed44fe407d839a003c00082fb0d8e01b4033846700721abc171808710a61ba4002861b035201f442d8025259a0a8c0e380a3160e11ec067812104aa4ada036c1cd010e019c2338001001e0bec002861b0d8e00ac35784d9099207cc0d481bf01261c6c190868d0a7201b4100801d065e13142138069077e0e142d08b91191a334200ec0010d5e06fc100801d065d021e0338001001e001430d86af099206fc38e80870d121a34387934500da027401d8edd03f63b6204ec0010d5e06fc38e856f1e823c940fd8f7e810f073403384670002003c17d84ab0d8e00ac35784d903e61fcc01881e70a6e172c01c804880cf003c00086af09920014033868b010e00547f34087839a003c00086af0992019c002846309420bec374861b059e06fc04380b9039e13cc00482450492214c9b18b07072a02362b58b9101b23a32043c00f00021abc264868b09b21c6a033c1cd001e000416782fb0d8e00ac35784d9099207cc00281a9037e00e4033806d0402021c19784c5064214e46d485ca810f1ba400086af010e02740468242813b000435781bf040201fc30d8387013a4d1405281c3072e32345c88e8a814b071c46b809900b618142d48f36813b054c0e080978ad632340e8408780021abc0df82010dd208cc10e8381268a021c0e18481191a3a2a043c0010d5e1c7402d8e9b1eea3cdc1e58f1c80db000400782fb0dd20b3c363802b0d5e136400281a9095a47ac043801b002a097404b8245049235a41948399062201b204bc1cd00020bec37484ab059e1b1c01586af09b213240df852b0a6e1f8a043c0010352003c17d84ad0d5e001426484d9010e4f8438d4087839a000c46a8073864214e2037c0010d5e09241da833b0732430a033c1cd0072000435782e3001e12ac16782fb0d8e00ac26481f30352141c2a387f30092172c29b885300ce12b48f5806f048a09246b4833b160e09ca037c2c3040e16d2033c1cd00021abc1718547001e12ac28387f305f61b1c01581f3007201242e5853710a61d7c83480050c360b3c0d481bf05320804999807f010e0cbc42d80b5012e071c9cf8415160e11ec1e681f71722033c1e780831d523ba439184d2809307340008547001e0bec37482cf0d5e13240d481bf0b82139426284e10402021c1978c3706161bfc08a8b070dea0c444d191d5038e090c20e82c3037900e60e68001001e0bec37480050c3612ac363802b0d5e136426481f3035206fc3ce8689012612bc2d584191356081469d84c509c224dc1c381cf040201fc1978155022e04e40bd81c1101624ec2b5400f8002003c25681bf009200e4700404d8e0200f2014c00103521abc23e92a3029a00a201cc0010352003c024804d0071014e380871f039d013617b81c100de0b4402681ab039d013617681bf01e2251201cc0490072000400784ad0886001417b896305da0bcc0d486af037e071c04c9331009a014c014934511ae420c03380ab1d5206dc4b6406783e238c419381710a260e54723404d837e007c7254049807200040078495000a0bdc4b182f30352051c03781c101324cc4024816b00e60274226801f00ce013409c830d08ca18b4027406782de05ac00086af0e3a38cc71f8e390d6e088447380671c69027600282f712c6003c0008495007206a40a3806f03820264024816b00e615bc1799331095a0bb435780530052471c9a29083245e06fc4b68ecd1a160e541fd836880e70bb400081a9037e4d148418ec2809300040d482f7001e00144b1814700de0124039406f838e01bc2b54073801e000401c84ad092a110c00282f712c60bb417981a90d5e070404c93311bd2)))) (q (q (ReplayFast.packedGroup 6 0x8cc113803103ce0c84041866d0c521a2401d87a5056e172c12e810d022609b469f896304e20c3c030403b839a003c00086af0062079c0099345005a006c26c801d098e00e418982fb0d8e00ac26481f3035229449b986410b96043401d839700a900ee0e3809908b100c600980010d5e06fc007801d035200340318015000a13248508201005a089c17d80390a0e011c01881c700920afc2a48615063a033436081cf06261c0401d84b5029225fc73f403b8d82180c2178121019e150c2204031800a00040d4800f05f6004c01c8507008e1b0401683870d5e06fc00e800d00c6005426490a1040201fc0e18397160e11ec09c8056805b004c00d80010d5e003c26c801d098e00e426482fb03e606a40168507008e00c40e389ab005a00e40f9800f00020bec35784c909b20074009801b098e141c0d480470062071c45281bf001a018c00a80052142080403f81cf062611ec01d842f019e14b45684031839a1b1c01580010d5e107402482c30486000c33293950b9600c43af8280805b004c00086af001e13640e7803909924d140be805f0f560adc016804080bf0734009801b00021abc00784d9003a131c17d86c7005607cc26481e70d1a090c00185cb021a4d140be81bf035200340318015000a4284100807f0072294402a87d314260d9202bc42f172209e2023c5b103aa04e429b900e80730734007801d0002004c006801500360bec363802b0d5e13640f980390f4a0adc1fc93a105920c44263805e807f07040a98001037e25dc00c84b6807300e400280c50382054c009801500360004357800f09b213240df81cf01ce05f404640398382054c007801d000206a4009800d00c61abc26482fb000a06fc01c93a1050645f414780e1007e089c999804700ce0b1c0ed8537041d011e0028001001e0bec00e801300724e8414786af099206a40068063007e070403f8153070e03140238096807f005400086af037e08049f08fe68073003c00e80010352004c0068063000a1abc0df8039062e25da01cc1530026005400d831107360e1c00280c5003a00040d4807f044e00e40e083f50592045c177817b15a21ce4562880d0bae4b2a01cc005018a07040a9800f003a000417d86151462015c164401380021abc00784c903520bec26c801d002600fc039803900fa05f41ca8a510e3647246b6407d80e6070400980ea80e700e4009801d001e000417d86c700561abc26481f3000a06a4039807d142e01a40438397044e071c20d80930709021e00081a9000a07cc00782fb0d8e00ac00e86af099200e403e8a1700d2136404381c7083619ec1bd40878072007401f800100fa003c17d86af09b21324961839307da03e203ec0010d5e003c26c84c9013209040e340738072007400086af001e132417d81bf00e602640e383972586417c12583ed043501ce0e6801d007e00e4009800f00020bec363802b0d5e132438084d903e600140d481bf019a118c50b831703d6110c27491d704960dc437e85b103aa0e5c3d589cf0e9e258c00086af037e07ac1258387018e1c7404a902b0a82192c2f6808f03e2425201fc1cd0072004c00e800f00020bec363802b0d5e13240f9800503524cec01f81c70132285c03e864100e6172a03ec01d0002003c17d80050d5e03249ae8316807f00e4000800f05f61abc01f89c7051e039201fc3f5001e038401c80010d5e136426482fb000a06a4164803f00fa01b424886890b5607a41a4403f87ea0b2408b81c1000a0adc36080392676082c0438387007d021e1fa82c9038200e499d8013001e00040d481bf01362d4404384b681370004357908d256207a43b24087800206fc00c80b680fb0fd400086af07020e5403682c9190e10dc4e3406d80021abc30c813a8073001401c82b700aa016c00286c10f3a12d40a488c680cf00143ce80670c0212d2033c0050d82048428683d7026615ac0cb840080ab001415b86c1003a000400782fb0d8e06a40e1815308f610bc09080cf015a4adc3b182e9021500e6009801d001e000417d86af09922944009801d00021abc00784c905f606a40df86e304ae00e429f9103040100e600e800103521abc00784c900260bec3718257000a1e740df871d00720ebc1b5802d12c6107c0e080c700aa0e6c4d1830f0b620a54336868b010634fc030c24f2056150202ac039002600b420f81c103721eac0e78041801e00044a0801d018e00144b1879d05f61b1c35781bf0e3a12dc19185d30a82023c4758fdb0fb20e341e98061169500b600e8001001e0bec36381f3000a06a40e1815308f6160c21780cf1172073c1ce802d15a100e60e68001001e0bec37187a500261b1c01586af099207cc00281a9037e00e42d0804102a6160c06583ed12ee10c419783750732027c7884041839a1e94363802b00021abc0e38d6d07f201043f7824304921ddc198832f0a720152020c3f91ada1e941cd832d13460f3486d826e8073007400081a90d5e003c264801305f61b8c12b87a50d8e00ac26c81f3000a471c50b831700d202241e6890107e60fb418d4013839a0074007800105f61b1c01586af09b213240f9850700260b14617867b00720adc2d886e303aa11cc3f784af07da147a01cc001035200140f9800f05f61b1c015801d002630bc03486af0992136433d82c500720e1402386148073) (q (ReplayFast.packedGroup 6 0xe02000c00104ca0034001800105da073c0028b0712c6180c00581c1001e0bec363802b083a07d400480330366141c2d8813f035206fc25b88d700422c3402d85d0801b000400182ed001e0bec363802b000a002c20e81f50a0e16c40d481c1160e04fc1c388d706c22c349ed4009801e002c0d980050012000c00082ed0a0e1bd41ca815b0f5e466c1a5400b839a000c0028b070012000417685070d5e136417d800f038e0994172816310d610f437a40058002003c005800504ca058a002c00f00060bb40058837000a06fc0e18a1307360034008800b03860e6c509800f00060bb441b81bf005e12da008c0c7096d0036005839b1426000c00082ed000a06a435782b7032a01fc1b2400b800a000c00082ed0d5e132400781bf040a002c0e381b302b605443d7807904b213e419782e303d60912005c003040a000417682fb0d5e0e5c99d87ee800b0024001800105da0bec00781a90d5e0704002807104ca1bfc0b1847906aa08149b1807b021e091486082c900d629c42a383bc8013000c176800f000206a40848009027201b40e08205055500260078001035200241ca82650b290026007810900060bb400081a90d5e002483192491675002600081a9001e44a400182ed0d5e070413290ad275e01bc1254003800206a40018153038209944b180050ad6104400482cf008a1f0401e40098006054c0008005038215ac20881bf04ca258c66e88250fd2203c303800f08f2239409f81a90d5e002c006800905ca0b241e7801105a2004c2b98467003208042328663009a0d8a00cc00100fe08e400c8178802715ac29480130a3a2ff2009c52919ba3e6c43e842517f900460df803f0d9225da006c003000a02440a98001038215ac208826512c6337441387eb0c0e003c35783bd05e6014c264400b8006054c00081c1037e09944b1800f08f2058c0c781a90d5e44a408490b7033a04ec00484b1060201d49da8526800b06fc00082650382003c0d486af056e14040d783f9077a0012004c00f038206fc000826508f206a435782f307ea018c002c1690591000e004800b000a000c00781c7036604fc00081a9037e235c05683610682047c1678011161a1c8c0788e848007002400286c1001600040d488d706c207c422181cd001e0034002800100260b3c01981d7037e1abc258800b038e06d491780030c5a18d431d832106123f9c0f384df040212bc11c849e80070734007800b038e0034002800100260b3c019815103ae00240d49129245e1abc29c801b0992137c1b182d100d2172c36386e5076e000c3c0834f00ba09843e58a0e80370734007800b038e0034002800100260b3c01981510012235c58681d7035244a4917813f0d5e06fc03c91df05c6080438d8449018201fc9b984e50e66109c3918069076e000c2d48327069e28fc67f4013839a06fc00780010d5e12c400481a9000a002c46b800d2252071c0da922f0e3a031c189809105e603840b285df05f6132486b828f052210cc214843b10d214e4336807f010621ac12181f30b960e1c6dc8d0b02ce00dc1274011801e00040d486af037e27ac2ca810920c64924025830d13fe0802006c005001e002c0e381b3000206a435781bf0e3a00342ca810920c6492409c804b072a009c187824706f2287c73b80830ce2093a006c0090016235c006811f0021003600081a906c1002e0008265001e17cc99d839700021abc17b82fb07261fbc1bc92c3038611e486a81a900121bfc215868d00ee0ec453881cb20564d8c125807f079e15e409f81ef067a09543918e41153e035a004c00f0002099400482f707da4b0c2f940098052003c00082b7018e06fc0d486af0e3a00240ff800b20c600340088e771cd2023c211817111d239746f5882f045e419c0414011837e38f2006c1ff018e06fc13b8e3c80170004044800f04ca1c1c00581c711ca00a415b80c703521abc008800d06c61b1c36b825d002a04e400940158f4a1372009c00900020994014800f11ca0adc06381a9037e1c542598e3d023628fc09387130bc900460008089037e25da006c1cd0002003c132800b245e1e940ec81a90e660fac30b845b042d0026000826512c600a40df800f11ca0adc06387ab027e06a4357871d070e002417d836307d61454168801f04721c049af839b079e0d4c50f87c30f22003404788e711d61c5c7ed87d9084a21f443f8881109a200440783c902f205dc040812712160aba006c0010d5e06fc73b4009801e071c0da800104ca48bc01481bf11ca0adc06387a503521b5c006800b00121c1c044825d06ce0d4c1b9836f06560f343da902b0262000404486af037e13241168a1f00a212540e78083078639dc739862f1256184a006c1c7001a0e1c00781b50002099491788e500520adc06387a503521abc0df871d20c64e1c258816506ce00941b9839526c600441e680a1079e1ed42e084a903aa19b48158013099208e473b8391010624ac1274013856e00a4815800f027e00040d487010e664f8403f8179101a203c40088810026046c36e8a3e802706442f740118f4a07641d9809f08960daa006c00f036a48bc15b87a50036003400a815107360fac1f986d704ba0042007c1cd000206a435781bf0e3a00140f9800f05f6132426c86c700560074009801b001a005403180390626131c8508201005a) (ReplayFast.packedGroup 6 0x4c38187c1001606a40f14005807e001400981c6800b004c0028009002e00543e78277001a0f7c5858c9f00e1003600b8009001a00a200bc013008900564658013001200a43e78b8f006a0f6c006c0150082003403a802b0b7d005664f846900462fc2004c0130042006c20283d5002a009c4658009003e327c104811d0082007411880ab0b7d0056010801300360f5400081430ec60dac20383f700a201043cf4005802e004c0148001005a0d4c20d802f000a008400d87c10f221e3c0bf83d5002a017c0138ec925ee0f442ed8143006200cc00c88150ca60ce414f896910d213044558eb0802b004c00d80010ace06a4465821908e2007c08e8ec2800b00b420d80290002159c00a81a9043211c411a84fb00b208f40024015805200bc016841b06a6005c00981890f4a00042b3859d0f9e2ff413b80430f2200c4019801906720a7c01c8d1d10d23b0c76285931d6211b41598203002a09f438b8b8f1d96239c3b692be805f00b420d8017002600a401780371d9a012c02f40378002159c01b80490026000401486030042006c013803b0a524bdc986857080931f3c021c029002609dc1d5403b8026000401486030042006c02f802702fe3b2429492f70bb61414845402f8002159c0d4821908e208d47b98059009200160458043000900b600980010ace01840a4802d0042016c00d805309ce166401388cb003d00b6000801300c2159c3ce8017005200b40da802f00763b34025c7cf04ed00ee000879300c100be0008567035202cc10c8471046900b600081490ace1e740324017837e00bc00b802c805f004c014841b0076012c09a8139035200ba025c0010ace101c3bb833f009d00ee20d81d9002600a40c487a50002159c0ab802f035204e415d9063080e0fcc00a83010eee0cfc15a86bd081e01342a782e2805f00042b3821908e2462411a4017822e004c00085670f3a01840a480171dda1654465878a802f000403081490026159c00b402d8002004c03081490ace1e74010805b0036014c273802711961e2c1cd8ee2802f033c53683d511260e3444240138382054c02b818700aa054c031803f0f4a35b48908013004e04a4435803a8027000401093b1104a1fa4025802f028e181c7d284e309361e3400f8013193e010400e80170dea00b2031c0550002054c06c8607030e07b42b3803f08221e946b68eb7104e1fac0319293014609bc15a859b09721c0c28840638082327c037405588fe00a40ac85808057082411840238d8e018a008c703131e3e6427a400180021b040118153002211fc015801b0386015406c92391046200469e8181004d00460358011008e16040a987c700d22a2a008c1a700ce103459f801104ca1834216406780e60bc403380730812004406c860b04ca10b2039d33b0309004616882df0022011c1f492c303090046008806b83860152008c2db05a20044033cc5116d6105458381531742038c5394011828a1c9416d926101b2182c4118827104a20043f5880f0a22054c2d3826500ce394c0358181002101ae118811f02e9019e3e38a8a804700fc000c02312c60604000400980520084009801f07aa02b420280630b461b1c2348040800300a403380090002070403584690d8e01c4010801307aa018a038c4690d8e00a406a807100c6068c1ea88a717fa207c0c94029805211fa035c1c1008240ac0358193103620043ff887f01fa033403a90b100e6018203acbf700422fc40588b0a80e70f541ff406b987e009c61680b11649019e00481c1008b019c52c4001808a1f3c000404584ca327c020800903822964585823107be02ac2df818104ed00061328c9f0082002400e82310002040405581c1003500063fe88010302070401380010bb6006a004c7a500d611fc01080250c1603642018009193e0994020842c8013008423f927f104e1fac3ff882310020364305801325063e0400d804b005e01140048041233e0072035c06b00ae00a44e880718f9e2fc2037c2e10e4a3e045f8406b993e09940208057082200a430580d9085900a63e78bf6804705640e182c10d8e008c23f8029003600941ce80d9131e004c4138c9f04ca1ffc00e8231015603ea011c1c30046327c0358265193e05640e180cb0ec60b04363818100de29cc5138a2f0822183406c82df085901be0378b1f152a2c944c787030bfe176c08f8975104501be05583df05be01c4036806f15a101c661f806f8462047c2df406d85be0f7c05583a30fda2722035cc45097a2b5c594806988220e8a011c1bf02b2070c160802305f23234075804500323a82033c7cf0035018e2fa8c8e8003000412840238002008a030c0010871017e000830480bb00041ec405b8002079202bc0010259015600080f480a70004482405180020bd2026c1cd04fd012e00080848093000418a404780021e0a022c0010551010600086cc807f0004367403d80020b5a01dc1cd0ab100e60008896806f000477b403380023eea018c0011f7100be0008be2805b00045be402b8002319a014c00118b9009e0008c56804b000456f40218002302200fc001176500760008b30803700045434019800203b2009c001187100465d38b0716e100260c38008801f29cc9a58a68801b02ac3e78b0a8017000456f8c57074e2a1a004c45100e100160c080068007104c48c837b08a6))) (q (ReplayFast.packedGroup 3 0xc00581a9000a002464f800700023adc411881701961d8c16086c7149201b4592400b8002001406c80130012001c75b88270fd60b0436380110e06274418f800f00da4cec58b4007800600140e18001002606a400540038002180c10c8003028e036475b8877104a16b41af40038002086400281c3004a1c0c2858aaf000e0e5c0df8f6f000a104c0e180010ace0c1c0014007800a002406582c10002159c68e80392332001a004c00900d60012004c0090b0211fa004c0010c0e001475b88270fd60364004801302e606a40d3800b0a22169c411880103621f1c0398a8b2382011a004c0011d6e20943f48147034e) (q (ReplayFast.packedGroup 2 0x2b3453982b1051a208c61f880111962e8408e89610f8a309c64f8b1e8007001400482c10d8e070c0098007144e000c64f82f9158a2a842ef80ad0fa9000e00280090386004c0038a270006032c3b18001152a0f7c0d4814315a1001e00980010ace0014004800b193e001c02e803d0bc628f449480ce800f) (ReplayFast.packedGroup 0 0x8013000a00243d581c30006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37588 : (runProg 6 (evenMask 217) (s37588,get4 s37588 0) p37588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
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
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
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
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 39] [12] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h40 h60 h63 h64 h72 h76 h80 h84 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37588 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3397,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z960 u20 20),(R (R Z4697 u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1555 29),(R (R Z5740 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),(R Z6771 u40 40),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u12 (R u8 Z146 8) 12),Z3616,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1128,Z5183,Z1128,Z1128⟩,⟨(R Z1817 u103 103),Z5980,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2602 113),Z7025,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3848,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u93 Z1281 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,Z6192,Z1975,Z1975⟩,⟨Z2787,Z7520,Z2787,Z2787⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4360 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1410,(R (R Z5584 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u108 Z2220 108),Z6496,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z2993 u124 124),(R Z7810 u40 40),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3460,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1020 84),Z5067,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1606,Z5784,Z1606,Z1606⟩,⟨(R u49 Z2490 49),(R Z6857 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z244,Z3674,Z244,Z244⟩,⟨Z1149,(R (R Z5232 u60 60) u124 124),Z1149,Z1149⟩,⟨(R u108 Z1853 108),Z6020,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z7148 u40 40),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u12 Z473 12),Z3880,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1329,(R Z5486 u103 103),Z1329,Z1329⟩,⟨(R (R Z2080 u72 72) u103 103),Z6260,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u64 Z2845 64),(R Z7608 u40 40),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u80 Z712 80),Z4454,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1470 29),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z6560,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1036 84),Z5118,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5821 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),Z6914,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3719,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1191,Z5280,Z1191,Z1191⟩,⟨(R u45 Z1885 45),Z6080,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2720 113),Z7254,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z515 12),Z4154,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1350,Z5522,Z1350,Z1350⟩,⟨Z2153,(R Z6370 u40 40),Z2153,Z2153⟩,⟨Z2885,(R Z7665 u40 40),Z2885,Z2885⟩⟩,⟨⟨(R u80 Z807 80),Z4538,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1493 93),Z5666,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),(R Z6616 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3569,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1096,(R (R Z5154 u60 60) u124 124),Z1096,Z1096⟩,⟨Z1761,(R (R Z5863 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u113 Z2553 113),Z6977,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z340,Z3765,Z340,Z340⟩,⟨(R u8 Z1221 8),Z5308,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1956,Z6130,Z1956,Z1956⟩,⟨Z2770,(R Z7345 u40 40),Z2770,Z2770⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4242 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1381,Z5554,Z1381,Z1381⟩,⟨(R u108 Z2178 108),Z6450,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2942,(R Z7743 u40 40),Z2942,Z2942⟩⟩,⟨⟨(R Z905 u20 20),Z4594,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1509 29),Z5700,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2339 45),Z6714,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z969 84),Z4704,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 Z1565 29),(R (R Z5747 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6797,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩⟩,⟨⟨(R u84 Z183 84),Z3632,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1135,Z5188,Z1135,Z1135⟩,⟨Z1828,Z5988,Z1828,Z1828⟩,⟨(R u113 Z2612 113),Z7057,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3855,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),Z5459,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1996,(R Z6202 u40 40),Z1996,Z1996⟩,⟨Z2803,(R Z7541 u40 40),Z2803,Z2803⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4384,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1414,Z5601,Z1414,Z1414⟩,⟨(R u108 Z2224 108),Z6516,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z2997⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3465,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1024 84),Z5090,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u80 Z1640 80),Z5797,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2506 113),(R Z6861 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3680,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1158,Z5249,Z1158,Z1158⟩,⟨Z1857,Z6036,Z1857,Z1857⟩,⟨Z2666,(R Z7180 u40 40),Z2666,Z2666⟩⟩,⟨⟨Z484,Z3885,Z484,Z484⟩,⟨Z1335,(R (R Z5496 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u45 Z2084 45),Z6270,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2853,Z7634,Z2853,Z2853⟩⟩,⟨⟨(R Z745 u16 16),Z4462,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1477 29),Z5636,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2302 45),(R Z6572 u40 40),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3533,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1040 84),Z5129,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1729,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1729,Z1729⟩,⟨(R u49 Z2523 49),Z6922,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z298,Z3735,Z298,Z298⟩,⟨Z1196,(R Z5287 u103 103),Z1196,Z1196⟩,⟨Z1924,Z6096,Z1924,Z1924⟩,⟨Z2742,(R Z7268 u40 40),Z2742,Z2742⟩⟩,⟨⟨(R u12 Z522 12),Z4163,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1355,Z5527,Z1355,Z1355⟩,⟨(R Z2158 u44 44),Z6404,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2890 u128 128),(R Z7697 u40 40),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4544 u60 60) u124 124),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1497 93),Z5675,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),Z6656,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1108,(R (R Z5162 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1770,Z5874,Z1770,Z1770⟩,⟨(R u113 Z2557 113),(R Z6984 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3794,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1231,Z5426,Z1231,Z1231⟩,⟨Z1962,(R Z6138 u40 40),Z1962,Z1962⟩,⟨Z2774,Z7367,Z2774,Z2774⟩⟩,⟨⟨Z564,Z4247,Z564,Z564⟩,⟨Z1390,(R Z5562 u103 103),Z1390,Z1390⟩,⟨Z2203,Z6458,Z2203,Z2203⟩,⟨Z2956,Z7761,Z2956,Z2956⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4611 u60 60) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1528 93),Z5713,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2359 109),Z6722,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3437,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,(R (R Z4712 u60 60) u124 124),Z979,Z979⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5758 u60 60) u124 124),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2412 109),Z6818,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3642,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1141,Z5216,Z1141,Z1141⟩,⟨(R (R Z1844 u40 40) u44 44),Z5996,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2616 113),(R Z7099 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3866,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1309,Z5474,Z1309,Z1309⟩,⟨(R Z2001 u40 40),Z6220,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7559,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z692 u16 16),Z4406,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5606,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u108 Z2269 108),Z6534,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u63 Z3016 63)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1028 84),Z5100,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1654 u128 128),(R (R Z5804 u60 60) u124 124),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2510 113),Z6901,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z267,Z3688,Z267,Z267⟩,⟨Z1172,(R Z5260 u103 103),Z1172,Z1172⟩,⟨(R u108 Z1861 108),Z6056,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2675 u124 124),(R Z7219 u40 40),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z503,Z4130,Z503,Z503⟩,⟨Z1342,(R (R Z5503 u60 60) u124 124),Z1342,Z1342⟩,⟨(R u109 Z2116 109),Z6282,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2869,Z7641,Z2869,Z2869⟩⟩,⟨⟨Z750,(R (R Z4502 u60 60) u124 124),Z750,Z750⟩,⟨(R u93 Z1485 93),Z5645,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6588,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R u64 Z3171 64)⟩⟩,⟨⟨⟨Z87,Z3542,Z87,Z87⟩,⟨(R u29 Z1050 29),Z5139,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1736,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1736,Z1736⟩,⟨(R u49 Z2529 49),Z6948,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z303 8),Z3741,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1201,(R (R Z5295 u60 60) u124 124),Z1201,Z1201⟩,⟨(R Z1945 u40 40),Z6108,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2750,Z7288,Z2750,Z2750⟩⟩,⟨⟨Z550,(R (R Z4179 u60 60) u124 124),Z550,Z550⟩,⟨Z1359,Z5536,Z1359,Z1359⟩,⟨(R u108 Z2164 108),Z6416,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u49 Z2895 49),(R Z7708 u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4555,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1501 29),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z6676,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1116,(R Z5168 u103 103),Z1116,Z1116⟩,⟨Z1789,(R Z5922 u40 40),Z1789,Z1789⟩,⟨(R u49 Z2577 49),(R Z6993 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3800,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u84 Z1238 84),Z5436,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1967,Z6154,Z1967,Z1967⟩,⟨Z2779,Z7393,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z579 12),Z4327,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1395,(R (R Z5569 u60 60) u124 124),Z1395,Z1395⟩,⟨(R Z2210 u44 44),Z6470,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2968 u60 60),(R Z7773 u40 40),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u84 Z924 84),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1532 93),(R (R Z5722 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2363 109),(R Z6740 u40 40),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3454,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1016 84),(R (R Z4724 u60 60) u124 124),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1590 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6837,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3653,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1145,(R Z5227 u103 103),Z1145,Z1145⟩,⟨(R u108 Z1849 108),Z6008,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z7137 u40 40),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u12 Z462 12),Z3875,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1322,Z5479,Z1322,Z1322⟩,⟨Z2070,Z6248,Z2070,Z2070⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7589 u40 40),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z696,Z4414,Z696,Z696⟩,⟨(R u84 Z1450 84),Z5620,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6548,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1032 84),Z5110,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5811 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),Z6906,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z290,Z3712,Z290,Z290⟩,⟨Z1184,(R (R Z5265 u60 60) u124 124),Z1184,Z1184⟩,⟨Z1871,Z6064,Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z7238,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z508 u76 76),Z4140,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1346,Z5517,Z1346,Z1346⟩,⟨Z2133,Z6356,Z2133,Z2133⟩,⟨Z2876,(R Z7661 u40 40),Z2876,Z2876⟩⟩,⟨⟨(R u80 Z758 80),Z4520,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1489 93),Z5654,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),(R Z6608 u40 40),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1755,(R (R Z5850 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R Z6963 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3760,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u8 Z1209 8),Z5303,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z1950 u40 40),Z6122,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2763,(R Z7324 u40 40),Z2763,Z2763⟩⟩,⟨⟨Z556,Z4211,Z556,Z556⟩,⟨Z1369,Z5547,Z1369,Z1369⟩,⟨(R u108 Z2174 108),Z6432,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u113 Z2928 113),Z7725,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4578 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1505 29),(R (R Z5695 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),Z6684,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u64 (R Z3290 u60 60) 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3602,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1120,(R (R Z5175 u60 60) u124 124),Z1120,Z1120⟩,⟨(R Z1812 u103 103),Z5960,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2588 49),(R Z7011 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3830,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R Z1251 u72 72),Z5441,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1971,Z6172,Z1971,Z1971⟩,⟨Z2783,Z7509,Z2783,Z2783⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4344,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1406,(R (R Z5578 u60 60) u124 124),Z1406,Z1406⟩,⟨(R Z2214 u44 44),Z6480,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2982,(R Z7803 u40 40),Z2982,Z2982⟩⟩,⟨⟨Z936,(R (R Z4663 u60 60) u124 124),Z936,Z936⟩,⟨(R u93 Z1536 93),Z5733,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2382,Z6762,Z2382,Z2382⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3401,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z962,(R (R Z4698 u60 60) u124 124),Z962,Z962⟩,⟨(R u29 Z1556 29),Z5743,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2393 45),Z6793,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u12 (R u8 Z152 8) 12),Z3617,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1131,(R (R Z5184 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1818,Z5982,Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z7029,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z406,Z3849,Z406,Z406⟩,⟨(R u93 Z1286 93),Z5455,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,Z6194,Z1976,Z1976⟩,⟨(R u63 Z2795 63),(R Z7523 u40 40),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4362,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1411,Z5592,Z1411,Z1411⟩,⟨(R u108 Z2221 108),Z6500,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R Z2994 u124 124),Z7835,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3462,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1021 84),Z5068,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u64 Z1624 64),(R (R Z5786 u60 60) u124 124),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2492 49),(R Z6858 u40 40),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z247,Z3675,Z247,Z247⟩,⟨Z1151,Z5242,Z1151,Z1151⟩,⟨Z1854,Z6024,Z1854,Z1854⟩,⟨Z2660,(R Z7149 u40 40),Z2660,Z2660⟩⟩,⟨⟨(R u12 Z474 12),Z3881,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1330,Z5490,Z1330,Z1330⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6261 u40 40),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2847,(R Z7609 u40 40),Z2847,Z2847⟩⟩,⟨⟨Z714,(R (R Z4458 u60 60) u124 124),Z714,Z714⟩,⟨(R u29 Z1471 29),Z5632,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2297 45),Z6564,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3051 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3527,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1037 84),Z5122,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1712,(R Z5824 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2519 113),Z6918,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3722,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1193,Z5281,Z1193,Z1193⟩,⟨(R u109 Z1905 109),Z6084,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2726 113),(R Z7257 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u12 Z516 12),Z4155,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1352,Z5523,Z1352,Z1352⟩,⟨Z2154,(R Z6372 u40 40),Z2154,Z2154⟩,⟨(R Z2887 u128 128),Z7680,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 Z813 80),Z4539,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1494 93),Z5668,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),(R Z6620 u40 40),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 (R u63 Z3218 63) 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3572,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1101,Z5158,Z1101,Z1101⟩,⟨Z1762,Z5864,Z1762,Z1762⟩,⟨(R u113 Z2554 113),Z6979,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z343,Z3767,Z343,Z343⟩,⟨(R Z1223 u20 20),(R (R Z5310 u60 60) u124 124),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1957,Z6132,Z1957,Z1957⟩,⟨Z2771,Z7351,Z2771,Z2771⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4243 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1383,(R (R Z5556 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2182,Z6452,Z2182,Z2182⟩,⟨Z2946,(R Z7744 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R Z906 u20 20),Z4595,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1510 29),(R (R Z5702 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2356 109),Z6715,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3432,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z970 84),(R (R Z4709 u60 60) u124 124),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5748,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2397 45),(R Z6798 u40 40),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3633,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1137,(R (R Z5190 u60 60) u124 124),Z1137,Z1137⟩,⟨Z1834,Z5990,Z1834,Z1834⟩,⟨(R u113 Z2613 113),Z7059,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3856,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1299 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z1998 u40 40),(R Z6204 u40 40),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2807 63),(R Z7542 u40 40),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4401,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1416 12),Z5603,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u108 Z2225 108),Z6520,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3467,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1025 84),Z5091,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u80 Z1644 80),Z5798,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2507 113),Z6876,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3682,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1167,Z5253,Z1167,Z1167⟩,⟨(R u108 Z1858 108),Z6040,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u84 Z2667 84),Z7204,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z491,Z3889,Z491,Z491⟩,⟨Z1336,Z5499,Z1336,Z1336⟩,⟨(R u45 Z2095 45),Z6272,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u64 Z2855 64),(R Z7635 u40 40),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4472,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1480 29),(R (R Z5640 u60 60) u124 124),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2303 45),Z6580,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3534,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1041 84),Z5132,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1733,(R Z5830 u103 103),Z1733,Z1733⟩,⟨(R u49 Z2524 49),(R Z6924 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3737,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1197,(R Z5288 u103 103),Z1197,Z1197⟩,⟨Z1930,Z6102,Z1930,Z1930⟩,⟨Z2743,(R Z7269 u40 40),Z2743,Z2743⟩⟩,⟨⟨Z524,Z4170,Z524,Z524⟩,⟨Z1356,(R (R Z5529 u60 60) u124 124),Z1356,Z1356⟩,⟨(R Z2159 u44 44),Z6408,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2891 u128 128),Z7703,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4546,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1498 93),(R (R Z5677 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),Z6660,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3581,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1111,Z5163,Z1111,Z1111⟩,⟨Z1782,Z5886,Z1782,Z1782⟩,⟨(R u113 Z2558 113),Z6986,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3795,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u84 Z1232 84),Z5427,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1963,(R Z6140 u40 40),Z1963,Z1963⟩,⟨Z2775,(R Z7371 u40 40),Z2775,Z2775⟩⟩,⟨⟨(R u12 Z567 12),Z4318,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1392,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1392,Z1392⟩,⟨Z2204,Z6460,Z2204,Z2204⟩,⟨Z2965,(R Z7770 u40 40),Z2965,Z2965⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4612 u60 60) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1529 93),(R (R Z5714 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2360 109),(R Z6723 u40 40),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3439,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,Z4714,Z980,Z980⟩,⟨(R u93 Z1580 93),(R Z5764 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2421 109),(R Z6821 u40 40),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z218,Z3644,Z218,Z218⟩,⟨Z1142,Z5217,Z1142,Z1142⟩,⟨Z1845,(R Z5998 u40 40),Z1845,Z1845⟩,⟨(R u113 Z2617 113),(R Z7110 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3868,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1315,Z5475,Z1315,Z1315⟩,⟨(R Z2002 u40 40),Z6224,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2835 u127 127),Z7567,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z693 u16 16),Z4408,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1440,Z5612,Z1440,Z1440⟩,⟨(R u108 Z2270 108),Z6536,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u63 Z3018 63)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3493,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1029 84),Z5105,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5807,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),Z6903,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z281,Z3707,Z281,Z281⟩,⟨Z1178,Z5261,Z1178,Z1178⟩,⟨(R u108 Z1862 108),Z6057,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2681,Z7227,Z2681,Z2681⟩⟩,⟨⟨Z504,Z4132,Z504,Z504⟩,⟨Z1343,(R (R Z5506 u60 60) u124 124),Z1343,Z1343⟩,⟨(R u109 Z2121 109),Z6284,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2870,(R Z7644 u40 40),Z2870,Z2870⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4504 u60 60) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1486 93),(R (R Z5647 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),Z6592,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3183 u61 61)⟩⟩,⟨⟨⟨Z88,Z3543,Z88,Z88⟩,⟨(R u93 Z1070 93),Z5141,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1737,(R (R Z5840 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u49 Z2530 49),(R Z6951 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z304 8),Z3756,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1203,Z5298,Z1203,Z1203⟩,⟨(R Z1946 u40 40),Z6114,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2754,(R Z7312 u40 40),Z2754,Z2754⟩⟩,⟨⟨Z551,(R (R Z4180 u60 60) u124 124),Z551,Z551⟩,⟨Z1360,Z5537,Z1360,Z1360⟩,⟨(R u108 Z2165 108),(R Z6418 u40 40),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2916 u61 61),(R Z7709 u40 40),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4563,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),(R (R Z5690 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),Z6680,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3593,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1117,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1117,Z1117⟩,⟨Z1791,Z5942,Z1791,Z1791⟩,⟨(R u49 Z2578 49),(R Z7001 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3808,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u84 Z1240 84),Z5437,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1968,Z6156,Z1968,Z1968⟩,⟨Z2780,(R Z7493 u40 40),Z2780,Z2780⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4331,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1396,Z5573,Z1396,Z1396⟩,⟨(R Z2211 u44 44),Z6472,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2970 u60 60),(R Z7774 u40 40),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u84 Z925 84),(R Z4643 u103 103),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1533 93),(R Z5726 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2364 109),Z6753,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3361⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3455,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1017 84),Z5058,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1591 93),(R (R Z5780 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z6840 u40 40),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3656,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1146,Z5229,Z1146,Z1146⟩,⟨Z1850,Z6012,Z1850,Z1850⟩,⟨(R Z2651 u20 20),Z7143,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u12 Z463 12),Z3876,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1323,(R Z5483 u103 103),Z1323,Z1323⟩,⟨Z2073,Z6252,Z2073,Z2073⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7597 u40 40),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u80 Z708 80),Z4436,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5622 u60 60) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6552,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1033 84),Z5111,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5814 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),Z6907,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z291,Z3713,Z291,Z291⟩,⟨Z1186,Z5273,Z1186,Z1186⟩,⟨(R u45 Z1873 45),Z6068,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2713 113),(R Z7240 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z509 u76 76),Z4147,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1347,(R (R Z5518 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2136,Z6362,Z2136,Z2136⟩,⟨Z2878,(R Z7662 u40 40),Z2878,Z2878⟩⟩,⟨⟨(R u80 Z759 80),(R Z4523 u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1490 93),Z5658,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),(R Z6610 u40 40),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3563,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),Z5146,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1756,(R (R Z5854 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z6971,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3761,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u8 Z1211 8),(R (R Z5304 u60 60) u124 124),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1951,Z6124,Z1951,Z1951⟩,⟨Z2764,Z7332,Z2764,Z2764⟩⟩,⟨⟨Z557,(R Z4223 u103 103),Z557,Z557⟩,⟨Z1370,(R (R Z5548 u60 60) u124 124),Z1370,Z1370⟩,⟨(R u108 Z2175 108),Z6436,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u113 Z2933 113),(R Z7733 u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4579 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1506 29),Z5696,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),Z6692,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1121,Z5176,Z1121,Z1121⟩,⟨(R Z1813 u103 103),Z5964,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2589 49),(R Z7012 u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3837,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1254,Z5443,Z1254,Z1254⟩,⟨Z1972,Z6184,Z1972,Z1972⟩,⟨Z2784,(R Z7514 u40 40),Z2784,Z2784⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4350,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1407,Z5579,Z1407,Z1407⟩,⟨(R u108 Z2217 108),Z6484,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2989,(R Z7804 u40 40),Z2989,Z2989⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4664 u60 60) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1552,Z5734,Z1552,Z1552⟩,⟨(R u45 Z2383 45),Z6766,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3403,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z967 84),(R (R Z4699 u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5744 u60 60) u124 124),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6795,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3618,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1133,Z5185,Z1133,Z1133⟩,⟨Z1821,Z5984,Z1821,Z1821⟩,⟨(R u113 Z2604 113),(R Z7045 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3850,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1287 93),Z5457,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1989,Z6196,Z1989,Z1989⟩,⟨(R u63 Z2796 63),(R Z7531 u40 40),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4364,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1412,Z5593,Z1412,Z1412⟩,⟨(R u108 Z2222 108),(R Z6504 u40 40),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z2995 u124 124),Z7844,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3463,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1022 84),Z5069,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1627 u16 16),(R Z5791 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2499 49),(R Z6859 u40 40),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3677,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1154,(R (R Z5244 u60 60) u124 124),Z1154,Z1154⟩,⟨(R u108 Z1855 108),Z6030,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u84 Z2661 84),(R Z7150 u40 40),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u12 Z475 12),Z3883,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1331,(R (R Z5491 u60 60) u124 124),Z1331,Z1331⟩,⟨(R Z2082 u72 72),(R Z6262 u40 40),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u64 Z2849 64),(R Z7610 u40 40),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z722,(R (R Z4459 u60 60) u124 124),Z722,Z722⟩,⟨(R u29 Z1473 29),Z5633,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),(R Z6569 u40 40),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3528,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1038 84),(R (R Z5124 u60 60) u124 124),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1723,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1723,Z1723⟩,⟨(R u113 Z2521 113),Z6920,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3724,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1194,(R (R Z5282 u60 60) u124 124),Z1194,Z1194⟩,⟨(R u109 Z1906 109),Z6088,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,(R Z7266 u40 40),Z2731,Z2731⟩⟩,⟨⟨(R u12 Z518 12),Z4156,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1353,(R Z5524 u103 103),Z1353,Z1353⟩,⟨Z2156,Z6384,Z2156,Z2156⟩,⟨(R Z2888 u128 128),(R Z7689 u40 40),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4542 u60 60) u124 124),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1495 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),(R Z6622 u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3574,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1102,Z5159,Z1102,Z1102⟩,⟨Z1763,(R (R Z5866 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u113 Z2555 113),Z6982,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3774,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u84 Z1228 84),Z5424,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1960,Z6134,Z1960,Z1960⟩,⟨Z2772,(R Z7354 u40 40),Z2772,Z2772⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4244 u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1388,(R Z5560 u103 103),Z1388,Z1388⟩,⟨Z2187,Z6454,Z2187,Z2187⟩,⟨Z2952,(R Z7745 u40 40),Z2952,Z2952⟩⟩,⟨⟨(R Z907 u20 20),Z4602,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1526,(R (R Z5705 u60 60) u124 124),Z1526,Z1526⟩,⟨(R u109 Z2357 109),Z6718,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3433,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z971 84),(R (R Z4710 u60 60) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u29 Z1567 29),(R (R Z5750 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6809,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z194,Z3639,Z194,Z194⟩,⟨Z1139,Z5210,Z1139,Z1139⟩,⟨(R (R Z1840 u40 40) u44 44),Z5992,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2614 113),(R Z7060 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3857,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1304,Z5462,Z1304,Z1304⟩,⟨(R Z1999 u40 40),Z6212,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2817,(R Z7543 u40 40),Z2817,Z2817⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4402,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u12 Z1419 12),Z5604,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2235,Z6524,Z2235,Z2235⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1026 84),Z5096,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u80 Z1646 80),(R (R Z5799 u60 60) u124 124),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2508 113),Z6879,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3683,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1169,Z5254,Z1169,Z1169⟩,⟨(R u108 Z1859 108),Z6048,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u84 Z2670 84),(R Z7207 u40 40),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z492,Z4122,Z492,Z492⟩,⟨Z1337,(R (R Z5500 u60 60) u124 124),Z1337,Z1337⟩,⟨(R u109 Z2110 109),Z6276,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2858 64),Z7637,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4476,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5643,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2306 45),Z6584,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u64 Z3169 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3536,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,Z5133,Z1042,Z1042⟩,⟨Z1734,(R (R (R Z5832 u60 60) u103 103) u124 124),Z1734,Z1734⟩,⟨(R u49 Z2525 49),Z6926,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z300,Z3738,Z300,Z300⟩,⟨Z1198,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1198,Z1198⟩,⟨Z1931,Z6104,Z1931,Z1931⟩,⟨Z2748,(R Z7270 u40 40),Z2748,Z2748⟩⟩,⟨⟨Z528,Z4174,Z528,Z528⟩,⟨Z1357,(R Z5534 u103 103),Z1357,Z1357⟩,⟨(R Z2160 u44 44),Z6412,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2892 u128 128),(R Z7706 u40 40),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4547,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1499 93),(R Z5681 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,Z6664,Z2329,Z2329⟩,(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3585,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1112,(R Z5166 u103 103),Z1112,Z1112⟩,⟨Z1783,Z5902,Z1783,Z1783⟩,⟨Z2575,Z6987,Z2575,Z2575⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3797,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u84 Z1234 84),(R (R Z5428 u60 60) u124 124),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1965,Z6146,Z1965,Z1965⟩,⟨Z2776,(R Z7375 u40 40),Z2776,Z2776⟩⟩,⟨⟨(R u12 Z568 12),Z4320,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1393,Z5567,Z1393,Z1393⟩,⟨Z2205,(R Z6462 u40 40),Z2205,Z2205⟩,⟨Z2966,(R Z7771 u40 40),Z2966,Z2966⟩⟩,⟨⟨(R u84 Z922 84),Z4616,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1530 93),Z5719,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2361 109),Z6725,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3451,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z981,(R (R Z4722 u60 60) u124 124),Z981,Z981⟩,⟨(R u93 Z1581 93),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z6829,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z221 65),Z3649,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1143,(R (R Z5219 u60 60) u124 124),Z1143,Z1143⟩,⟨(R u108 Z1846 108),(R Z6000 u40 40),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2626,(R Z7120 u40 40),Z2626,Z2626⟩⟩,⟨⟨Z455,Z3873,Z455,Z455⟩,⟨Z1316,Z5476,Z1316,Z1316⟩,⟨Z2067,Z6228,Z2067,Z2067⟩,⟨(R Z2836 u103 103),(R Z7570 u40 40),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4410 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u84 Z1441 84),(R (R Z5614 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u108 Z2273 108),(R Z6538 u40 40),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R Z3023 u60 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1030 84),Z5106,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5808 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),Z6904,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z282,Z3708,Z282,Z282⟩,⟨Z1180,Z5262,Z1180,Z1180⟩,⟨(R u108 Z1864 108),Z6060,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2682 49),(R Z7230 u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z506 u76 76),Z4134,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1344,Z5512,Z1344,Z1344⟩,⟨(R u109 Z2122 109),Z6288,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2872,(R Z7652 u40 40),Z2872,Z2872⟩⟩,⟨⟨(R u80 Z756 80),Z4515,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1487 93),Z5648,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z6596,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3202⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3545,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),Z5142,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1749,(R (R Z5844 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u49 Z2531 49),Z6956,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z307 8),Z3758,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u8 Z1204 8),Z5299,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z1947 u40 40),Z6118,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2756,Z7320,Z2756,Z2756⟩⟩,⟨⟨Z554,Z4182,Z554,Z554⟩,⟨Z1362,(R (R Z5539 u60 60) u124 124),Z1362,Z1362⟩,⟨(R u108 Z2166 108),(R Z6420 u40 40),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2921 113),(R Z7710 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4568,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1503 29),Z5693,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),Z6681,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3594,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1118,Z5173,Z1118,Z1118⟩,⟨Z1799,Z5954,Z1799,Z1799⟩,⟨(R u49 Z2579 49),Z7003,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3811,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1242,Z5438,Z1242,Z1242⟩,⟨Z1969,Z6160,Z1969,Z1969⟩,⟨Z2781,Z7501,Z2781,Z2781⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4334,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1400,(R (R Z5574 u60 60) u124 124),Z1400,Z1400⟩,⟨(R Z2212 u44 44),Z6476,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2978,Z7785,Z2978,Z2978⟩⟩,⟨⟨Z927,Z4658,Z927,Z927⟩,⟨(R u93 Z1534 93),(R Z5728 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2365 109),Z6755,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3456,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1018 84),Z5061,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1593 93),Z5781,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2476 80),(R Z6848 u40 40),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u65 Z233 65),Z3671,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1147,Z5230,Z1147,Z1147⟩,⟨Z1851,Z6016,Z1851,Z1851⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7146 u40 40),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u12 Z471 12),Z3877,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1327,(R Z5484 u103 103),Z1327,Z1327⟩,⟨(R (R Z2078 u72 72) u103 103),Z6254,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2840,Z7603,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z709 80),Z4442,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1468 29),Z5623,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z6554,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3503,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1034 84),(R (R Z5112 u60 60) u124 124),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5819 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6909 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z292,Z3715,Z292,Z292⟩,⟨Z1187,(R (R Z5274 u60 60) u124 124),Z1187,Z1187⟩,⟨(R u45 Z1879 45),(R Z6070 u40 40),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2714 113),Z7245,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z511 u76 76),Z4148,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1348,Z5519,Z1348,Z1348⟩,⟨Z2144,Z6366,Z2144,Z2144⟩,⟨Z2879,(R Z7663 u40 40),Z2879,Z2879⟩⟩,⟨⟨Z776,Z4527,Z776,Z776⟩,⟨(R u93 Z1491 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),(R Z6612 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3564,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1091,Z5148,Z1091,Z1091⟩,⟨Z1759,(R (R Z5857 u60 60) u124 124),Z1759,Z1759⟩,⟨(R u113 Z2551 113),(R Z6974 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z320,Z3762,Z320,Z320⟩,⟨(R u8 Z1215 8),Z5305,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1953,Z6126,Z1953,Z1953⟩,⟨Z2768,(R Z7335 u40 40),Z2768,Z2768⟩⟩,⟨⟨Z558,Z4227,Z558,Z558⟩,⟨Z1374,Z5549,Z1374,Z1374⟩,⟨(R u108 Z2176 108),Z6440,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2934 113),Z7735,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z883,(R (R Z4580 u60 60) u124 124),Z883,Z883⟩,⟨(R u29 Z1507 29),Z5698,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),Z6696,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3318⟩⟩,⟨⟨⟨Z139,Z3614,Z139,Z139⟩,⟨Z1124,Z5179,Z1124,Z1124⟩,⟨(R Z1814 u103 103),Z5968,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2590 49),(R Z7013 u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3843,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u29 Z1255 29),Z5445,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1973,Z6186,Z1973,Z1973⟩,⟨Z2785,Z7517,Z2785,Z2785⟩⟩,⟨⟨Z618,(R (R Z4358 u60 60) u124 124),Z618,Z618⟩,⟨Z1408,(R (R Z5581 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u108 Z2218 108),Z6488,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2990,(R Z7805 u40 40),Z2990,Z2990⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4682 u60 60) u124 124),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1553,(R (R Z5735 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u45 Z2384 45),Z6768,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3410,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z968 84),(R (R Z4700 u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1564 29),Z5745,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2395 45),Z6796,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3620,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1134,(R (R Z5187 u60 60) u124 124),Z1134,Z1134⟩,⟨Z1822,Z5986,Z1822,Z1822⟩,⟨(R u113 Z2605 113),Z7049,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z429,Z3854,Z429,Z429⟩,⟨(R u93 Z1292 93),Z5458,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1994,Z6200,Z1994,Z1994⟩,⟨Z2797,(R Z7540 u40 40),Z2797,Z2797⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4380,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1413,(R (R Z5595 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u108 Z2223 108),Z6512,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2996 u124 124),Z7846,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3464,Z35,Z35⟩,⟨(R u84 Z1023 84),(R (R Z5070 u60 60) u124 124),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u80 Z1638 80),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2505 49),(R Z6860 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3679,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1155,Z5247,Z1155,Z1155⟩,⟨Z1856,Z6034,Z1856,Z1856⟩,⟨(R u84 Z2664 84),Z7165,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z478,Z3884,Z478,Z478⟩,⟨Z1333,Z5492,Z1333,Z1333⟩,⟨Z2083,(R Z6264 u40 40),Z2083,Z2083⟩,⟨(R u64 Z2851 64),Z7625,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z724,(R (R Z4460 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1474 29),(R (R Z5635 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),(R Z6570 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1039 84),Z5125,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1726,(R Z5828 u103 103),Z1726,Z1726⟩,⟨Z2522,Z6921,Z2522,Z2522⟩⟩,⟨⟨(R Z297 u72 72),Z3733,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1195,(R Z5286 u103 103),Z1195,Z1195⟩,⟨(R Z1920 u103 103),Z6092,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2734,(R Z7267 u40 40),Z2734,Z2734⟩⟩,⟨⟨(R u12 Z519 12),Z4162,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1354,Z5526,Z1354,Z1354⟩,⟨(R Z2157 u44 44),Z6402,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2889,Z7695,Z2889,Z2889⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4543 u60 60) u124 124),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1496 93),Z5674,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),(R Z6624 u40 40),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1107,Z5160,Z1107,Z1107⟩,⟨Z1765,(R (R Z5869 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2556 113),Z6983,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3793,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1229,Z5425,Z1229,Z1229⟩,⟨Z1961,Z6136,Z1961,Z1961⟩,⟨Z2773,(R Z7362 u40 40),Z2773,Z2773⟩⟩,⟨⟨(R Z563 u76 76),Z4246,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1389,(R Z5561 u103 103),Z1389,Z1389⟩,⟨Z2189,Z6456,Z2189,Z2189⟩,⟨Z2953,(R Z7746 u40 40),Z2953,Z2953⟩⟩,⟨⟨Z908,(R (R Z4610 u60 60) u124 124),Z908,Z908⟩,⟨(R u93 Z1527 93),Z5711,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2358 109),Z6720,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3434,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z972 84),(R (R Z4711 u60 60) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5757,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2409 109),(R Z6810 u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3641,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1140,Z5213,Z1140,Z1140⟩,⟨(R (R Z1843 u40 40) u44 44),Z5994,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2615 113),(R Z7087 u40 40),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3861,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,(R (R Z5470 u60 60) u124 124),Z1307,Z1307⟩,⟨(R Z2000 u40 40),Z6216,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2820,(R Z7544 u40 40),Z2820,Z2820⟩⟩,⟨⟨Z671,Z4403,Z671,Z671⟩,⟨(R u12 Z1425 12),(R (R Z5605 u60 60) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2241,Z6528,Z2241,Z2241⟩,(R u63 Z3011 63)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1027 84),(R (R Z5099 u60 60) u124 124),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u80 Z1649 80),Z5803,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2509 113),(R Z6893 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3684,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1170,(R (R Z5255 u60 60) u124 124),Z1170,Z1170⟩,⟨Z1860,Z6052,Z1860,Z1860⟩,⟨(R u84 Z2673 84),Z7212,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z502,Z4123,Z502,Z502⟩,⟨Z1341,Z5501,Z1341,Z1341⟩,⟨(R u109 Z2115 109),Z6280,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2867,Z7638,Z2867,Z2867⟩⟩,⟨⟨(R Z748 u16 16),Z4494,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2308 45),Z6586,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u64 Z3170 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3540,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1735,(R Z5833 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2526 49),Z6946,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3739,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1199,Z5294,Z1199,Z1199⟩,⟨Z1943,Z6106,Z1943,Z1943⟩,⟨Z2749,Z7285,Z2749,Z2749⟩⟩,⟨⟨Z531,(R (R Z4178 u60 60) u124 124),Z531,Z531⟩,⟨Z1358,Z5535,Z1358,Z1358⟩,⟨(R Z2162 u44 44),Z6414,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2893,(R Z7707 u40 40),Z2893,Z2893⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4548,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1500,(R Z5682 u103 103),Z1500,Z1500⟩,⟨(R u45 Z2330 45),Z6668,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,(R Z5167 u103 103),Z1114,Z1114⟩,⟨Z1788,Z5910,Z1788,Z1788⟩,⟨(R u49 Z2576 49),Z6990,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3799,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1236,Z5432,Z1236,Z1236⟩,⟨Z1966,Z6148,Z1966,Z1966⟩,⟨Z2778,Z7390,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z573 12),Z4326,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1394,Z5568,Z1394,Z1394⟩,⟨Z2209,(R Z6464 u40 40),Z2209,Z2209⟩,⟨(R Z2967 u60 60),(R Z7772 u40 40),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u84 Z923 84),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1531 93),Z5721,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2362 109),Z6729,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3452,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,(R (R Z4723 u60 60) u124 124),Z988,Z988⟩,⟨(R u93 Z1582 93),Z5770,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R Z6831 u40 40),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩⟩,⟨⟨(R u65 Z226 65),Z3651,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1144,Z5224,Z1144,Z1144⟩,⟨Z1848,Z6006,Z1848,Z1848⟩,⟨Z2628,(R Z7129 u40 40),Z2628,Z2628⟩⟩,⟨⟨Z459,Z3874,Z459,Z459⟩,⟨Z1321,(R (R Z5478 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2068,Z6244,Z2068,Z2068⟩,⟨(R (R Z2837 u103 103) u127 127),Z7576,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4412 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u84 Z1444 84),Z5618,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u108 Z2279 108),(R Z6540 u40 40),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3041⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1031 84),(R Z5107 u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5809,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),Z6905,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z283,Z3710,Z283,Z283⟩,⟨Z1181,Z5263,Z1181,Z1181⟩,⟨Z1867,Z6062,Z1867,Z1867⟩,⟨(R Z2705 u61 61),Z7233,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R Z507 u76 76),Z4138,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1345,Z5516,Z1345,Z1345⟩,⟨(R u109 Z2128 109),Z6354,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2873,Z7658,Z2873,Z2873⟩⟩,⟨⟨(R u80 Z757 80),Z4519,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1488 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),(R Z6606 u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3546,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),Z5144,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1751,(R (R Z5847 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u49 Z2532 49),Z6960,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3759,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1205,(R (R Z5300 u60 60) u124 124),Z1205,Z1205⟩,⟨(R Z1948 u40 40),Z6120,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2762,Z7323,Z2762,Z2762⟩⟩,⟨⟨Z555,Z4184,Z555,Z555⟩,⟨Z1368,(R Z5543 u103 103),Z1368,Z1368⟩,⟨Z2172,Z6428,Z2172,Z2172⟩,⟨(R u113 Z2927 113),Z7721,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4577 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1504 29),Z5694,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),Z6682,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3595,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1119,Z5174,Z1119,Z1119⟩,⟨Z1801,Z5956,Z1801,Z1801⟩,⟨(R u49 Z2587 49),(R Z7010 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3823,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u84 Z1245 84),(R (R Z5440 u60 60) u124 124),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1970,Z6164,Z1970,Z1970⟩,⟨Z2782,(R Z7504 u40 40),Z2782,Z2782⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4336,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1403,Z5577,Z1403,Z1403⟩,⟨(R Z2213 u44 44),Z6478,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2979,Z7789,Z2979,Z2979⟩⟩,⟨⟨Z934,(R (R Z4662 u60 60) u124 124),Z934,Z934⟩,⟨(R u93 Z1535 93),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2381,(R Z6756 u40 40),Z2381,Z2381⟩,Z3368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3458,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1019 84),Z5064,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1604 u127 127),(R (R Z5783 u60 60) u124 124),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6852,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩⟩,⟨⟨(R u65 Z239 65),Z3672,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1148,Z5231,Z1148,Z1148⟩,⟨(R u108 Z1852 108),Z6018,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z7147 u40 40),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u12 Z472 12),Z3879,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1328,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1328,Z1328⟩,⟨(R (R Z2079 u72 72) u103 103),Z6256,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2841,(R Z7606 u40 40),Z2841,Z2841⟩⟩,⟨⟨(R u80 Z711 80),Z4450,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1469 29),(R Z5627 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z6556,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1035 84),Z5116,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),Z6911,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z293,Z3716,Z293,Z293⟩,⟨Z1190,Z5279,Z1190,Z1190⟩,⟨(R u45 Z1880 45),(R Z6072 u40 40),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2719 113),(R Z7249 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z512,Z4151,Z512,Z512⟩,⟨Z1349,Z5521,Z1349,Z1349⟩,⟨Z2145,(R Z6369 u40 40),Z2145,Z2145⟩,⟨Z2882,(R Z7664 u40 40),Z2882,Z2882⟩⟩,⟨⟨(R u80 Z806 80),Z4534,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1492 93),Z5661,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),(R Z6614 u40 40),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3566,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,Z5153,Z1095,Z1095⟩,⟨Z1760,(R (R Z5860 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u113 Z2552 113),Z6976,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z326,Z3763,Z326,Z326⟩,⟨(R u8 Z1217 8),(R (R Z5307 u60 60) u124 124),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1954,Z6128,Z1954,Z1954⟩,⟨Z2769,Z7341,Z2769,Z2769⟩⟩,⟨⟨(R Z559 u76 76),Z4238,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1380,(R Z5551 u103 103),Z1380,Z1380⟩,⟨(R u108 Z2177 108),Z6444,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u113 Z2939 113),(R Z7742 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z904 u20 20),Z4583,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1508 29),(R (R Z5699 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),Z6704,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3319⟩⟩,⟨⟨⟨Z141,Z3615,Z141,Z141⟩,⟨Z1125,(R (R Z5180 u60 60) u124 124),Z1125,Z1125⟩,⟨Z1815,Z5974,Z1815,Z1815⟩,⟨(R u49 Z2591 49),(R Z7014 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3847,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u29 Z1267 29),Z5449,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1974,Z6188,Z1974,Z1974⟩,⟨Z2786,Z7518,Z2786,Z2786⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4359 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1409,Z5582,Z1409,Z1409⟩,⟨(R u108 Z2219 108),Z6494,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2991,(R Z7806 u40 40),Z2991,Z2991⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4683 u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1554 29),Z5736,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6770,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3395⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37588 ok37588)
