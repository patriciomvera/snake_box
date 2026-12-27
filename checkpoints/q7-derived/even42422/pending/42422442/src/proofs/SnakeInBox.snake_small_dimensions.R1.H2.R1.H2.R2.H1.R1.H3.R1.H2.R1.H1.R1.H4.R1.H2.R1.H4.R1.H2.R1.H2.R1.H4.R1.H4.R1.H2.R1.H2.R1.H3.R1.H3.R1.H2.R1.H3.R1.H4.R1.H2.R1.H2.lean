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
private def s25899 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12215148598) (lf 57349) (lf 57349)) (node (lf 12416491657) (lf 13422411848) (lf 12416491657) (lf 12416491657)) (node (lf 1035945575395639430) (lf 6789194527430081380360) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 62129856700463)) (node (node (lf 598025) (lf 109961632350236) (lf 598025) (lf 598025)) (node (lf 7010555477762724118670) (lf 1130538755527983112) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7718232147) (lf 8560172032700990390284) (lf 7718232147) (lf 7718232147)) (lf 7986896983)) (node (node (lf 7748434236364146507923) (lf 7084369473998944649260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 1130504671606538262) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369933) (lf 8560181044298291658772) (lf 8389369933) (lf 8389369933)) (lf 3309861)) (node (node (lf 10551960965571011592206) (lf 9298023803242437673012) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980123837) (lf 1062958374113345606) (lf 16980123837) (lf 16980123837)) (node (lf 7047274567) (lf 8560172056890246201400) (lf 7047274567) (lf 7047274567)) (lf 3309941))) (node (node (node (lf 1335443) (lf 13423108168) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 14227767374) (lf 11611234443) (lf 11611234443)) (node (lf 13490512009) (lf 9076861008551869251592) (lf 13490512009) (lf 13490512009)) (lf 7584194665)) (node (node (lf 5167620109) (lf 138548935098396) (lf 5167620109) (lf 5167620109)) (node (lf 132503030849709) (lf 1130512367516958732) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916693) (lf 9076473702282449567758) (lf 14295916693) (lf 14295916693)) (lf 14020088509751603462204)) (node (node (lf 7822230220957683957892) (lf 1008900880974069804) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076626847213796245654) (lf 1130500274633703462) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6375989279) (lf 9076626829067826954262) (lf 6375989279) (lf 6375989279)) (lf 3424567)) (node (node (lf 15033958558) (lf 9298239976024551850036) (lf 15033958558) (lf 15033958558)) (node (lf 516143) (lf 1130538762373087342) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 9076861061328427384936) (lf 15503777959) (lf 15503777959)) (lf 878296495806578716))) (node (node (node (lf 13221568645) (lf 14362894422) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307651596) (lf 138554572243056) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551661581) (lf 8559955859918876213260) (lf 59928551661581) (lf 59928551661581)) (lf 132507124957360)) (node (node (lf 3154239499) (lf 900806792127774750) (lf 3154239499) (lf 3154239499)) (node (lf 16308920467) (lf 792718756098211854) (lf 16308920467) (lf 16308920467)) (node (lf 14430036119) (lf 8560081961807954444302) (lf 14430036119) (lf 14430036119)) (lf 8389402689)) (node (node (lf 963870386419851410) (lf 7822284274044454305838) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 417835) (lf 1130511270421233712) (lf 417835) (lf 417835)) (node (lf 1892547) (lf 6789194542823244169252) (lf 1892547) (lf 1892547)) (lf 3342661)) (node (node (lf 15369412773) (lf 12214452278) (lf 15369412773) (lf 15369412773)) (node (lf 12953559217) (lf 6493893499862860808200) (lf 12953559217) (lf 12953559217)) (lf 7449976939) (lf 783720904101576748))) (node (node (node (lf 2617434119) (lf 8855220867485170778140) (lf 2617434119) (lf 2617434119)) (node (lf 8707709976289488437388) (lf 1130500272620437512) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 7305649320498383061004) (lf 7449731143) (lf 7449731143)) (lf 13724936101522781798452)) (node (node (lf 3288457225) (lf 123155906297886) (lf 3288457225) (lf 3288457225)) (node (lf 103916265447589) (lf 1130494775867523092) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827037) (lf 9076897040647423164430) (lf 1827037) (lf 1827037)) (lf 3522841)) (node (node (lf 1286299) (lf 8855392014166615818286) (lf 1286299) (lf 1286299)) (node (lf 2056347) (lf 1062950677531951160) (lf 2056347) (lf 2056347)) (node (lf 7852564549) (lf 8707755005684329529380) (lf 7852564549) (lf 7852564549)) (lf 3318163)) (node (node (lf 127005875364007) (lf 954868679756595264) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377247941) (lf 6789077433839769534472) (lf 125908377247941) (lf 125908377247941)) (lf 130307900154029) (lf 1080959579020197934)))) (node (node (node (node (lf 1106053) (lf 107215269249088) (lf 1106053) (lf 1106053)) (node (lf 15637881009) (lf 131954818023496) (lf 15637881009) (lf 15637881009)) (node (lf 40136939708425) (lf 7231952413996934955016) (lf 40136939708425) (lf 40136939708425)) (lf 132507192058031)) (node (node (lf 1138699) (lf 112160655638556) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715618958) (lf 738675560435449868) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16309215443) (lf 9076861010750892507148) (lf 16309215443) (lf 16309215443)) (lf 135805928259798)) (node (node (lf 5704425477) (lf 864785691690139692) (lf 5704425477) (lf 5704425477)) (node (lf 65424633159703) (lf 1062934734277804054) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980386013) (lf 6493992586751244533782) (lf 16980386013) (lf 16980386013)) (lf 3260711)) (node (node (lf 12819095703) (lf 7822338320538517733428) (lf 12819095703) (lf 12819095703)) (node (lf 12684992669) (lf 1130537660177088582) (lf 12684992669) (lf 12684992669)) (node (lf 7986798663) (lf 9076689898154307928120) (lf 7986798663) (lf 7986798663)) (lf 3449251))) (node (node (node (lf 872488965) (lf 954875282128011340) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 16107044942) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638012041) (lf 6493893502061884063756) (lf 15638012041) (lf 15638012041)) (lf 7584194609)) (node (node (lf 112710479093899) (lf 8264925058224903012382) (lf 112710479093899) (lf 112710479093899)) (node (lf 12953460909) (lf 1130533258238197772) (lf 12953460909) (lf 12953460909)) (node (lf 14295802005) (lf 7231862345302922264590) (lf 14295802005) (lf 14295802005)) (lf 1139548161054572732)) (node (node (lf 5838725143) (lf 8855446056262632734764) (lf 5838725143) (lf 5838725143)) (node (lf 35737953558581) (lf 1130512369261789222) (lf 35737953558581) (lf 35737953558581)) (node (lf 14967038111) (lf 8560181045397803286550) (lf 14967038111) (lf 14967038111)) (lf 3440955)) (node (node (lf 1351843) (lf 9298023804341949300790) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 5534653800828964536328) (lf 12953575583) (lf 12953575583)) (lf 13282160193960349040712) (lf 954852741669879836))) (node (node (node (lf 11074183301) (lf 16107462768) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125901) (lf 698134917183275016) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629957) (lf 6051207673089068548108) (lf 130306960629957) (lf 130306960629957)) (lf 13651122103080490516530)) (node (node (lf 43433863667727) (lf 8265060166213724373022) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339638464533) (lf 882790748645785614) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101255893) (lf 7305739393590442262542) (lf 15101255893) (lf 15101255893)) (lf 3293443)) (node (node (lf 1543675913) (lf 900815588220796974) (lf 1543675913) (lf 1543675913)) (node (lf 1548459) (lf 1130531061630828592) (lf 1548459) (lf 1548459)) (node (lf 1925283) (lf 8707655926492527198244) (lf 1925283) (lf 1925283)) (lf 3342663)) (node (node (lf 1368103) (lf 117659958689846) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 8559928836122088685576) (lf 581699) (lf 581699)) (lf 16040943819) (lf 918841537910636588))) (node (node (node (lf 10134560903) (lf 8264952078723155656732) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060967) (lf 1130511267736879112) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028197523471) (lf 7231871351402665394188) (lf 61028197523471) (lf 61028197523471)) (lf 139104664576181)) (node (node (lf 106505) (lf 7527055302971760164908) (lf 106505) (lf 106505)) (node (lf 134702591025317) (lf 882790749048438804) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056415) (lf 6125057704176870785044) (lf 2056415) (lf 2056415)) (lf 3473693)) (node (node (lf 1286173) (lf 8855446057362144362542) (lf 1286173) (lf 1286173)) (node (lf 4362575917) (lf 1130538758749208632) (lf 4362575917) (lf 4362575917)) (node (lf 16443580645) (lf 9076689888258703278118) (lf 16443580645) (lf 16443580645)) (lf 3178857)) (node (node (lf 12416508069) (lf 117660629778496) (lf 12416508069) (lf 12416508069)) (node (lf 8412670170696942895236) (lf 8707538817509052563464) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139104396091597) (lf 1135002774548742190)))) (node (node (node (node (lf 1597573) (lf 12886237248) (lf 1597573) (lf 1597573)) (node (lf 1044936280432230564) (lf 8265096220299510841420) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7047028805) (lf 9076626821371245559816) (lf 7047028805) (lf 7047028805)) (lf 131957436268718)) (node (node (lf 13624254603) (lf 8265096193911231774748) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 792718755963994124) (lf 62125695688749) (lf 62125695688749)) (node (lf 1744981) (lf 8559955861018387841038) (lf 1744981) (lf 1744981)) (lf 135805122822326)) (node (node (lf 117108525670547) (lf 105564659515436) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 1130538756467507222) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803997) (lf 8560027923010472411158) (lf 14832803997) (lf 14832803997)) (lf 3391789)) (node (node (lf 8191210140077751713934) (lf 12080234548) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 1130534363923857512) (lf 4362592311) (lf 4362592311)) (node (lf 16577798375) (lf 8560181070686570725444) (lf 16577798375) (lf 16577798375)) (lf 3416479))) (node (node (node (lf 2483134469) (lf 13691805772) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 131955623329876) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 9002650696090946486284) (lf 13758980235) (lf 13758980235)) (lf 925745)) (node (node (lf 112711552966797) (lf 98966650126366) (lf 112711552966797) (lf 112711552966797)) (node (lf 1080969475564880044) (lf 698139315632504846) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1761367) (lf 8781388847497343172622) (lf 1761367) (lf 1761367)) (lf 974911)) (node (node (lf 100615985488019) (lf 138550008840236) (lf 100615985488019) (lf 100615985488019)) (node (lf 1405158271937331252) (lf 1130533259983028262) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 106994141370981130044981282) (lf 9076861016248450646038) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375425)) (node (node (lf 1351717) (lf 109963377180726) (lf 1351717) (lf 1351717)) (node (lf 864796144030826654) (lf 6789032397843495747592) (lf 864796144030826654) (lf 864796144030826654)) (lf 132506789404873) (lf 1135014318951071772))) (node (node (node (lf 1105927) (lf 16913031292) (lf 1105927) (lf 1105927)) (node (lf 130304007577741) (lf 698139315229851656) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062970472097464516) (lf 7231799293808627335180) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16577880275)) (node (node (lf 86871016292486) (lf 1008893184392675358) (lf 86871016292486) (lf 86871016292486)) (node (lf 93089501971846011145191444) (lf 1044920335231418382) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15034138836) (lf 8560172033800502018062) (lf 15034138836) (lf 15034138836)) (lf 3514795)) (node (node (lf 1261038683465875464) (lf 8265060175009817395246) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1564843) (lf 1130534360165761072) (lf 1564843) (lf 1564843)) (node (lf 1876069) (lf 7231952429390097743908) (lf 1876069) (lf 1876069)) (lf 3359063)) (node (node (lf 10847144912192639614982) (lf 131953610063926) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728707) (lf 6051198663690790535176) (lf 1728707) (lf 1728707)) (lf 68726792478797) (lf 11544059948))) (node (node (node (lf 11208351879) (lf 7896026204447548293148) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169894) (lf 1130531058946473992) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 925775) (lf 7305703363693911605260) (lf 925775) (lf 925775)) (lf 139104664330421)) (node (node (lf 1204243) (lf 8264925065921484406828) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 1130533258775068692) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728667) (lf 8560027921910960783380) (lf 1728667) (lf 1728667)) (lf 3408159)) (node (node (lf 10478164998020038606860) (lf 9298239972726016966702) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094074909) (lf 1062957274601717828) (lf 4094074909) (lf 4094074909)) (node (lf 15906676933) (lf 8560118009296671146032) (lf 15906676933) (lf 15906676933)) (lf 3309929)) (node (node (lf 11879637129) (lf 131954281152576) (lf 11879637129) (lf 11879637129)) (node (lf 98531217785703672605851654) (lf 6125057697579801018376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 139104127393965) (lf 1080962877555081268)))) (node (node (node (node (lf 1597575) (lf 918844288233209928) (lf 1597575) (lf 1597575)) (node (lf 1044936280432214152) (lf 123158993305676) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 13490512069) (lf 8560181037701221892104) (lf 13490512069) (lf 13490512069)) (lf 62129856946281)) (node (node (lf 7453250302387237781643) (lf 8855446047466539712540) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703085) (lf 1130504670935449612) (lf 7583703085) (lf 7583703085)) (node (lf 12544200348022960848916) (lf 6789077437138304417806) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2056427)) (node (node (lf 810733704834072708) (lf 7822338316140471222316) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968320663) (lf 1130512369127571492) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 6789194535126662774806) (lf 1826911) (lf 1826911)) (lf 3457327)) (node (node (lf 15101075613) (lf 9298113875234985246772) (lf 15101075613) (lf 15101075613)) (node (lf 4228309039) (lf 1130534364192292972) (lf 4228309039) (lf 4228309039)) (node (lf 16040911047) (lf 9076861041537218084932) (lf 16040911047) (lf 16040911047)) (lf 3383707))) (node (node (node (lf 4630814725) (lf 1080980469741125716) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 138552827412566) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 6493920523659648335884) (lf 42336231399437) (lf 42336231399437)) (lf 132507124990184)) (node (node (lf 918828892453707914) (lf 8264961087021922041886) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12148170899) (lf 738668406630473742) (lf 12148170899) (lf 12148170899)) (node (lf 14430134423) (lf 8560036925811680657422) (lf 14430134423) (lf 14430134423)) (lf 1024065)) (node (node (lf 118208171532423) (lf 819750794927980590) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526453) (lf 1130538757541249062) (lf 12953526453) (lf 12953526453)) (node (lf 1876163) (lf 6789149506826970382372) (lf 1876163) (lf 1876163)) (lf 3547567)) (node (node (lf 12148121765) (lf 112162400469046) (lf 12148121765) (lf 12148121765)) (node (lf 11806208975238779568176) (lf 9002641686692668473352) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16175145189) (lf 1080953531370700830))) (node (node (node (lf 4764803079) (lf 94568469331996) (lf 4764803079) (lf 4764803079)) (node (lf 8707709976289488486564) (lf 738675560167014408) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 6125057699778824273932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007157)) (node (node (lf 783713206178758790) (lf 8265105202209998159902) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740181) (lf 1130534357884059662) (lf 101716973740181) (lf 101716973740181)) (node (lf 778333) (lf 9003056021156922195982) (lf 778333) (lf 778333)) (lf 3522835)) (node (node (lf 153935386148872) (lf 1080959575597367342) (lf 153935386148872) (lf 153935386148872)) (node (lf 1466523) (lf 1130538758212337712) (lf 1466523) (lf 1466523)) (node (lf 7047258149) (lf 9076626836764408348708) (lf 7047258149) (lf 7047258149)) (lf 3391835)) (node (node (lf 12282290311) (lf 918839882334961728) (lf 12282290311) (lf 12282290311)) (node (lf 97926681115941660810297348) (lf 7305577260705321746440) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 139104396091627) (lf 900827139535339566))) (node (node (node (lf 13356032135) (lf 7822284264148849655836) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971407) (lf 1130534357481406472) (lf 131403384971407) (lf 131403384971407)) (node (lf 925769) (lf 7305739392490930634764) (lf 925769) (lf 925769)) (lf 1103514964915290292)) (node (node (lf 14161191059) (lf 7822230229749414133804) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 1130493676490096662) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810525) (lf 9002839851673342902292) (lf 1810525) (lf 1810525)) (lf 3522847)) (node (node (lf 121506572181645) (lf 7527136372163099492404) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107741) (lf 1130537660042870852) (lf 8389107741) (lf 8389107741)) (node (lf 15369543845) (lf 8707755012281399296048) (lf 15369543845) (lf 15369543845)) (lf 3482023)) (node (node (lf 15637733513) (lf 112163608428616) (lf 15637733513) (lf 15637733513)) (node (lf 1035945575462789314) (lf 6494001586253917896712) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 9298226494919463764140) (lf 878307492667850806))))) (node (node (node (node (node (lf 286725) (lf 13087719478) (lf 286725) (lf 286725)) (node (lf 15637880997) (lf 116561655005256) (lf 15637880997) (lf 15637880997)) (node (lf 1646665) (lf 7231916385199915925512) (lf 1646665) (lf 1646665)) (lf 61030076637231)) (node (node (lf 13490004103) (lf 918820091125661724) (lf 13490004103) (lf 13490004103)) (node (lf 8781505959783715651750) (lf 698136016963354636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 8560181039900245147660) (lf 14430150867) (lf 14430150867)) (lf 7986798679)) (node (node (lf 1220629) (lf 7527091331768779194412) (lf 1220629) (lf 1220629)) (node (lf 65424767508519) (lf 1130511268676403222) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241755165) (lf 9076861015148939018260) (lf 6241755165) (lf 6241755165)) (lf 3326245)) (node (node (lf 10551960982613777399830) (lf 900818886755680308) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 1130533262130511942) (lf 12685058221) (lf 12685058221)) (node (lf 7047274535) (lf 9076680890955053170744) (lf 7047274535) (lf 7047274535)) (lf 3342709))) (node (node (node (lf 1597587) (lf 13423370312) (lf 1597587) (lf 1597587)) (node (lf 15772000427) (lf 14362001486) (lf 15772000427) (lf 15772000427)) (node (lf 15638012101) (lf 9076870015751124008968) (lf 15638012101) (lf 15638012101)) (lf 7584194665)) (node (node (lf 5167751181) (lf 6420241643651337650206) (lf 5167751181) (lf 5167751181)) (node (lf 12953460911) (lf 1044920335097200652) (lf 12953460911) (lf 12953460911)) (node (lf 16443482325) (lf 6125057700878335901710) (lf 16443482325) (lf 16443482325)) (lf 139104664527037)) (node (node (lf 954862087519248516) (lf 11543363628) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653869361651826838) (lf 1130504672680280102) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778271) (lf 7305793441184017317910) (lf 778271) (lf 778271)) (lf 3277113)) (node (node (lf 15033958556) (lf 138550545711156) (lf 15033958556) (lf 15033958556)) (node (lf 516127) (lf 1130538762775740532) (lf 516127) (lf 516127)) (node (lf 9076870068535266164902) (lf 9076870070726705397868) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 810737553593761820))) (node (node (node (lf 10000375941) (lf 1080987066810892384) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307602444) (lf 137997836312584) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886871749) (lf 8781316788803793485836) (lf 130305886871749) (lf 130305886871749)) (lf 132506990739632)) (node (node (lf 3154370575) (lf 7896107270340352737310) (lf 3154370575) (lf 3154370575)) (node (lf 8929043885775664726162) (lf 1130500273023090702) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16577650839) (lf 8707655914397899292686) (lf 16577650839) (lf 16577650839)) (lf 1729450434148171840)) (node (node (lf 963870385950048390) (lf 7896071250339426730030) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11584834534455200006170) (lf 891809493645049904) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1892515) (lf 7231916400593078714404) (lf 1892515) (lf 1892515)) (lf 3162439)) (node (node (lf 15369281669) (lf 116560447045686) (lf 15369281669) (lf 15369281669)) (node (lf 12953526449) (lf 6789041405042750504968) (lf 12953526449) (lf 12953526449)) (lf 16040960235) (lf 878297596391964716))) (node (node (node (lf 4764917767) (lf 95667980976156) (lf 4764917767) (lf 4764917767)) (node (lf 1433647) (lf 828747552714588168) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 8560027917512914272268) (lf 5302181903) (lf 5302181903)) (lf 13724904574675183108148)) (node (node (lf 122889) (lf 9298167906335885885470) (lf 122889) (lf 122889)) (node (lf 103916265447573) (lf 792718756500865044) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810635) (lf 6493929535256949604372) (lf 1810635) (lf 1810635)) (lf 3375389)) (node (node (lf 1302683) (lf 116559910174766) (lf 1302683) (lf 1302683)) (node (lf 9224227824150015983770) (lf 1130533261190987832) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852564517) (lf 9002902910864219226148) (lf 7852564517) (lf 7852564517)) (lf 3514795)) (node (node (lf 127005338427527) (lf 12885540928) (lf 127005338427527) (lf 127005338427527)) (node (lf 117111747289221) (lf 7231799291609604079624) (lf 117111747289221) (lf 117111747289221)) (lf 139104396091621) (lf 1080971124630487086)))) (node (node (node (node (lf 1138821) (lf 1008911880586788928) (lf 1138821) (lf 1138821)) (node (lf 15637815433) (lf 138551887888456) (lf 15637815433) (lf 15637815433)) (node (lf 7047028807) (lf 7305739390291907379208) (lf 7047028807) (lf 7047028807)) (lf 131957436268774)) (node (node (lf 80396297311661228071944203) (lf 9298077833243826683932) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1450033) (lf 1130493675819008012) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 5534689832924518449166) (lf 14430134419) (lf 14430134419)) (lf 135805928259766)) (node (node (lf 5704687637) (lf 7822284272944942678060) (lf 5704687637) (lf 5704687637)) (node (lf 93694038668630720082395158) (lf 1130533258909286422) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101304989) (lf 6789140491931134230550) (lf 15101304989) (lf 15101304989)) (lf 3309863)) (node (node (lf 14966579351) (lf 8265060178308352278580) (lf 14966579351) (lf 14966579351)) (node (lf 16980091053) (lf 1130538759688732742) (lf 16980091053) (lf 16980091053)) (node (lf 7986798631) (lf 9076843020541638803512) (lf 7986798631) (lf 7986798631)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 1008918477656555596) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 16912449614) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 6789041407241773760524) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 925801)) (node (node (lf 95118293049477) (lf 8855220868584682405918) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174686381) (lf 1130534357749841932) (lf 16174686381) (lf 16174686381)) (node (lf 16443416725) (lf 7305649321597894688782) (lf 16443416725) (lf 16443416725)) (lf 1139548160517701820)) (node (node (lf 5838659591) (lf 123156845821996) (lf 5838659591) (lf 5838659591)) (node (lf 3825655861) (lf 1044926383417786406) (lf 3825655861) (lf 3825655861)) (node (lf 1843423) (lf 9002902903167637831702) (lf 1843423) (lf 1843423)) (lf 3473723)) (node (node (lf 1368227) (lf 900819986267308086) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 6051162634893771505672) (lf 12819292335) (lf 12819292335)) (lf 1621353597059760200) (lf 1080953531236483100))) (node (node (node (lf 13221666949) (lf 16107724912) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 1130480481410842632) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 6124994649384040972300) (lf 121509793800333) (lf 121509793800333)) (lf 16577896691)) (node (node (lf 96217938911371) (lf 8855355976573503766558) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864357) (lf 1130511268139532302) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150857) (lf 8781478919489890746382) (lf 14430150857) (lf 14430150857)) (lf 3318163)) (node (node (lf 3825393685) (lf 8855337970971087274030) (lf 3825393685) (lf 3825393685)) (node (lf 1548443) (lf 1062946279485440048) (lf 1548443) (lf 1548443)) (node (lf 1990851) (lf 8781442902787499622436) (lf 1990851) (lf 1990851)) (lf 3391829)) (node (node (lf 10846928735012479320070) (lf 9298122883533751631926) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1614019) (lf 9002650693891923230728) (lf 1614019) (lf 1614019)) (lf 16040943787) (lf 94568939372588))) (node (node (node (lf 11208302727) (lf 98966515908636) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060943) (lf 891797947497889800) (lf 61026184060943) (lf 61026184060943)) (node (lf 647245) (lf 8560036924712169029644) (lf 647245) (lf 647245)) (lf 134706483601589)) (node (node (lf 401421) (lf 783720898397323308) (lf 401421) (lf 401421)) (node (lf 134702591025301) (lf 1130511268542185492) (lf 134702591025301) (lf 134702591025301)) (node (lf 1826971) (lf 6493992585651732906004) (lf 1826971) (lf 1826971)) (lf 3490077)) (node (node (lf 10478020865789331144716) (lf 123156980039726) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575901) (lf 891820488761327684) (lf 4362575901) (lf 4362575901)) (node (lf 15638241477) (lf 9076861025044543668262) (lf 15638241477) (lf 15638241477)) (lf 3211625)) (node (node (lf 11208532105) (lf 8855446067257749012544) (lf 11208532105) (lf 11208532105)) (node (lf 8412670172895966150788) (lf 8781325793804024987656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139104396091565) (lf 1135014320159031342)))) (node (node (node (node (lf 1138823) (lf 13087801408) (lf 1138823) (lf 1138823)) (node (lf 1044931881714614408) (lf 116561923440716) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 4899512329) (lf 7305793433487435923464) (lf 4899512329) (lf 4899512329)) (lf 131957436235950)) (node (node (lf 11476787339) (lf 116558702215196) (lf 11476787339) (lf 11476787339)) (node (lf 4362477615) (lf 1130500272888872972) (lf 4362477615) (lf 4362477615)) (node (lf 46734814781461) (lf 6051207674188580175886) (lf 46734814781461) (lf 46734814781461)) (lf 1112522164304265398)) (node (node (lf 99516339626117) (lf 9298023798844391161900) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 792723704772952100) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353229) (lf 9076536757075279380502) (lf 16980353229) (lf 16980353229)) (lf 3457325)) (node (node (lf 12953313437) (lf 7896161325630509187124) (lf 12953313437) (lf 12953313437)) (node (lf 4362592303) (lf 1130537662458789992) (lf 4362592303) (lf 4362592303)) (node (lf 15638257863) (lf 9002902928456405270596) (lf 15638257863) (lf 15638257863)) (lf 3441021))) (node (node (node (lf 4630618117) (lf 1135019269370642508) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416805) (lf 138552693194836) (lf 59926672416805) (lf 59926672416805)) (node (lf 1053954476615417994) (lf 9076437672385918910476) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 132507192107241)) (node (node (lf 774704907278172292) (lf 7084369466302363254814) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466419) (lf 1130484879860072462) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 9002749776382260445198) (lf 65426780905495) (lf 65426780905495)) (lf 1720439936224313406)) (node (node (lf 118208171532435) (lf 98967723868206) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719541) (lf 1071947981182058534) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892581) (lf 9076870023447705403414) (lf 1892581) (lf 1892581)) (lf 3408193)) (node (node (lf 10773348923200854310916) (lf 918834384776822838) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581121) (lf 7231754255613330292744) (lf 1581121) (lf 1581121)) (lf 16175145191) (lf 774708756708950046))) (node (node (node (lf 1006706695) (lf 6715389547731715719196) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884133) (lf 1130484879457419272) (lf 130304812884133) (lf 130304812884133)) (node (lf 990904631520952460) (lf 7305586270103599759372) (lf 990904631520952460) (lf 990904631520952460)) (lf 16577880243)) (node (node (lf 95667109314694) (lf 10603839518) (lf 95667109314694) (lf 95667109314694)) (node (lf 93091568025198314593337380) (lf 1130531059349127182) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14363033800) (lf 9076680867865308987406) (lf 14363033800) (lf 14363033800)) (lf 3457291)) (node (node (lf 153933104447496) (lf 112161863598126) (lf 153933104447496) (lf 153933104447496)) (node (lf 1564827) (lf 1098975076504469552) (lf 1564827) (lf 1564827)) (node (lf 7315726437) (lf 7305739405685070168100) (lf 7315726437) (lf 7315726437)) (lf 3424599)) (node (node (lf 12282355879) (lf 138550679928886) (lf 12282355879) (lf 12282355879)) (node (lf 1613893) (lf 6124985639985762959368) (lf 1613893) (lf 1613893)) (lf 68726792478765) (lf 13087637548))) (node (node (node (lf 13355835527) (lf 100066027552796) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122169870) (lf 1062934733338279944) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 630857) (lf 8560081960708442816524) (lf 630857) (lf 630857)) (lf 1135041812513980628)) (node (node (lf 82814444134824463330082835) (lf 8855220876281263800364) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857885867424759972) (lf 1130534358286712852) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056395) (lf 9002749779680795328532) (lf 2056395) (lf 2056395)) (lf 3440927)) (node (node (lf 85837127663780156267462668) (lf 138550143057966) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107765) (lf 1130533261996294212) (lf 8389107765) (lf 8389107765)) (node (lf 15906676901) (lf 8707691961886615994416) (lf 15906676901) (lf 15906676901)) (lf 3342697)) (node (node (lf 15637815463) (lf 9298239982621621616704) (lf 15637815463) (lf 15637815463)) (node (lf 98531217821732469624815622) (lf 6789140484234552836104) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9298240007368016167116) (lf 12080930868)))) (node (node (node (node (lf 1204363) (lf 109962102161480) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 9298167931624653324364) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 8781541966586139164680) (lf 128106595147973) (lf 128106595147973)) (lf 7584211049)) (node (node (lf 1155085) (lf 123155772080156) (lf 1155085) (lf 1155085)) (node (lf 7583834161) (lf 882790748511567884) (lf 7583834161) (lf 7583834161)) (node (lf 12544308438262509879316) (lf 7231799294908138962958) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2072701)) (node (node (lf 954848892909928580) (lf 8265060173910305767468) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 1062939682415673380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376054863) (lf 9076590800270807924758) (lf 6376054863) (lf 6376054863)) (lf 3506479)) (node (node (lf 12886196380) (lf 117659824472116) (lf 12886196380) (lf 12886196380)) (node (lf 4228309023) (lf 1130537662727225452) (lf 4228309023) (lf 4228309023)) (node (lf 16040911015) (lf 9003056051943247773766) (lf 16040911015) (lf 16040911015)) (lf 3506559))) (node (node (node (lf 9463472261) (lf 14228414548) (lf 9463472261) (lf 9463472261)) (node (lf 90671650296583557193433100) (lf 131956428636256) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7315497029) (lf 6789068428839538032652) (lf 7315497029) (lf 7315497029)) (lf 1085498367919587504)) (node (node (lf 7527046286980775231620) (lf 8855256897381701435422) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308936883) (lf 738675560569667598) (lf 16308936883) (lf 16308936883)) (node (lf 14967038151) (lf 9076545759876487626766) (lf 14967038151) (lf 14967038151)) (lf 925793)) (node (node (lf 118209782210711) (lf 7896026214343152943150) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565532897460) (lf 828759098861748272) (lf 105565532897460) (lf 105565532897460)) (node (lf 1876131) (lf 7231871364596804927524) (lf 1876131) (lf 1876131)) (lf 3178821)) (node (node (lf 11611185285) (lf 9298077847537477845046) (lf 11611185285) (lf 11611185285)) (node (lf 12953575609) (lf 9076428662987640897544) (lf 12953575609) (lf 12953575609)) (lf 15638241481) (lf 10940039198))) (node (node (node (lf 1543626759) (lf 9297933718055750565916) (lf 1543626759) (lf 1543626759)) (node (lf 8707655931444491223180) (lf 747682759421771784) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062970472097415308) (lf 6493992581253686394892) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 68727329415221)) (node (node (lf 1006739465) (lf 8855401012569777553438) (lf 1006739465) (lf 1006739465)) (node (lf 134702591025331) (lf 1107970730014720014) (lf 134702591025331) (lf 134702591025331)) (node (lf 761931) (lf 9076842997451894620174) (lf 761931) (lf 761931)) (lf 3375385)) (node (node (lf 237595) (lf 11677581358) (lf 237595) (lf 237595)) (node (lf 2056371) (lf 1130511270958104632) (lf 2056371) (lf 2056371)) (node (lf 7852630117) (lf 7305793448880598712356) (lf 7852630117) (lf 7852630117)) (lf 3440987)) (node (node (lf 15503646887) (lf 7822338327135587500096) (lf 15503646887) (lf 15503646887)) (node (lf 97926681115943859833552900) (lf 9076464691784659927048) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 132507057873101) (lf 918829992434565166))) (node (node (node (lf 7305658333200028598407) (lf 105563585773596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015105872015) (lf 1098963530357309448) (lf 105015105872015) (lf 105015105872015)) (node (lf 925793) (lf 8560117989505461846028) (lf 925793) (lf 925793)) (lf 9298262528114529304756)) (node (node (lf 12013723795) (lf 7896017206044386557996) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 1130494776001740822) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6241820749) (lf 7305793440084505690132) (lf 6241820749) (lf 6241820749)) (lf 3178789)) (node (node (lf 8117414155484147122316) (lf 7822284277342989189172) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 1130538759554515012) (lf 12953559221) (lf 12953559221)) (node (lf 1892455) (lf 9076689893756261417008) (lf 1892455) (lf 1892455)) (lf 3424627)) (node (node (lf 12416589989) (lf 963880277192065096) (lf 12416589989) (lf 12416589989)) (node (lf 963880284776317062) (lf 6789149491433807593480) (lf 963880284776317062) (lf 963880284776317062)) (lf 1957999) (lf 900827140072210486))))) (node (node (node (node (node (lf 548871) (lf 900827140743299136) (lf 548871) (lf 548871)) (node (lf 15637717129) (lf 123158724870216) (lf 15637717129) (lf 15637717129)) (node (lf 4899528773) (lf 7305703361494888349704) (lf 4899528773) (lf 4899528773)) (lf 7449731119)) (node (node (lf 13490004101) (lf 7822338307344378200092) (lf 13490004101) (lf 13490004101)) (node (lf 8781442908838841073806) (lf 698139315498287116) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16309199059) (lf 8707754992490189996044) (lf 16309199059) (lf 16309199059)) (lf 7986667575)) (node (node (lf 3557007381) (lf 100067101294636) (lf 3557007381) (lf 3557007381)) (node (lf 65424767508503) (lf 1130512368188047382) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389369885) (lf 9076870022348193775636) (lf 8389369885) (lf 8389369885)) (lf 3162407)) (node (node (lf 10551960982613777399822) (lf 109963242962996) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058205) (lf 1071965573368102982) (lf 12685058205) (lf 12685058205)) (node (lf 7449927751) (lf 8560181064089500958776) (lf 7449927751) (lf 7449927751)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 112161125417036) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 15033172046) (lf 11745452171) (lf 11745452171)) (node (lf 13490495625) (lf 5460875833932270125068) (lf 13490495625) (lf 13490495625)) (lf 62129722695729)) (node (node (lf 42334217805837) (lf 94568603549726) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686383) (lf 1130531059214909452) (lf 16174686383) (lf 16174686383)) (node (lf 14832803989) (lf 6493992582353198022670) (lf 14832803989) (lf 14832803989)) (lf 1139548161054703836)) (node (node (lf 1237015) (lf 116559775957036) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 882796796832153638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321431) (lf 8560172038198548529174) (lf 15101321431) (lf 15101321431)) (lf 3359035)) (node (node (lf 303139) (lf 7527136373262611120182) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 5239505895649074839560) (lf 12953575607) (lf 12953575607)) (node (lf 1908841) (lf 9076897092324469669996) (lf 1908841) (lf 1908841)) (lf 918841536836894748))) (node (node (node (lf 11074117765) (lf 15033720928) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 137998641618964) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 9002677717688710758412) (lf 112713566560397) (lf 112713566560397)) (lf 1990771)) (node (node (lf 5301854223) (lf 109961766567966) (lf 5301854223) (lf 5301854223)) (node (lf 1482805) (lf 828747553117241358) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 9002803819577788989454) (lf 135804116066455) (lf 135804116066455)) (lf 3195139)) (node (node (lf 963870386419851398) (lf 8265006131814288850990) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564861) (lf 1130512369932877872) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 7305703376888051138596) (lf 1990891) (lf 1990891)) (lf 3211591)) (node (node (lf 125906229502117) (lf 8265105215404137693238) (lf 125906229502117) (lf 125906229502117)) (node (lf 869299194305118384) (lf 7231763262812585050120) (lf 869299194305118384) (lf 869299194305118384)) (lf 15906726091) (lf 810742501865848876))) (node (node (node (lf 4765048839) (lf 7084360458003596869660) (lf 4765048839) (lf 4765048839)) (node (lf 26941189349415) (lf 1130504670667014152) (lf 26941189349415) (lf 26941189349415)) (node (lf 7449731087) (lf 9002749775282748817420) (lf 7449731087) (lf 7449731087)) (lf 13724936101521842143284)) (node (node (lf 401423) (lf 131951999451166) (lf 401423) (lf 401423)) (node (lf 134702859493557) (lf 1130500273425743892) (lf 134702859493557) (lf 134702859493557)) (node (lf 2056413) (lf 7231799298206673846292) (lf 2056413) (lf 2056413)) (lf 3391773)) (node (node (lf 1269907) (lf 8855401021365870575662) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 1130534360702631992) (lf 1548349) (lf 1548349)) (node (lf 6778560549) (lf 9076861023945032040484) (lf 6778560549) (lf 6778560549)) (lf 3195235)) (node (node (lf 8486322024707295297670) (lf 116561118134336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7822338331541218279556) (lf 7305586267904576503816) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 132507057823949) (lf 11678277678)))) (node (node (node (node (lf 1204357) (lf 1080969474624847936) (lf 1204357) (lf 1204357)) (node (lf 15637880969) (lf 1008918473160114252) (lf 15637880969) (lf 15637880969)) (node (lf 4899528713) (lf 8560117987306438590472) (lf 4899528713) (lf 4899528713)) (lf 1080995317913796782)) (node (node (lf 9597722763) (lf 1008892084881047580) (lf 9597722763) (lf 9597722763)) (node (lf 35737416622125) (lf 747682759690207244) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309182611) (lf 6051198666989325418510) (lf 16309182611) (lf 16309182611)) (lf 135805928128694)) (node (node (lf 46732801187861) (lf 7896071249239915102252) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 1130534358420930582) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832804045) (lf 7231862349700968775702) (lf 14832804045) (lf 14832804045)) (lf 3326247)) (node (node (lf 12819095695) (lf 112162266251316) (lf 12819095695) (lf 12819095695)) (node (lf 16980091037) (lf 1062977065811017832) (lf 16980091037) (lf 16980091037)) (node (lf 6912794663) (lf 9003074058645175894072) (lf 6912794663) (lf 6912794663)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 1080976071694614604) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 8855446078252865290324) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302231115) (lf 7231763265011608305676) (lf 5302231115) (lf 5302231115)) (lf 7584161841)) (node (node (lf 112710479093893) (lf 95668115193886) (lf 112710479093893) (lf 112710479093893)) (node (lf 132504104607917) (lf 1130537656284774412) (lf 132504104607917) (lf 132504104607917)) (node (lf 134704470204565) (lf 8560027918612425900046) (lf 134704470204565) (lf 134704470204565)) (lf 9335178535360133824700)) (node (node (lf 5838921751) (lf 9298167914032467279916) (lf 5838921751) (lf 5838921751)) (node (lf 4362543159) (lf 1130531060959739942) (lf 4362543159) (lf 4362543159)) (node (lf 1843421) (lf 9076689879462610255894) (lf 1843421) (lf 1843421)) (lf 3506491)) (node (node (lf 1400995) (lf 7896107283534492270646) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 6124949611188743929864) (lf 12819292319) (lf 12819292319)) (lf 1621357445551800392) (lf 10940022812))) (node (node (node (lf 13221798021) (lf 1135039058432458864) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577765) (lf 698136016694919176) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 6493929530858903093260) (lf 130305886822541) (lf 130305886822541)) (lf 16443662547)) (node (node (lf 96217938911367) (lf 112160789856286) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864341) (lf 891797947900542990) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101255881) (lf 9076626824669780443150) (lf 15101255881) (lf 15101255881)) (lf 3350935)) (node (node (lf 3825393673) (lf 109962840309806) (lf 3825393673) (lf 3825393673)) (node (lf 2056381) (lf 1130533260654116912) (lf 2056381) (lf 2056381)) (node (lf 1990819) (lf 9002803831672416895012) (lf 1990819) (lf 1990819)) (lf 3424597)) (node (node (lf 10847144912193109418018) (lf 123157516910646) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1630403) (lf 9076437670186895654920) (lf 1630403) (lf 1630403)) (lf 15772246187) (lf 107213927071788))) (node (node (node (lf 13355786375) (lf 9297969746852769595420) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 1130512367248523272) (lf 61026049777679) (lf 61026049777679)) (node (lf 647241) (lf 6789194529629104635916) (lf 647241) (lf 647241)) (lf 139104664461525)) (node (node (lf 401417) (lf 7822203208151649861676) (lf 401417) (lf 401417)) (node (lf 134702859460757) (lf 1130512368053829652) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728715) (lf 6789140490831622602772) (lf 1728715) (lf 1728715)) (lf 3522845)) (node (node (lf 10478164980977407000588) (lf 9298167915131978907694) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389140541) (lf 1130512371275055172) (lf 8389140541) (lf 8389140541)) (node (lf 15638241445) (lf 7231952435987167510576) (lf 15638241445) (lf 15638241445)) (lf 3228009)) (node (node (lf 15637733541) (lf 123158187999296) (lf 15637733541) (lf 15637733541)) (node (lf 1630279) (lf 9002686722688942260232) (lf 1630279) (lf 1630279)) (lf 132507057627309) (lf 954862087988478004)))) (node (node (node (node (lf 1204359) (lf 1135012670153392192) (lf 1204359) (lf 1204359)) (node (lf 1044936279761125512) (lf 8855401037858544992332) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729259970569) (lf 8560172030501967134728) (lf 57729259970569) (lf 57729259970569)) (lf 131407344877742)) (node (node (lf 13624270987) (lf 9298113862040845713436) (lf 13624270987) (lf 13624270987)) (node (lf 7583703087) (lf 828739301008433164) (lf 7583703087) (lf 7583703087)) (node (lf 51132995510293) (lf 6124994650483552600078) (lf 51132995510293) (lf 51132995510293)) (lf 2072827)) (node (node (lf 117108525670533) (lf 109962706092076) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669463) (lf 1130500274499485732) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832738461) (lf 7305658333195195957270) (lf 14832738461) (lf 14832738461)) (lf 3506477)) (node (node (lf 15100797085) (lf 8265096207105371308084) (lf 15100797085) (lf 15100797085)) (node (lf 4362592287) (lf 1130538761970434152) (lf 4362592287) (lf 4362592287)) (node (lf 15638257831) (lf 9003056050843736145988) (lf 15638257831) (lf 15638257831)) (lf 3473789))) (node (node (node (lf 2483200005) (lf 1335374) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416781) (lf 123159664394326) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 5534689831825006821388) (lf 1679437) (lf 1679437)) (lf 132507192107185)) (node (node (lf 918820095354028164) (lf 7527091324072197799966) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3691421747) (lf 698140415144149006) (lf 3691421747) (lf 3691421747)) (node (lf 12617996332616565440534) (lf 9076536752677232869390) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 1024113)) (node (node (lf 118209782145171) (lf 7084369475098456277038) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639157) (lf 1130534359494672422) (lf 12416639157) (lf 12416639157)) (node (lf 1925349) (lf 9076897045045469675542) (lf 1925349) (lf 1925349)) (lf 3440961)) (node (node (lf 10773348927598900822020) (lf 7896125297933001785398) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592313) (lf 7305541231908302716936) (lf 4362592313) (lf 4362592313)) (lf 15638257865) (lf 878296495940796446))) (node (node (node (lf 1543577607) (lf 7084324429206577840156) (lf 1543577607) (lf 1543577607)) (node (lf 130303739076749) (lf 698140414741495816) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062962225558880396) (lf 8559964867118130970636) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16309182643)) (node (node (lf 95668115988618) (lf 1134993975838097438) (lf 95668115988618) (lf 95668115988618)) (node (lf 93091568025198314593337364) (lf 1062934733740933134) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15034138824) (lf 8560181040999756775438) (lf 15034138824) (lf 15034138824)) (lf 3408145)) (node (node (lf 153935386165268) (lf 963865983540903982) (lf 153935386165268) (lf 153935386165268)) (node (lf 2056383) (lf 1130537658700693552) (lf 2056383) (lf 2056383)) (node (lf 7852597349) (lf 8560118002699601379364) (lf 7852597349) (lf 7852597349)) (lf 3490135)) (node (node (lf 11745419399) (lf 900825483825446976) (lf 11745419399) (lf 11745419399)) (node (lf 97926681115943860034904130) (lf 6789068426640514777096) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 68726792233005) (lf 1135001675037114412))) (node (node (node (lf 11208417415) (lf 7527136358968959959068) (lf 11208417415) (lf 11208417415)) (node (lf 131403519221903) (lf 1130533257969762312) (lf 131403519221903) (lf 131403519221903)) (node (lf 794701) (lf 9002803818478277361676) (lf 794701) (lf 794701)) (lf 1135041812513980596)) (node (node (lf 10134659219) (lf 7084360466799689891884) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 1130537656821645332) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1663131) (lf 6789194534027151147028) (lf 1663131) (lf 1663131)) (lf 3473695)) (node (node (lf 10537312397) (lf 7896026217641687826484) (lf 10537312397) (lf 10537312397)) (node (lf 4094009373) (lf 1071964473856475204) (lf 4094009373) (lf 4094009373)) (node (lf 16443547845) (lf 9076626843361478115376) (lf 16443547845) (lf 16443547845)) (lf 3195245)) (node (node (lf 12416508041) (lf 138551351017536) (lf 12416508041) (lf 12416508041)) (node (lf 98531217821735768159698950) (lf 7231862342004387381256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9298240007368016167084) (lf 13087703092)))) (node (node (node (node (lf 1335435) (lf 109964249645128) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 131955086458956) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 9002902895471056437256) (lf 110514274869385) (lf 110514274869385)) (lf 62129856913457)) (node (node (lf 5167489035) (lf 9298167905236374257692) (lf 5167489035) (lf 5167489035)) (node (lf 11879702701) (lf 1130511268005314572) (lf 11879702701) (lf 11879702701)) (node (lf 12544308438262509764628) (lf 7305586271203111387150) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 8389566573)) (node (node (lf 954862087519248530) (lf 112161729380396) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653869361651925158) (lf 1130533259848810532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 7231952421693516349462) (lf 778327) (lf 778327)) (lf 3424565)) (node (node (lf 15033680028) (lf 123157382692916) (lf 15033680028) (lf 15033680028)) (node (lf 516151) (lf 1108015258624950299) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 9076843028238220197958) (lf 16577781959) (lf 16577781959)) (lf 3244417))) (node (node (node (lf 10000343173) (lf 14228676692) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238059478307651620) (lf 9298240000213807661152) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5167947789) (lf 7231790286609372577804) (lf 5167947789) (lf 5167947789)) (lf 1085498367919587504)) (node (node (lf 918828892453707908) (lf 100066161770526) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12282388627) (lf 747682759824424974) (lf 12282388627) (lf 12282388627)) (node (lf 14967038103) (lf 6789194530728616263694) (lf 14967038103) (lf 14967038103)) (lf 925761)) (node (node (lf 819742003734659206) (lf 100067235512366) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 499763) (lf 1130504673351368752) (lf 499763) (lf 499763)) (node (lf 1925351) (lf 7305658340891777351716) (lf 1925351) (lf 1925351)) (lf 3195205)) (node (node (lf 15369347237) (lf 963870381587415094) (lf 15369347237) (lf 15369347237)) (node (lf 12953575601) (lf 5460875831733246869512) (lf 12953575601) (lf 12953575601)) (lf 16175145161) (lf 13087522846))) (node (node (node (lf 2617368583) (lf 783712102304301084) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488486540) (lf 1130494775062216712) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302214727) (lf 6789140486433576091660) (lf 5302214727) (lf 5302214727)) (lf 68727329169461)) (node (node (lf 3288457229) (lf 117658348077086) (lf 3288457229) (lf 3288457229)) (node (lf 134702322573477) (lf 1130538755930636302) (lf 134702322573477) (lf 134702322573477)) (node (lf 680011) (lf 9076861011850404134926) (lf 680011) (lf 680011)) (lf 3408153)) (node (node (lf 253979) (lf 1135002771931119662) (lf 253979) (lf 253979)) (node (lf 1400987) (lf 1130512370469748792) (lf 1400987) (lf 1400987)) (node (lf 7315693637) (lf 8560172045895129923620) (lf 7315693637) (lf 7315693637)) (lf 3473755)) (node (node (lf 15503515783) (lf 112163071557696) (lf 15503515783) (lf 15503515783)) (node (lf 117111747322053) (lf 6051207670890045292552) (lf 117111747322053) (lf 117111747322053)) (lf 132507057873069) (lf 918841538044854318))) (node (node (node (lf 1122313) (lf 9298023790048298139676) (lf 1122313) (lf 1122313)) (node (lf 131403384938639) (lf 1130537656016338952) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 9076626823570268815372) (lf 1728595) (lf 1728595)) (lf 1135041811574325428)) (node (node (lf 14161207443) (lf 98967589650476) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 792718756635082774) (lf 1499191) (lf 1499191)) (node (lf 8389369941) (lf 8560172037099036901396) (lf 8389369941) (lf 8389369941)) (lf 3195173)) (node (node (lf 1302559) (lf 8855301945472603127860) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 1044943975603830854) (lf 12953559213) (lf 12953559213)) (node (lf 7449944167) (lf 9076861030542101807152) (lf 7449944167) (lf 7449944167)) (lf 3195253)) (node (node (lf 11879620745) (lf 1008916274136858696) (lf 11879620745) (lf 11879620745)) (node (lf 1035937878814244998) (lf 7231871349203642138632) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7584211023) (lf 1008906383028650038))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918841539252813888) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589961) (lf 9298167929425630068808) (lf 12416589961) (lf 12416589961)) (node (lf 57729259987013) (lf 9002803816279254106120) (lf 57729259987013) (lf 57729259987013)) (lf 132507192090799)) (node (node (lf 109960357789828) (lf 8265060165114212745244) (lf 109960357789828) (lf 109960357789828)) (node (lf 8781505959783715651726) (lf 1130484879725854732) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14295916691) (lf 9076842996352382992396) (lf 14295916691) (lf 14295916691)) (lf 13798700558169410289718)) (node (node (lf 5704491029) (lf 7527136367765052981292) (lf 5704491029) (lf 5704491029)) (node (lf 30239992635415) (lf 1130531059885998102) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305037) (lf 6125057705276382412822) (lf 15101305037) (lf 15101305037)) (lf 3211559)) (node (node (lf 10671546511) (lf 918833285265195060) (lf 10671546511) (lf 10671546511)) (node (lf 16980091061) (lf 1130534361642156102) (lf 16980091061) (lf 16980091061)) (node (lf 7449927719) (lf 8781541992974418231352) (lf 7449927719) (lf 7449927719)) (lf 3277175))) (node (node (node (lf 1089541) (lf 112163272900684) (lf 1089541) (lf 1089541)) (node (lf 15772016811) (lf 1135030259721961550) (lf 15772016811) (lf 15772016811)) (node (lf 128106595131529) (lf 6051171644292049518604) (lf 128106595131529) (lf 128106595131529)) (lf 925805)) (node (node (lf 95118293049483) (lf 783713201815928862) (lf 95118293049483) (lf 95118293049483)) (node (lf 132504104607919) (lf 1062934733606715404) (lf 132504104607919) (lf 132504104607919)) (node (lf 16443416773) (lf 6789140487533087719438) (lf 16443416773) (lf 16443416773)) (lf 1139548161054703804)) (node (node (lf 3691241495) (lf 117659287601196) (lf 3691241495) (lf 3691241495)) (node (lf 1515577) (lf 1130511269750145062) (lf 1515577) (lf 1515577)) (node (lf 15101321375) (lf 9076680872263355498518) (lf 15101321375) (lf 15101321375)) (lf 3391803)) (node (node (lf 319523) (lf 105565330604086) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 5460866824533992112136) (lf 12953575599) (lf 12953575599)) (lf 1621357445551800420) (lf 107212853329948))) (node (node (node (lf 13221601413) (lf 15033983072) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125925) (lf 138005084799003) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 9076464693983683182604) (lf 130305886871693) (lf 130305886871693)) (lf 7986913395)) (node (node (lf 5301985295) (lf 7896125284738862252062) (lf 5301985295) (lf 5301985295)) (node (lf 31339638579237) (lf 1130504671069667342) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 9076590795872761413646) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3219847)) (node (node (lf 7896026205551422750854) (lf 105564793733166) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548467) (lf 1044931880975925296) (lf 1548467) (lf 1548467)) (node (lf 1925315) (lf 8560081973902582349860) (lf 1925315) (lf 1925315)) (lf 3293511)) (node (node (lf 8412526040113556504708) (lf 8855401025763917086774) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 7305550239107557474312) (lf 565315) (lf 565315)) (lf 15906726059) (lf 918828892922937388))) (node (node (node (lf 9597689991) (lf 7527082315773431414812) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 882790748243132424) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028197556295) (lf 6789149493632830849036) (lf 61028197556295) (lf 61028197556295)) (lf 139104664576213)) (node (node (lf 3288440841) (lf 138549069316126) (lf 3288440841) (lf 3288440841)) (node (lf 101716973625493) (lf 1130504671472320532) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810587) (lf 9076473705580984451092) (lf 1810587) (lf 1810587)) (lf 3440925)) (node (node (lf 1269899) (lf 117659421818926) (lf 1269899) (lf 1269899)) (node (lf 4362575925) (lf 1130537659237564472) (lf 4362575925) (lf 4362575925)) (node (lf 15906709733) (lf 7231916401692590342182) (lf 15906709733) (lf 15906709733)) (lf 3342691)) (node (node (lf 11879637157) (lf 9298113881832055013440) (lf 11879637157) (lf 11879637157)) (node (lf 8412634141899923931268) (lf 8559964864919107715080) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132507057823917) (lf 13087653934)))) (node (node (node (node (lf 1335429) (lf 1080971125838446656) (lf 1335429) (lf 1335429)) (node (lf 828759099600830600) (lf 13690847308) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259986953) (lf 9002839845076273135624) (lf 57729259986953) (lf 57729259986953)) (lf 1080995317913796782)) (node (node (lf 11476770955) (lf 10469621788) (lf 11476770955) (lf 11476770955)) (node (lf 3288719405) (lf 1130494775330652172) (lf 3288719405) (lf 3288719405)) (node (lf 8929188018558074372242) (lf 6493920524759159963662) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1112522164304265398)) (node (node (lf 99516339626131) (lf 8265006130714777223212) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957911) (lf 1130537656955863062) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353237) (lf 7305649325995941199894) (lf 16980353237) (lf 16980353237)) (lf 3375405)) (node (node (lf 14966579343) (lf 1008905279020580916) (lf 14966579343) (lf 14966579343)) (node (lf 1564735) (lf 1130533264412213352) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 9076861034940148318264) (lf 16040927463) (lf 16040927463)) (lf 3391869))) (node (node (node (lf 4630585349) (lf 13691543628) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 123159530176596) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772262603) (lf 8559928838321111941132) (lf 15772262603) (lf 15772262603)) (lf 7584161841)) (node (node (lf 112711552835717) (lf 9297942726354516951070) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174817457) (lf 1130538755796418572) (lf 16174817457) (lf 16174817457)) (node (lf 9003002017000365523092) (lf 8707601871202370748430) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 974959)) (node (node (lf 47832447049751) (lf 131952938975276) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543157) (lf 1062940781927301158) (lf 4362543157) (lf 4362543157)) (node (lf 843877) (lf 9076843001849941131286) (lf 843877) (lf 843877)) (lf 3350935)) (node (node (lf 1466531) (lf 8855337975369133785142) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 6493884492663606050824) (lf 12819226783) (lf 12819226783)) (lf 1621357445551784008) (lf 1134996726765027356))) (node (node (node (lf 7231862348606289805445) (lf 16912769148) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915728511117) (lf 1130481580922486792) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960629901) (lf 6789077436038792790028) (lf 130306960629901) (lf 130306960629901)) (lf 16443662515)) (node (node (lf 783713206178758790) (lf 963857187447881758) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987297813) (lf 1130512367651176462) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101239497) (lf 7305793436785970806798) (lf 15101239497) (lf 15101239497)) (lf 3449251)) (node (node (lf 3825377289) (lf 918829986730311726) (lf 3825377289) (lf 3825377289)) (node (lf 1564851) (lf 1071953478740197424) (lf 1564851) (lf 1564851)) (node (lf 8929278100447367282850) (lf 9076590807967389319204) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539285)) (node (node (lf 10847144907794593103878) (lf 9298167919530025418806) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663171) (lf 5534689829625983565832) (lf 1663171) (lf 1663171)) (lf 1941613) (lf 1008900885470511148))) (node (node (node (lf 10134610055) (lf 7527091322972686172188) (lf 10134610055) (lf 10134610055)) (node (lf 91276186993368266130636814) (lf 1044920334828765192) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 794703) (lf 7231916387398939181068) (lf 794703) (lf 794703)) (lf 139104664461493)) (node (node (lf 1225005487863463944) (lf 7895990184446622285868) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 134702322458773) (lf 1130531059751780372) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056403) (lf 7305649324896429572116) (lf 2056403) (lf 2056403)) (lf 3359007)) (node (node (lf 10478164998020038606868) (lf 131953073193006) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074925) (lf 1130531062973005892) (lf 4094074925) (lf 4094074925)) (node (lf 16443613413) (lf 7305739412282139934768) (lf 16443613413) (lf 16443613413)) (lf 3260777)) (node (node (lf 12416589991) (lf 9298167925027583557696) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768226848834) (lf 9076473698983914684424) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 139104127590573) (lf 1008905283517022260)))) (node (node (node (node (lf 1335431) (lf 1135014321366990912) (lf 1335431) (lf 1335431)) (node (lf 1044936280432230536) (lf 117661435084876) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 7047028745) (lf 9002893888271801679880) (lf 7047028745) (lf 7047028745)) (lf 1974385)) (node (node (lf 13624500363) (lf 117658213859356) (lf 13624500363) (lf 13624500363)) (node (lf 4362477613) (lf 828747552983023628) (lf 4362477613) (lf 4362477613)) (node (lf 64327135043605) (lf 6493929531958414721038) (lf 64327135043605) (lf 64327135043605)) (lf 2056435)) (node (node (lf 117110136348821) (lf 918828887218683948) (lf 117110136348821) (lf 117110136348821)) (node (lf 100617327796375) (lf 882795697320525860) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353181) (lf 9076545764274534137878) (lf 16980353181) (lf 16980353181)) (lf 3359023)) (node (node (lf 15101075615) (lf 116560312827956) (lf 15101075615) (lf 15101075615)) (node (lf 532543) (lf 1071986464089030764) (lf 532543) (lf 532543)) (node (lf 16577847527) (lf 9076843027138708570180) (lf 16577847527) (lf 16577847527)) (lf 3539325))) (node (node (node (lf 4630683653) (lf 1597518) (lf 4630683653) (lf 4630683653)) (node (lf 33538124849165) (lf 131955757547606) (lf 33538124849165) (lf 33538124849165)) (node (lf 5167996997) (lf 6124985642184786214924) (lf 5167996997) (lf 5167996997)) (lf 132507057856689)) (node (node (lf 918828891447050372) (lf 819741998834958366) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282405043) (lf 1130485979371716622) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672278) (lf 6789149494732342476814) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1024097)) (node (node (lf 100615985488007) (lf 7379517380278345973806) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526455) (lf 1130537658029604902) (lf 12953526455) (lf 12953526455)) (node (lf 1990885) (lf 6494001601647080685604) (lf 1990885) (lf 1990885)) (lf 3473729)) (node (node (lf 88255274414894044026257412) (lf 8265060179407863906358) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362543153) (lf 8559919828922833928200) (lf 4362543153) (lf 4362543153)) (lf 132506789388489) (lf 89620801503262))) (node (node (node (lf 2617319431) (lf 7527046286976412385308) (lf 2617319431) (lf 2617319431)) (node (lf 6936768500368374268044) (lf 1130485978969063432) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970472097464460) (lf 9076473701182937939980) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 9224480056519836713138)) (node (node (lf 95668115988614) (lf 116558836432926) (lf 95668115988614) (lf 95668115988614)) (node (lf 101716973740197) (lf 1071941932995690510) (lf 101716973740197) (lf 101716973740197)) (node (lf 15034122440) (lf 9076689875064563744782) (lf 15034122440) (lf 15034122440)) (lf 3457297)) (node (node (lf 153935386165256) (lf 1008901980485697582) (lf 153935386165256) (lf 153935386165256)) (node (lf 1466539) (lf 1107982275759226928) (lf 1466539) (lf 1466539)) (node (lf 7047258181) (lf 8781478931584518651940) (lf 7047258181) (lf 7047258181)) (lf 3359067)) (node (node (lf 15503581351) (lf 109964048269376) (lf 15503581351) (lf 15503581351)) (node (lf 97926681079912863791333380) (lf 7231790284410349322248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 110016824881924623630630988) (lf 878307492130979886))) (node (node (node (lf 13355901063) (lf 864776895597117468) (lf 13355901063) (lf 13355901063)) (node (lf 96218744414351) (lf 1071941932593037320) (lf 96218744414351) (lf 96218744414351)) (node (lf 925773) (lf 7231952416195958210572) (lf 925773) (lf 925773)) (lf 1135041812513849524)) (node (node (lf 12013707411) (lf 7527082324569524437036) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 1130538756333289492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956932425629850) (lf 7231952420594004721684) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490079)) (node (node (lf 12684861581) (lf 100067638165556) (lf 12684861581) (lf 12684861581)) (node (lf 8389107757) (lf 1130534361507938372) (lf 8389107757) (lf 8389107757)) (node (lf 16443547813) (lf 7305793455477668479024) (lf 16443547813) (lf 16443547813)) (lf 3285391)) (node (node (lf 15637880999) (lf 8855355999663247949896) (lf 15637880999) (lf 15637880999)) (node (lf 127007083520135) (lf 7305649318299359805448) (lf 127007083520135) (lf 127007083520135)) (lf 8855504637150434525356) (lf 1135006073083625524)))) (node (node (node (node (lf 1597579) (lf 963880284506996808) (lf 1597579) (lf 1597579)) (node (lf 11745468587) (lf 138552156323916) (lf 11745468587) (lf 11745468587)) (node (lf 15638012103) (lf 8781695088973470040072) (lf 15638012103) (lf 15638012103)) (lf 925807)) (node (node (lf 3020136461) (lf 131951865233436) (lf 3020136461) (lf 3020136461)) (node (lf 106114751783085) (lf 891797947766325260) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443416787) (lf 8559964868217642598414) (lf 16443416787) (lf 16443416787)) (lf 8389566525)) (node (node (lf 954862087049461892) (lf 9298077842039919706156) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651925142) (lf 792724804284579878) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376054815) (lf 9002839852772854530070) (lf 6376054815) (lf 6376054815)) (lf 3359031)) (node (node (lf 123158188507292) (lf 131953475846196) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228243487) (lf 1130537662861443182) (lf 4228243487) (lf 4228243487)) (node (lf 16577781927) (lf 9076861042636729712710) (lf 16577781927) (lf 16577781927)) (lf 774708756574732316))) (node (node (node (lf 11074084997) (lf 14362632278) (lf 11074084997) (lf 11074084997)) (node (lf 90673421184014633310388236) (lf 138553498501216) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7315496973) (lf 7305577262904345001996) (lf 7315496973) (lf 7315496973)) (lf 132507124990128)) (node (node (lf 1171471) (lf 105563719991326) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 1130494775464869902) (lf 16308953267) (lf 16308953267)) (node (lf 16577650887) (lf 7231916388498450808846) (lf 16577650887) (lf 16577650887)) (lf 794689)) (node (node (lf 963857191810515078) (lf 7527136368864564609070) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499755) (lf 882802294390292528) (lf 499755) (lf 499755)) (node (lf 1990887) (lf 8560036937906308562980) (lf 1990887) (lf 1990887)) (lf 3293509)) (node (node (lf 12148056197) (lf 1008906378532208694) (lf 12148056197) (lf 12148056197)) (node (lf 12953559225) (lf 5534662808028219293704) (lf 12953559225) (lf 12953559225)) (lf 1080992019110461640) (lf 1134996726899245086))) (node (node (node (lf 4764852231) (lf 8264925057125391384604) (lf 4764852231) (lf 4764852231)) (node (lf 8707709974640019669132) (lf 792718755695558664) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989319) (lf 7231862344203410636812) (lf 6375989319) (lf 6375989319)) (lf 13724936101522781798484)) (node (node (lf 122893) (lf 8855446048566051340318) (lf 122893) (lf 122893)) (node (lf 134702322573461) (lf 1130485979774369812) (lf 134702322573461) (lf 134702322573461)) (node (lf 12765570287955020955674) (lf 9076870019049658892302) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3424537)) (node (node (lf 221203) (lf 8265096203806836424750) (lf 221203) (lf 221203)) (node (lf 2056363) (lf 1130531062167699512) (lf 2056363) (lf 2056363)) (node (lf 7315693605) (lf 8560181053094384680996) (lf 7315693605) (lf 7315693605)) (lf 3539291)) (node (node (lf 100617059360903) (lf 9298077853035035983936) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 6124994647185017716744) (lf 112713432342661) (lf 112713432342661)) (lf 139104127639725) (lf 1008901984982138926))) (node (node (node (lf 73735) (lf 7527172387765978988572) (lf 73735) (lf 73735)) (node (lf 131404458745999) (lf 1107970729612066824) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 7305793435686459179020) (lf 5839167571) (lf 5839167571)) (lf 2023543)) (node (node (lf 14161436819) (lf 9297969755648862617644) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796967) (lf 1130500273559961622) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241820701) (lf 9002893894868871446548) (lf 6241820701) (lf 6241820701)) (lf 3260709)) (node (node (lf 10551816850382935736334) (lf 105565196386356) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559197) (lf 1130531063107223622) (lf 12953559197) (lf 12953559197)) (node (lf 7986815079) (lf 7305793459875714990136) (lf 7986815079) (lf 7986815079)) (lf 3277173)) (node (node (lf 15637815461) (lf 1080973869248528456) (lf 15637815461) (lf 15637815461)) (node (lf 8486466154191170060422) (lf 7305658325498614562824) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7584210991) (lf 1080971125167358006))))))
set_option maxRecDepth 524288 in
private def p25899 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c662c18ec29e2f01cc6f44f158aae15f430e85a89e2715547474e21879a16847104f1180f2379a787c33903453c366e88e8e9e17154c31285a89e131c34298872f0ecd3a5603b8e949e0f128427b4f05879a01dc26283fe9e070ecc0cd47758f1a1dd2780c403010d3b162b58ec48f071c34331872f0f053bfe0c3813e9dfb01040434ec589523b12392c7990e4a0d0a77dc69d123d3b0e0d38ec29df3192c3444ef78b0a11a47324ef586023b1a779c429010d3bc625584d69ddf00f40434eed86fa095a1f4c3cb07d13bae1a482809dd300ec0434147828e033a773c30103a1112e1e5804708950b8e17584ab0cf10b6617182d906c539b60d38e6c9dcb05d40cd4e958b260f3420f8e949dc7061c0684ee18a82150c0124edf87920c242c48ec71d673acc3a34edd830e39c2225c44d07cd1116225844509ed3b6e13180d29db305d402180b48ecb193c1b1473f8f1a1d9429846cb8d961cfa76bc08d01a53b560d380571cdb162c7364ed3878e00bc1ec4ed189623b3e17e81429d9b08ac2fb4ecb8c961a2a762c3cb1d893b2637286f087fb164c1e6841f07f93b160258ec49d8f069c2c681d09d8b108c1f44ec384ce073a760c26301b13afe3a38eb3039d3af60ba804301791dce3b9870c849f05d400480150952046a122c24f048a0d8a75dc4c30d193ae609683f29d6f376c3a24eb589560bac08f4eb38ec21c2a758c251089a02da757c5530b553ab62cb86931d57151430a44bd897a12e427b4ea99c9a1da2753c269039d3a960c381409d4701e46f94ea18aea129c72a46138796184a74fc04302ea39da74ec30907f11dce39787730b4d16262c484b307e53a6e0c58e808647167403683fe86430c841a783229d3300ec3484e3f834a38fa1fcc1a707f13a5e0d3830303a2396c2d64e9589820ffa47fc00d001204f247ac009027d0fe62c1806103a10bee1e683f885ef0bec1a382f6828b05144c0837711e905161b6836706d223fa0a0c145002a0502749c0f5023119f632e88928cef19f429b86769d231e54389c7790e253a3e2c085aa9d1b08741394e8b8af2071a744c319062a0842743c5c30c193a1604680b29d070eac18d4e8181ea04fa0d9c1a5006208e40d94e7f81ea047a73ec6431cf7170c2fc4e79811a033a348c08d016d1a36346853f0d2107960d5859f03c91c863c48720844309641308221016939de04680b49ceb059c0b080b4890b121432b4e738cbe1dac3bec78d0ef939c604680d09cdf06b411080249cdb0c0c0e84e6b84c6183a734c0170a9d399e2c68e6587920fc23bfc3c900ca0fca37fc6ff0eee1dfa731c2b706c53986025811a9cbf06ac2cd854e9cbb16a40e78e5b8c221da2715c0151c55396620b840b14d9395e10f82808e9b1e243a64e558796109402083e89ca7153c34b865109ed39461e383d69c9f00c401c8c3c87df0f241f74e4d8f161d0a725c4e709ea114a724c1a50365391e03480869c8b163c2df4e418d2e3902721c3c70aae10441eb4e418c9a13da71fc2c90ab200d40da4e3d8ce21aa205ec0f5023502e605c800b017938ee0ae839b024e060a71cc15d073e03240c24e378cda199c2a74e358a3e0574094818113df12dc36786f293d71ad451d48df8d6a237a363c6c713d61ad44f746c78d7a1ae451e46ab8a261aaa091c6950d521aac325856f0a9d047608e800d02451b1600386c70d8938ce03b8e328dbf1e2436f4e33879a13142ce840099bf15f42bf8cde9c6315640d94e2f89561342716c187027e38ae00d80d09c0b0684285819a800b00140008e049c530afc1b14e278a1a115a712c2b70639387e0c38e1f019d388e025811e9c4313042004e1f803604fa70ec3870716071a70dc78b0ed1380e0b08e029b5336a444480a310b1386607a81428e471ddc3914781879606a402680248d971b2c3c04e1795b22b5c27b4e158dfa1daa709c579009a0f9a708c7610e7d383e0c3813d0036033a706c19305611bf63c686fc9c17061c06a468f8c961a3a704c5931c0103de07b83629c0f03d46fbc04905de047a381c1871bed1b3636687028133059c04c4e058aae16ac6e883d89c0713dc1a6817a87f70f341fd4e01879a0ff26ffc5990b420a0a6f9c3cd1be537f66e78ac09bf706ec01241478036051a6fcc3a7078937de068801b027937d62e1860a9be716841fe4df1835607926f7c37b078937b607a813c822b045408880249bd716746f4c3cd0801379e1e685a1080137960d585a103c9378e1be83c48f3b141c22947858f0a1e726f0c5091bbf0e1c6eec6950d55376e3c6873c8ea31e643a847118f221c423aac7630ea91b3e36787529bb30a8c1e24dd78e7e1d843804dd586fa36fa6e9c71d0f121b9a6e8c73d0f1a1daa6e7c16302ce03426e6c5c30be91e4e38e87890f25372e10f82829b9314cc3454dc78a7e15143054dc58a6614d43054dc38b2e1a2a6e0c1ad035e0d8a6dfc21f04b936f6382878b0e7536ee21884f69b730d241414db78e661b963c886e49b6b06e41c182569b670f3c1e884f69b6311fc25b4daf843e0e0c1b14dad82b614140b746138aea0fa2308c78b0e09035e308853d0c25035606a801301ad1c663bc87188e2f1e6438b478f8f221e3a377c7990ddd1bde3b186f69b570e0c12c46d18da21baa36ac6e50f221b526d4c09f014224726d3c42f08a1) (q (ReplayFast.packedGroup 6 0x358a4c1c98300b603946a38d451a6e16043b08f271e6a1d6c6a582fd1c9a353c3b485970d1e27ee6a689ab8aaa18ac2d449839a1e118c7b448c39ebe093c7a4820719d6016c46184631abe34f46a985831dce18443b480df08e23d0c63048c3840e093c7a48c5d0076021c00989fb025a04a44d588c3075a0c6c0c882b70a4e260c4fe847b13fe0abc15589d50eee0cbc7968f271a71230e461812d1a9205d47968f2719d234e2796cd53029633ba6a4c19b055202ca62ec0df1ea631847b28c5c99d7343c6888d070ab73cd472687690c5616b2127c24f0ab6328c035878703f23ce22adcf49049e324c2ad877b1eaa3b14646820d0296329a2adcf39195a3cb4036832307fe160c7508cb5196232cc184861b0aaa1dcc1fc424f8ab607e41274665868a0c922adc24f1ebe3d24105820d1a123cdc06f80e518b635046a284050eb2350c3838ea10ad63b14225877d1a9a39546758d4909220b342ad869d0cc93cde1068d3d1a72101469d8ec519d3052c6744d0981ca3422127cf5f049e081c0728f368f13160c2c68d5e849f3d7c75f80411e92021c06f8f6d1e763d6475f824f02961e227b6cc63081631827b5c74702520fd2797c0411e5d3d9e02f8f671a0d3aa67328ea90b593da6683805d1a1e3d9e74b8d089ecb0c047934f63857204027b0c2bd0201342e6888d0b1a1a344c683855700ba1d9a2d7c7690b5b16bc29785ac8c2712b43094f5f80da0fea3bdc06d0ef53d7616081009eb710c404c4f599a22102c6874f5786ae0c927a7c43d1ca13d260348e471e921dec01d820b1e9e3d5c2318c2701d632927abccab1ea303946a24f4f9e9207e47238069001a050c17e8f4f0ef600ec7a88f271ea6328a7a8cf5119553d3e0348f490ef6391c01d80411eaa082c7a74f55995610146544f4f81ca037c62d4f499c8e00ec0208027001a01a40a182fd1e923d3c7aa8cad1956309c65485811dbe1cec6ed86110ed63b1c79e8ca30c5e07c46524f559e9e01a47238041007600340a182fd1e923d442318f271ea7039406f8c5b03e231627a8c0df18c13d3e03483fa9e9b374479e4f4b9cb63cf27a4c3fb1d7f3afc6af84111ab53d1e6528cad0c5e112c3218a089e8b3cf42ab80370ed6376c7904f438b523cf42a98d5b089635827a0c5811cc93c6602e8f189e7f160c0e74f3d8aae16a21ffc59907fd3cee6aa840b1aa53ce6656840b19553cde6a2840b1a8d3cb6656841119513c9e7338ef59d663b1a76fc43d1c853afe20584051ab93a5e2c682670f331e647334e458ae20f9a71ecf350b1a099c3cc4e319b8e1a2270fcdc51c8937d62c78df49c1f118c2308cb08f331d2438681ce8f2335143178d5e8f1333c42058cee8f0f16841ff477b8b260ffa07ecdb301f91de62c18e968eef010c79644938b06124a3b3c5831e4d1d862c28ebe8ebf01bc707475d80de387a381c06f0e051cbe03a872e8eb7019476f4589879216223acc0651de906960d28e308e731a5471e416f82b605ba0bfc15d02fd06160ae8184836f06940db41b5834a06d20b8c15b02e105ce0ad817282d7056c0b5416d82b605b21eac3c707a90f6e1e383da830705740c1418182ba06020e5c1a703950fce1e483f2839f069c0e741cd834e07321fac3c907e903ce39c80f28df31ce437c46ed8e721bb2370c7390dc1001e3b080068e8f1d843a3408b8ef2022a36bc7790dad19263c486488e3b1e2438e47278f221c9a364c7910d911ca63cc87288e3f1e6438f47578eee1e1a324c77b0c9114c63b3853089bf1d7c26f472d8eb6137a395c75d09bd1ca63ab84de8e4f1d6426f43438e5a0d0a36cc72906851b4e39583428d931c9c1a140f38db203ca045c6d30115001e36480069e6b16340328f3388c6399277bc05f1ded3b1e0328ec686470f341914e8b83523a2a242c697090906ce2af81b29ccf01947334e4f806a393a355c6950d5538e62908e389c3b06a470e410182ca040232bc6970cad08a60d6822888670f3c219417b82c205ea0e3c1a9038d0f961e583e487d70f2c1f546a98d2a1aa2353c6950d4d1a9634a86a487ff0f341ff42c3835e0b0a247c3d1091d06460b181908d5b1a5435643e787960f9a782c59d1e09379603c8de49c270f2c7094f3180be01946514f2586ae0d4418e42df8276074c06a41d18b06069c79281d084c30b7c1b1425b84b60d241304f2f80da021a796c1751e570464768c01b01653ae62cc8e009c3710841e684bf06451e2e2e185f28ec705f40d047438b023b4470d8e8e889715c42254705834e16041e48e8f0ed21e2c38287431d720742375c6eb06861d8c396472f81ea3caa198c68506611c36397870c9da3069c1e487050e86074476883f29e570c640a14f29807a391a72ec03d0f1b01ac043475380821cf60338086896f002c0694493834e09a430e8e5c87e31d1c3b087710c5a16a21ebc03707921c1c386878d0e5e1cf43a483d687b300dc1e4876b0ed21e343c5873d0e860f5e1eb83d907e60fc424a84930a3610b426f8753096d3c9e7368f259cb616aa716c0691c593c8e75485a8935b0c1425989ac8e971e443a54db79b6e0ee207ece4109ee03f42474f21878e0f6278fc1a703a13b9e0d385831dcd3c761c383629d7f069c77b826d1d7d3c6e1318ed688030f342004ea7834e3a9a200c07908011d4e3a987890eb5) (ReplayFast.packedGroup 6 0x337402f81f11ad63234777820700d2082c0fe8d8f1a6236846b28559081632ce18081d0991b10946cc84291b42116c66e805f0806118c67747538dfa06d222dc20b1b421d4c6cc84110ea636641058da11966116c6464753884a1d4a659c583194d32360338087041607c46d08d6b191a32cc644801b00ce10846cf877b13fa1cea659cc8d191207f46b280310ab2081c6c7877b0e821b3471f81b51a0632be16282cb1b4a12ac08f4cad8dfa1dac2d54cab8036047a646c03b011a32340f881fd1ad635942c18cab1b3210446544cab80ce3c042ac858300ce16a43b489fd1b3e10740434ca9807215642d4876b1bb61bf47288e49086a08ac74c4ca783e235aa646c0670c3618bc6d18c5f9afa138e13a8ed688b700ec644862b0d1d09962c1826488ab1154271845a98b718444fe8ec700363b3a613c58d00ca09a4230879893fb163403287898c223b6c0e747878aae3c343bd476f84fa1c8e2cd8df08d1f3d343bd431f875a0c7a2e3c48d0ca60402252c5810ed61da46ed8e4d1c8611ac732424f894a3c1a02dc05b00d6171c1278de719550cc6162811c849f093c20185c700b607e4656858103ea329c0f88ca50c5e1e1c3b787230ed239343b58ddb01d6309c2128ca90aae1e247078e6507de00040318f211926124475e8c8d092e32cc085868f066232d2347c59f0d1d1e260fc8cad084a32a42ab84030b0207d465381f1194a18bc3c3876f0e461da4726876b1bb603ac61380850b361e2464980630b12317c65a846b07aa390c2488037191a05d408e811b0572006c05983831df20bca3c4c59b01d6309c2c084030f1211ac732800509223af4646849719661a3c65a83ef02160cc2347c3190d1d0cc61db83308f13155c1ea8e43092200dc75e8c8c8b8f016c0fc8c5b049e100c4fe8425195e03946a342498492171c3c44ceb874a0f12657c05f08c6317e2c08e651c9a1da462f8ca38c5e16b262fccef1a85316e127842100b607c47a84ab9844e153a4fec1f100b512b625683ea8f23172c3c4c08f04511cae1bf837b1d25156e2cb8e30892b066c702817a88bf10ec721445d8a121a921ebc0691d010c8e2cc8de8861f0c3c0a1424580c23b9a02dc24f0852093c201824500b632b469f8d470f22022e02e8e3c80b70914127808b0806108402d8ca3195601841eb870480b7016c1918d371a7a18bc231855a81170914045824e84cb3c643178f4a8117020c20184210f122ae46498ca3194a32ac0d385830c5e0f2479885ad0ed61da46ed86111c9a3b1c0e78e6707e60bf4132845d08be38640a18c8d01e21094654877b006e3d14362849508fe022c3954789864634dc69e862f08c6017c2adc5811d510c8e191855b1a890c8e78c862f0c2216ba122c24f0806081c1228323195a34fc6aa87890f2310846af478988c63d923acc17502390c8e1228207049e100c1918ca3194e018418081d107af15542ab875886470914127808306460f5c2bd85811bd234f21ebc4251a76155c02d84030b561da472684211e6634f2191c2070806160c21283231aa210846a98ceb1e690c8e2c1805b08063b9c38586110e8e1da479a842118bd0916103824f0106021420182451572324c6518cad194e160c2108cab1e620c8c61384251952155c3b381d105fa050c0a0801b01ea32341eb83d9039e1e1c1318d088647081c65384211956160c20184251952155c3bd87670e76376c65a86111c9a1dac0e78e670f0e098c70786170c46165c7438cae848b093c20182451a22341c2c183231a1e3cd47268769084a316c6864323840e020c201841d1bd6342a122c24f010602142018791064627f41228d5f1a7e35741e4846300be3cd40d387891e4e1d143a482fd0e1a050c0e780f101ea33c401b80c10d8909161228d3d1a76118c02f8cef8b023994675ce4d0ed2316a122c78900ba09140a182fd19d63c7a122c05d0036059407d80f519d63c7c17e81410ab62c646ad8cef0aae00dc2d5876b0312376c1228e51086a02da684c6170c461a346b282511c1a02ca675c70b0c221d1c3b48f3518bf356c62dc62b1e7927f6212824e93f7141c2284791849e100c1918791084a037c6308c5918be3cd42ab8e4d0ed23a3a3c8c0df18c50c8e210824f8646093c03581f1194a3ba40758c268f0f16a479e85550eb332a47508cb2849f0c8c0fc8f49049e0c8c3ac805b00d61e1c0f88f5108c603946a385811dd2399462d87451c9a376c3b4877b1a863a844fd477b80663b7a3acc1f11a110c8e1278f49064627f43c88ca50ef632ac651858d192601841068ca70eb21c2c3a383f309aa0edc09488c5032e275a674c3a5078a0d1c18d49fd8646093c7a4879113f932c62b08f2093fb08344fe84631ece32c40728d369963017c74b8f651a8127f63bd8f508f23082c191c7911946093c6568323194a18bc2c189fd01d611ac6138f4709a632a424885571e7a37441ea4c5d9e3e3acc1f949fd8c5e3d7c65585831cce03ac7268c270ed23cf42d48ca90aa6112c6574983825a0fca191c791195a3d241278c9319460c8c655858300c2081c6538ee71eca18443b4814b191a00f42388f3d0b5232a42a888c389520fa2191c06100da0c8c1ff8cb51962186c3bc8207194d1e467af824f1e92230c4c184631abe34f43c88d450b063c6430887691e7a16a46ad85551d42))) (q (q (ReplayFast.packedGroup 6 0x1c5c3874d65870237726a7c56f1a9e17da3c9c2730e371bdc38d42d38f260b4a0b9c7150da205ca6b1c5770ae61ab26afc5d50a021a826aec38d1bb9356e2f385dd0a9d351e0dc82b905e1340e1c58d029a6314243544d158e421bca681c50918bd3226376874e98bf17ac6ee4c5d85d619da610c5970d112e7672086788eef1a1451b476f820a05ba3aac35104b1127e24f84f68e0b04340b946d387b20542271c7550f35116e21984f687b31b9436e42df83a60a020bcc6d70de9015602a817900ca018c5ef417980aa2ffc0308be480ab015402b80591a290486021812102c205e427b422f8b1a073a104c6790ce60adc78e4053845e014c3bb82df1afa09d41048d8f0eee0f64610814d08b50b7e1ec80ed184108de2588146845f08bc62f8d9e845f0f646108da1081e08bc11b8d64856301c43b74147830e01bc0a3423787b230846a3877707b230840fd81e71b1e35ac0a6814f1a62340c0378c5c845f36842ac8c5f1b3e08bc3bb806f1a6201c46b583d91842103c02c8704845f0f646108da118be367c207858100b21ddc11b8c8901ce0ac46b5822f0df618447268ec707e612c40968c5b1a610ac61ec8c2101ce35f43bb80530ede09f40f78d8f029a34c416f875c846f0f640d8877700a60234271821304fa034a117cda107b2308401681a5045e08dc1158559036a014c3bb8d7d04ea06c405f85fb173a07242c182150da618443b485a90c2e0f0c15846d38b06015c79f8f1f056a0e6413987190da5317e3bb807300a60f6461080e901da317c6444d4b88e211dc6a54d5580e63ae2658c4971961317607a858d07b2308402b8777030e3bfc6f684b105fa31726a9c0770982050a6a7c5450cf1352e7288eb71ccd07ce2bc81f29a9313046f44d1186c6341e32782c291871064461462d8c5a3cf266ec579009a0faa65ac5cb04511dde66e83d901c6308229ac5450a6a19e20f9c04d07d1014e1ec8c211a2207cc6d083d91842105c3bb83d91842014402a80531a623b7466e477787b230846a381f31b42352c6b285591a9e341c6cf8da30afa0f64610861b01c616a466e876b0ed201cc37e8611034a06d411582c50eee340c0a78cb51b1e39e40f78d489a970f646108d4b1a06354c66e814f01c2363c0fd8d7c9aa7352c6818d071b3e01cc7388cb587b230840a48cb49a9701146a54d5184da3cfa6a7c3d91842009c016802b1aca340c6a5c3d91842038c0768cdd1afa05d41258e849a93098c79f8d6a9a0f0f6461080591b4607cc6d0857d1a0e33743b08ef71ad61d1c3b880e11afa079c6b285590b55341e1ec8c2100b2368c0f98da10f1215640768d651afa07ec6838d8e8f1315f430d84610f1107ce1ec8c2103e6351e0768d7c9a8701bc7714d418aca3944724843504561a42309c04b0c2534fe2b18cae9a7b161c7534d3b896237a269bc2cb1a6d34e62b28e509a6f158c0da41f387b230840f98d1181d23222687c5651e9d116e7058d3083e7368c1ec8c21041207cc6c78d6b00ae05346838d3119ba3a546cf845b0ec1341e04683d9184205340a78d311a06061c02181751a9132d60c38d308ea7098c3cc445b87b2103461043d9996a0f646cf806d08423ba21ecc3d91b1e116c2c0875288b70f646c7845b0ea708346d0445b88b635f4683875300d6019c6b58cdd1e3218443b48cf08ea732d401d80871a0e32d422d8d7d080610946cc8cf10ea61da46b5861100ca022c0e78f1b19b933c6317840b0b5132d6644845b01d635f2656c40501151e267918e648f0f39446e885a88ea7104422d87871af90f663a98d6b07b2368421487890b1a32d23c4ccad0f1132be01882311c9132b66568d650ac615946784cad87b208146d0478987b236843a98d6b0f1234c465487070dfa32b41028d64995b0f646d08caf1b323a847628da51a060b346564caf88b635f401c8d11036a392468182c5059608c46d28c8909561d623c4c3d91b42116c6be87531ad63a546cf80650f12337476187070dfa343c6cc82051aca344401c8d03036a00f407a8cae9a2300dc16481b49a1f0f646d08ea11d8a36946818205059a3594656c03503691e261ec8da11d2a367c21487531ad60194034845b1afa021c0058027007e00ec6b28c89046239243c486fa995301841808f1e87b3116c6be87531ad6160c1ec8d9f00da10846568d070b4e1da43088ca900c234c4686c4c11ebd341e2ab855519e336647508da49953160c0e7826919e10f663a98d6b0b06116c6be806507b2366475084251b4a155468387438c221da431685a687b31d4c6b580650b062e742ab84071d1e07441808d3107b201a43a180f51a051d4e22d8d7d03f236843a98403084210946cf8d990b021e1e317878719123434677805f1951343622d8d7d0c5e16042318ca999ba32a40f58d648f1b1d34396475383d635943a982c91cba340a3a9c1f91b421e34020803f1b3235942ab806b1a1a1d4c6f98d9e9a1b00e420381b51c2a3a3a3a9c403084210946cf8d991d1e00e43a9876a9a171d0436681b49a1301942c68ea6995b18746784ca782ea0672646c03f010d116e65382071b1e323422d8d03041607f46d08d650b0638fc2ac8cac9a0f3bf477380691a6133c675c8da2996b367c0368e08991b100c1058da1081610446cf8f2f1b31116e22d8d9f00da1084777445b88b6) (ReplayFast.packedGroup 6 0x2a0a542c4f509d6139c2788e1708c22b3248cc1610f3f058c0cd41b38ace163c0d941b78f3e06dc48c80ed1491246607581b68f3f06dc06e806701ca03ac54141b781ba2a443cf8067036d20161db880491ff10746aa485782ca059c1e580410049037606e8dcf10ae0394541482586ba0d4c412485781d603720cfc16102c6067a412c28301b11ed61a584e70f6920660248e308fd729ac2038a668fb7105c2088a668f9b166430547cb886a3b323e3c5450bf11f1602c83f28837170c72f40dd88362d1c06e87c50f8e105c52f47c78082104459f47c588362d1c06e87b3004e2a4427a816109ce1f14020803f007a2cfc5898ae308a61dec21e87410d9a06d4082808510fd1f160db8a908f67155c2ac8b3f009a2c4a06ec41b168e2a4406e835d02ca0d2c0b387b3004a06a40d5853b0a92095c5898b1f006215642c187c50f8e1f2c2d4876b0dfa06d43e68e55036d1f3625484a715c60b3c5a947cb83522c4c29d834b06b2100c1f484a9094e2b8c17c8b53059e1fca3e3c41b0c562d1a3e2ca9109ea139c59f845308221a3c30b85f68f67106c5a38a9107960f3459f8b430c561dec6ed876b0b02104479e441b952213d40b284e702ce106c3d9802507960f3459f8b4308a610f42028819085206da3dac7c90d511ece1a5835d0352095c2a481ab083603742b38a9109ea0d4c27387b3167e114c21e85f70c662d3c14187db0c0a20923d9c1a916260d2c0b083591d8a108c57183e9094e2d4c17c82cf0f46027c3e2445982ca059c770443f8a7a17e220dca9106ba0d4c20d858f0b2a0a0c21f87b314bd10fe0b3816301b610fa20dca91083600f40db441b88b203742b387b50c66170c20d84291c96013c0dd85f68f6b2a443da803f036d1ed622c804f15221ece1ae835302ce058c0fc8283019e1e7e06f8ac088b31164548455d8d72268a20dc567036718cc2df40dd8836037454881b3167e116602081b781d2297a0d9c0dd15222d2c20d855d088206cc11c8b13007e297c01381b71ca21cec308804915c600fc52f816502c605240a78afd167623fc09f81e905fa130458f8ec7168506de201841508121f1c5a341b389ce13d41e9845901ba2a445a5844108360d2c1ae825d036600fc0248a5f15c606dc0a78b3a836f06dc57182e90f6a23da0dbcae307a6139c2788b53095e1eca0d9c4e709ea0f4c22c80dd15222d2c220855d0836009c1a5835d04ba2c4c0db804f03661e7c17586ad1df62d4a0d9ca5f162611042ae81b30e0208647088e51080610243e3ce0916851e7e220855d02c2047424883db0e821b340d941b79626058442b8027007a2b8c0828161036e1c0470887c707b503763cf8aa701ba373c56a47c7820e215a3cfc34b06ba097420d87c701d613d42738a49008200fc22c879f0f8224723e4c5690b7d1f1e0738dcf01c22a0a3e1c441082a39423dac161020a215a3d9c49712311e7e3cf8e97154d1e7e1188235163503660b3816301b110fe06c8ac088370d2c1ae825d09ea0594273816702c61e7c5a58a910f6a2c4c11c843f08b20f2c01281ab0a861ecc58f841b03662d0c37d858d00ca18440e7826301b21f2c0648ac0887f2c4c11c843f0f8d1ed65488b4b06960d7412e84f502ca0584273816703521e040128459167e11043e4809f0f491e7e3cf834b06ba09743e1816502ce1ed41198235151206a43e680248fbb16f421547cd846a059c0b2823315121e0427384f508b22a341ae83531b9e0a0454187cd04ce17543ee47cd951a0d741a5835309ce0a0454182671bba1faa3dac34b06ba09743e1879f150a139c27a84591b9e1ed23e3c16502ce1f1c3e480248f8310fc54d47b586ba05941a9816702c60a043e087b5004a1f2c3d98a970f8d1ed60b187cd0f921ed454bc0c9159211045414a8586960d7412e84f502ca139c0b383cb004a1f2c22b846b0f8d1e7e0b28167154e2a1401281a9163608c4553834b06ba097427a84e70f3e115c3e3479f82c202843cf441b9c02107420d8212950b0d2c1ae825d0f862cbc553816702c60f2c1e68b71170200cc2c68065152e2c6c11885651c922a1437d4a97953e2e341028a96950b18447618a84953f2cbc1e68b8107962dc454f8e110ef52a7e032858d02ce058c3858f19150b073c7608ad48f8713d40b284e702ce06ac01283cb08b21f0c5538a85163607ac54bc0e714e52a160b08231152d1f0e27384f5079611643e184e709ea0f2c22c82330f922a1454dc43b15352a160b0823315091f0e1e683cb02c21f0c11a8a978f922a1605087a08f8705940b08a9b153e2a242ae81e903d607b454b8a49154600bc20a86250b0216a43b58ddb1e4212440a7811b15091f060b281670f861f040124e9784662a220c0c12903011ce628783870e713a5605281709d27176c2f2854e9d0f075c2d14e5d8d32172427b4e3f826604e40124e3d83b6084a718c2ef086d383e11282869c1b0f2c1e784509c0b178c2ec854e9be719a4337854e8c2714fc2998678867f05ec3098454848702b40bd423f84860cfc11f4deb86ea027c0b84de7880a104c6054dd18b8a10ca6d2c38d0d51368e23f849a9abb145c6ae44dd86d20a346d144378aee071a144c4dd086e1262142c28906a20a126d1c21d048136862f484509b3f074c1904d998c0a09ca6c7c5091bb935f624581009ad7)) (q (ReplayFast.packedGroup 6 0x19c0348abb0502183c263805b0ab21d245b58b2501162b223ccc16102ce02d421a80b304561e642ab87491b9e229a3cccdcf15611d860328798884f2c4c59f8039084d1cee03287608b0f048410581b715c610aa1feccb1059e342a136c26d024206dc105842b008e2a42136c26d0597020c06e426d841600ec548412184da16f40d2826d0852108c5338a6b14be100c10585670596296c54b85c30b1e04841018a5900720ff437d873b08b21f2c69c43fd8b1a01943088e6b039d04862c7820b0b860694214842314ce06dc201816102ce0ff4574812087fb06dc2b3820f0352095402281c70bea0ff46f942cb859609b21feca6314be0d2c1a983c50c620edc407412194c6296401c856506c213d40b2834b09d60d6427882f314f634dc3808e111e4232c4248812114a10b2e0fb8429034a298c52f834b06a60f1431883b713e109b60d2834b06a60d644ea826d0b2a07b43da87c903f207dc1798a5f14f6296453183c505960edc4be86b5130109b61058b3b036e0ff4004816102ce09b411580b284db082c1fe8009034a159c4ea826d00a2161c225806715772b14105816102ce02cc12a8aba958b13d427584e709e22ccc5ba8b85195a385a55dc8a71562116437d86111a7a039455e4ab181ca2b22453c0e51575161e0d2820b036e112c54b44598072159472443fd8416037422581a5158909b61ae83530506297c5a18b1f07fa09b406e803b08b216fa136cb4300ca2d3c0b1806700d22b042c38afd08d209b43858f6b114d27561058633034a2ac406e844b158a2a4401d89d4958b20945628b43169e2c7c59f8ac100ca10143b04ac581ba3ba454b49d594be0d2c1a98a6b14ee299c230840503ee298c1e283b713a92ac61058009152206da54bca6b14ee299c52d8405184d2a460b0816701662a362f680b48e8301cc3d946cd82c2059c54d41a581da06922c2c0191cd10ff62c2858d166506960d2820b0d9a0ff40d98b4e884f082c0b08167016a02cc21a822b04aa2c4c2b2842687fb082c3a086cd07fa2ac45a1840d00b205840b38585151a03a47328a9101c61d1422580b31582376c37e8b3f04aa3504589474180521d0454846cd87fa2ac45a1840d034a1b342c88ac508b11b360db81a508462cfc0178ab1168610341ae835302c62b5c36680e3158201c454b80170032082c2b3834b09ce170c319854f0246192c2f985f516a610d411582550ac2109c5894ad795622d0c20686cd158b2d5c0718ac100e201bc58f875b15f92ac6366807301c62b021fec3fd00121b321fec1a507fa2b5c0fb8ac5029e002406e804315612b160708ac495af00243d980dc87fb0ff410581a51676002441280e115790ff61fe820b034a2cbc56b8b3b8c6637d23ccc58d0f312b5e0e48009104a03845668c2715ad2cbe00480dd008e104c2068b6a87fb0ff40d24b1b886a08ac05c4b09801238221fec00907f9069603e820b036e0694201844b0fb62c2258bc1a9008a00920d2c1a5161303b45a34ae984aa01140594ae3808e113473a4ab195c603845584aa7821606d23d9c1631ce106960d2800901da1b360718dfc834b1b340db8aa7041605840b380ed016606946eb87b2954f39d40db46cd8d9a0f340db807d0416009c017802d00562e5c553841908952a9e58b8ae90ae609540e382e7042d1b360db80ed0d992a6e12a80b28d9b1b345a147b3886a11347218b3e834b082c1158255034a2c4a3a0c16102ce2a6a366c059041605840b38a9b041605840b387b3016a02cc21a844d0456095459f8e4316261d0436681a48f6716040b08047008a1ecc59f8b13154e02e411581a50df61c047268e111cca2b562358e50954f011c59f87b30b0210d4728873b094a393479e84711cc92a6e013802f005a2cfc589844d04aa02ea4c1c6111c9a260c7634a738aae394242bc2630c29161e2c38d3d039e09b456047b78c6e159c2fb460f8b2e183a3a9c03d02351d2601c84279a721d043668e48841705940b38a9b154e1d4c56a8a730796011c5b88e311702118c59d84270e92009440d820b16351d265b88b3b0e92082c5c6474996e201a4584806b165e2cec3a98ad51c622e04231840b1eca081c5b0442796e229cc213808310ad109e201875315aa38c45c0846300be2dc45398427171a160473287490e1a058c0d587b7165e030c0e74b3b95362a9c59d835d0696392a718ca7315362a9c0238b71083a01b422c8e0096e31d4c5b84b9782ca059c0d5807900492d2e01d80b494e7139c27a84510ea62b5454d8aa71cea00ec0718a728ea738c46e78071165e39545a581630ea609d406a4753970216340328dcf00ce29cc2068163172e11843a980d49c632a6c5538e55169638c40b3816300e60a740674e5596762a6c553835d06960a2c725c2591c6313d40b084e702ce02e4059804708a12cee54d8aa709ea05942738167008a2cec54d8aa71c622b5472580e51695392e022816102ce392a718ca9b154e01140b081671c622d2c725c24b016538c603380ed14e52dc653980e315a92cee3c084511ce92a6e54d80e914e52a6e06f8a9b15a91a3e208868e9637102c5c64aa38a46061206cc07301b12a7e2a985a89537019c6e74a9785060352546c46116852a26568840b15992a16542846508c62e1239bc7130e6d292654480df01c62922544ca4d01d2) (ReplayFast.packedGroup 6 0x30a66538c291a1d329e65389ec985330a45cb8ca703451d2623f851f0e913aa610f829d04b10f661ec81589d2f13fc74b4ea789fe0dac74bc10702dd329e1c182a906720f140dc833905520e0c1a783510752329a3aac5eb0eaa0f1274ac1071b453a2e1d3829f07893a0e2a085470c1539d6050816c9c930de42754dad9c921bca6a5c3791b5932de65b8305192930a66a589ed18520eec6148e7507520d441a783830372329a73ac3bd185139ae342812d17dd39a619c83c49cab0adc18d4e4b8102055a724c6df02ad30a66a589ed067230a26dcc7970d412a3654682569853352c4f68db907060f125e0cbc101d230a25d7cbc101be2eba718c5b30a9d14460dc8383007a00ec2884dfd891e13da36ac60f0daa03ba6fac6b512d11b4e1bc86d31b59373e0c380989b730aa415586c69b5f01a40a14da583c20a0a653c2f1194e36d26c7c4030b551c8e03587229abf00f417b41c58bce07126a8c0ab04ad352e35c8a3e940f01f404082130b7a281a288cdb506ae0bc208bc511022d35062918e3a8dff1bfc33147938bfe1e4a69cc387170134de6db816a9a1f1af451d4d0b8cfe17ec3594cf1855606e4677c5ed04b532c62388a26995b1f2439bc73709b92e5e2f58d5c971b3b242754b859b66048a5c0c5e90d552df62f6825896eb0dac2754b71872a2a6a5b5c1b105ed2d860d78b0896af0d3c1784b538bda39da111c69904460d8a5a7cabd15452b162918ac495c702c457149c5819a2712121c11304852d1e108806b04312a5e061839f152d2d0e26e8b3f8e261ba2599ce7900121a4256dcadb0de12cbe33982f49657043c0898024964b148471d4b1f865a273258dc3dd08a92c5e04d860e95730d5c1a4835d1571271606580249173271409488b896270aec32b4b098572009257ec3831b5e370415d854e95d338e41cf879295c714540bd4adb8dca29da56bc42f086208a255ccdc115720d8a478c293052e23c2568c5bd0c852b360dc821295930aec1b14ac581860612560c89109d6284255ecabd12ae03144544abd8186031c4684abb808e0faa55ac01b02851946328854e95630f742284a9f812608a254dc0c50a42061216bc2d706c5045e08b817a94df17545374a978a3e0612548c38901620972544c1b1042129fe1d683628df31be426f4a7b825e147c0c14a778a0a37aa537c0a30481298e52f8a6294d709cc38b8730863f0adc18f4a67837208620e2c3830542071410f825894c70a9431d4a5f8c0e18242a7433f8a2a0cfa52dc4791a95296620284a48d9b0e9c36641218816048226dc583153d0a2626d82888f13102c3c44a55880e33ba3ccc2a10f3106ce2aa81b2834b158c0d241818a3e06023b7c3710edd29460378efe949b015c6a849ef8062343a187c0fb061d27560238eb082bf017476140f382be03ca40ec3751039183e1bc860e930300e469c422f80ca08ba4bec037196125261bb8d5e9187012c461458980c61622224c57308910d4e2ba835291830e046c748a78a2e3692412c04d1d1520762818e949037140c6db8e94901f384c22582568fd7076403382128fb713f4083837902dd1f2e0e98e828f930da414b83b88f6b13fc6f544eb8a0613aa3d9c7990a9e1a5c15d8dae8f33075c3048dca8e9327bc0c147418a3e04a40c146cd854e36e41e242df87560b7a26fc42d09f6137a307c50502e1079603881e48b0f17c435544eb814205c2256c1b905560862224c04504aa071a213c443089213da1fec0571e7d0d4e02584ac859701a470c426d825204b445e426582ca059c58b41b7897e1a320d9c57f0b55069616781b4824301943c440d983f60bd2045c5650e910146045805100da1084165408b80a20f340d2820b02c206dc52f808b0806107c20c8a6f14ce18bc2ab80d9172e009c021804514a229641fe8a7b0ade04843b58f150b5229dc2bf85c31cbe192c53f41219bb61bf47218b1b08b1036620c8a67083e29bc52f862f0806296c2c182651e7a29343b480730c2204842cc80d91bd2098c26081cf00c22952090c0731049022e04581a5036e082c225805102421f6c5374121836e159c2c98b09152216fa045c1a5036e0144105808b14de1d045848a4d14be0f341ae8353172e296c1408267036629dc23289488117069410581b70896299c52f80510b4a18bc0458557001213ac3b58f150b5229dc2bf83ff097e29fa045c1b7079a082c5cb858680a3109c0d2826d0116082c0db844b0fd6299c2ab8a6b0b02297c0908cf10ed61da4726805109d71bf46ed8557004e010c0228f2114a22a9c52c4051834a06dc10584eb00a239942318a4d00e2161e366821289d713ac23187b31499109e1368427059513ae0b28167103620740124427811609b4033842709d6039456644eb84da022c213835300d60d74033828109d613d4034820b09ce13c42c38abd156a102c613875b1c2e2b6c2e185e18b2e18522c3c26d01160394213c35300d60d74033828102c62d0c560840b08c6252406188c0811704845be81a514de2d1c13682cb00ce022c0728a8885973ba406e426d8242100c1368587084a109c1658b4716fa022c6e780e515a1022e03580671656022c5684427801200ec06e42cb884e082c0b0816715360b2a213c2cb0806082c1ae816109d60d4c2788167016602d411584350bc2109c3cc805100d6)))) (q (q (ReplayFast.packedGroup 6 0x153a4b6c3ad1d851b6638e86d88f370e8c29182a3074e074c19b896d0dee1e6c1e2834706920c74685828293031cc43e4496d866e0a8c1d185231152060c05f812512bf257c16f4969818a06024afc3570f9509be13786e6886f010c795434187221f22049c27901250b1e01f843684770d04163823a92af074c7928d9f030e0b7a18bc31705011b4e08286d2929314143b7416f86e213fc086816e928b0e6c53d49298a6619d246fc6e70e3a0b42097c12f0a3e0c3468a818290bf0a9c6fc46c78a0a0de46dc860e8cdf007400780b483c727343428a3481b3036417c40ef985203bc36388df1252068442f88a70cde19a41c38d5d1702211c1528161070e1a541d78dc10a2e381452f81d70b66078c142817b1d321a440df82129253068c46fc33911bd23c6738807300ce10aa46fc0ef074e1b1c1c38dd891b300f410748d18026002405b48c9874e376245cc01f002202ca454c3a3154516be30884030b5d1e5620189808daf29f434e8a748d8f1b5c3ca80ef054a1b1a44cc22501523d6a3cac6d7054603ba3c9c56f0bf11b5e14a83390dad1e3e45c812d024e236236bc6d70529078e3c78113021e2714707828503c600923c7c1ad03560a0a38cc0671ce11c3e2b985f48deb075c14246b38d0a1aca09bc1370262009236bc0ef06f637e2300c6971591024e0498cb4852b0a5451f455f975e038c5e040ef92d63b041d086d70c02157c28b838701de0c9c6ae88a70b9e0bac0bd809b195a27b236bc33901dd090e28a83850485180651f855f0c02064c14a460181de0ce40d0455f9e1e03ba26cc64b1b9219ca24ec6f304df1b7c0aa423f85e215dc17a40ef8c02343c11f849d070a13645c08601072e03bc4538d5d0b9e1ce428b8c2904de058436b896b125608743e487310e661c5c388855f09ba028c50646d78bb219a42b78695108e2c7c1d682091b8208a47028093012e076c7618e550317062c07e460181de27b226cca3f01de0a5635c89ec84e70adc53f426f91e222644a2423f81de068211ec21d0c0103be24e819311c230a44b580ef052a24ac1d0821d01862b1437a87191db903be24e8385032625ac07788a70cd230a45c0892b1582238410e828f074235740618ac50de21bd4388871904de07241de828f0b9e211c4228a191c0a028c2d98a89047d03be077849d032608f446f88e2847b30a4077892912da0a3c10e83a1018627ac51e87931589045e37b834281df3b0424e80ef070a064c13985cf09b222a4471828f043a0ddc15783c5069e0bcc0d8823d022e1c3a26cc2730b9e3b0424e80ef070a252415783c5069e0e3c17981b112d6087456286f10dea1c4438c823d06ee157c5134273893a064c13988e0867f1bcc36f8150830b1e6c35940ef893a064c07788e0822f1c5c2af88d081df12741c2896b18520cfc2e78ec1043a0a3c1d08659018603bc04d80a3022e0abc56286f10dea1e3c38c826f0392061428a817b103208442de84d6830b284450d84fd06ee1a82077c0c3043a0a3c1d08185158a0abc37886f50e221b5c38c823f01de09bc0d881c9140d06161bb82410e1e1c4c3778795030a1364350406b842208640358df0867f12741c2833f0136064c61489491d82028c13988c90a2a05ec40c80d5157a0abc6618239194909ce157896b01863b0410e894907422b1437a871904e617ec31f494992d630a4147892a867f0abc24e896b070a064c1e2834f147e30a4495837711c230a432c8949074224ac10e828f093a0e145a3870f047606c432182f10b7a05d419f4949925608741478a3f129228624a8c6ef125b0e8c54d417982f203ba24ec49d1135243e1e283a903392266149828f121d12764968899070e127439c86a70d52173c289895f1d8124b6496896911320e1c24e86a90a2611dc4a8492d91320e1c24e87390d4e2e042e7892d12ae257e1ba809f051e08744af8a2d967e09024abc899070e2e04614891b08d62482496c899070e2e044a8846b12ad22660d1892d1bde2262496c1a319620dec0ad849d18523b3c4968eb306ea0a3c10e8df505662dac766892d043a28b25b5c3750dc61c3c0b58b6b047537d61ba82f305ea06c40818df49d9f32c41bd815b093a0de4760809f051e087453b86e30dd21c4c11d81b105e60acc1d087249beb37d40b54b6b82062daa6ccc0471d0932c66f7896c969f14a40c84a2d87321c9242fcd0f13d9127624e81a28abf0e840638d98893b226c658885f075219c41bd865918520b144b58ecf12562b045a7809f06ea087414786e30dd21b9c38b86d70e261d340778241047600b4040855f036a1c047088edf093a3b6c516449d89fe127276fc43b13013b7651d8edb874217fc139449d820e1272767c0c714493b3615b89ce9d231b9c44ec6df02a5226644c889c996337bc7488cb114793a466f789ea92930ddc4a48e9114dd37be1578dee9d8714a409d81909bdf06741d48dee8c031804574485f9d82217c33883a111c2226c56286f10dca2d3e3da8a2e95830abc1e2495f86ea1ed4560485f9d8219c44af885f0f6a1b8c37788a907462d3a760cc2912553ae62cf868a91331ad444c4929925a1ad44944295852a0a3c4944df5967e08ea6dcc6ed1b7125b66fa896c9d6f027c36a4eb3925a027c44e4eb181d22f0a653c6e307422d1e3778ac484a3029c1288b470049) (q (ReplayFast.packedGroup 6 0x40328f6d088223fc13485e1170d23fe0e682fd0ebd11061af869706aa098c14181cd0b2e0bf42618692800307ac100826b000207f420e8c2719461dac6ed835f06aa23fc14185970b822c9c53985970b822c9c594805f157e01a434c86970352061c73880d10c162a3c00f8a5f088215cc59848ff9652017c7058abe84d707ac0fe8201083a309c308826b11fe3db4594805f157d3db678c8065159d23fe1ad835511fd09ae1358df586b60d540f5820111ff0c74381426b84d607ac0fe8201083a309c3088df51e322b741818ac684d70d540f58201000207f420e8c270c221a641af88ff05023db41358f1904d23c9c56c426b8d322afc1358f2716693db60e68df581ca2afa47fc3cd06b60d540f58201063a07f420e8c2719461dac6ed86110d320d7c34b81a91bea07343af82830b3223fc2a78b270ae6117c5984f278b3218526fac26306b60d540f58201063a1d7a613c61116422cf41228aff184e2d641818ec7168a34362108d0c984f184459e824515fe184470d84c3168a08bc763826305fa3ab45a8873b18b62b0a20ec1fd03d608143b4841d16922c842c189ab16aa16ac2ab8ea1168124de30d8b450b322d4220ec769040207ac102835506b6328c5af8b2d083a2dfc03289370cfe1d6c1818e6d063a2c1c793870b0e8e1dfc2588141030e118c5694937840a07ac0fe82010ed2328c596841d16fe163403281a9172a24dc0e7870b0e8e1dfc2588c270b2e37d47b64c27965a309c5c84f6d8d321a5c1aa835b0d26153c18d8b5f06be0d341aa83c5076e1f5c78ace2d050137d610281eb0ed2328c596841d16fe16340328937039e1c2c3a3877f09622e5434b8d3b8a661a2249bc205172a07ac596869904c609a42f08b908b831a6434b81a9079615e42a7441d840a107470d8b94883b08140f581fd040210745b783c7079a2cb45af86990d2e0d541ad81a90cfe162c181831d126e153c2a885730aee2e3c5c986470b822e4442b8b2d0606162c03681cd0e121d5c69d86868b8309a42e08df4926f2cb4181835f06aa16641418b9104d2108449b441d879a2cb45af869906be13cc34b836109d20d54272835b035215e420e8dd30a9e2e5418e859906060a0c5c88269126d2e665cc8f1516e53c2e78589ab17353dae2c0858316511d8613487609ed339343088f19166a3bdc5944f6796fe2dbc2048a709ecb155c2aa8b789d1f155c2038e8e9ebf163c2cd82129eb3160c2d54f5580c612cc1fa4e398a460e8471c86050dee061218bc357062d09be083826f1d2d08f6064823c9ea7049c71d832b09391dfe2c6877e9e5b0dec79683c49ea30d441e24dd79bae0f6a7a7c3810d4d3d36285817a9d93352c76481829e971dbc76487409e930e045c04e758a0639d2489c36b1225069601a81a495830b04560435d86ba01442e7834b04b9316e0378c5a90370dd440d4b61870a2cac5b082f89e8f0e7449a4f0d879a06ac7864f458036046a7a1c37502e1244e1ba89129e7f129c17a4f3b872a1d0279cc0751d013cde072855e9e6703b40758ba49e63004c00480b29e5f16842a7436d889a0db2796c34f068a0bca795c01b001a02da792c0f902353c760d48f1c9e47145c356491386f2244a242cde5042d0aee15d848484e7058c1394f1d835a096278dc5730bf13c3e2e7805091d30a4c4744f0d8b423a4a784c68513d13c1e1d283a71bc93bfe5d880eb18010ae615c8efe8f8f14dc3e34f018bc617a41f54eff86b60aec6fe4abb870a2d8417a82f303522caa42dc51508a11f060d481ab042919ae0d487c0809f06fc027443f8a6610fa242c66b0909128e0058009019d127e251849e8f8306ac107420b8f82082a1b6c57115750b861b5836906da216a16bc2e105ad3bf61ab834905f13bee29f848e90ab028442a4943851e250a584cdc116120d8a773c53f0a6619ca597c2f50c9608fc5974ab580262ad26acc54b0a7219e26abcd570d5e3562138c21d04e138de2878e370d513b8e094849d0e813b8615a86c8970b05845c24edf825236b2503c37f140d2e1628b8b849b9b159c6e64edd8aee19d276dc33706720b0a2c2cbaf0b0a153a767c573038d3b361958c989aa306ec6a84ec388063c9a760c31506753ace01d8e769d57002c00480d09ca7006c00a80ce8ca336cc32884f68b0b161400f80ce9c630ad4097c39b025d37e62878ddc8e0b0dc427f870495c70e2457146b3873a1aca562c3a115892a260828a88867f0e742918127067e060a6fac1a71e1207326f7c0470d21376624484f69ba716747294dc98ea212d26dcc03f1c8d367e0858da28d9308741b786c89a2b17b45484d0f86e61a82685c53f1d5528ee51d84711449330e19582d49957002c6554cb59b8a1e2a5c6cb8d153532c61c58362995b06f412d4ca58aea19e2614c5b91c612f0612b85c30ae617ca104c57504112ebe00e8017019d2dae04a8432968f006c00a80d2861b0cac1864b3f9ba61dba46fc371020a237c3b74b1f8caa122c1614ac9853a074c1d58dca9583123432b4abd8036003405a4aa386560b42359c51d0d652a2608588908b0f0e2c2c34a7f835206ac10840af837602bc12d4a7b85520df45064a3d8bd21a920a8c0db02a126063778980944f007400780b2858f084416382169437374c0b54a1187021aa2506c3a5140f0cdc1e249eb8b26) (ReplayFast.packedGroup 6 0x1f0a0afc06d03fe057c133841d0ff11d6e2538672883b057c357815f00da099c20e875b00ae105c3bc475b8afe185c3a2875b16622bec59a85530ffe16ac3b48e4d0b121f323ffc40f0f9b0c14594475b8c2e1d142bf80571cda18443b4814d161a2c2c757840f060a2c123a2c6990d2a1d12182c6990f99099e0ff800114e2297452b83050ffe1fec53c859914da099c3ad47ff9d3a18443b480610b0600043bc85a70806155c2aa8a6914fa129c0f947fb8d321a5430b861914ea1d16126870e860b3a7430887690b06000434c86970352170453485571d1e169c5368617079a153c2b98a750c32182c53c415f80da07fc1ad83550636000434b815f060a2a0425fc59d097d0c1620e87450b3a0c123a2c057079a1a6434b81a90b82153c2a887450ff212fc6598b108ff3053458347458d2e1d1425f8b948e8b1a5c20a8b7b097f12fc349415f86b60d5418d800102be1a5c3a2868b15011d160a686970d162c420afc00102be297420ec14d15f5057e000815f0b2e2a04182c14d1621057e000805500da07fc1ad83550636168c0af830114ae2c1c3468b05081e14cc2bd86970d2a12c41f987450e8e376c3b889ab161e19cc25384911606155c769415f8af607fc0008f1f0e161d1c34684b102be00041f9840304ce103c5838f67029607cc2548aee84cf100c0008a7114ae101c0a58a6914a612a40f942458aa618642d3415f960a0534536406d86b60d5418d800106be13a4277821700da057c2bd85b30b6a163c2c98283098e09145b48b3916b22c445d0830104cd091602a835f06aa0a0c1ad831b083a1fe418282450ff626b457d47fb86061d6c4d7893d0bfe2c323fcc35f06aa0a0c5a28b29170e1d5e1818266860b0d7c1aa82830eae2bec59a8305096624f42ff89c68eaf39b4181870b0e8e1d5c586893d04d22bfa3abc30309663d544e3814b0bfa3b14579441d86be0d54141835b06362cf45918b0116ba2d9418484b3083909161ad835506360d3434383c5048a1c24532840916b51c2618186950883269c35c89d2848b0d341aa83c506b60c6c2208b5c82bf06a41ad83550636000410b856d00da1a6434b85c10a9e085c1e6835b06aa0c6c122815f0d0e1c243a1ca81171610245bd470990060c0c1848b008d0f29745948409164d09161e6835b06aa0c6c1a684030b7a072c1e2824516422bec59c83b7060a1fe2122c2450cb70c0c401424596b22c4418086310ffd072e5918b0116ba1d6c5b4415f89d213bc1e684c706b60d5418d87fb103e1a145b48b3906022c42036c6970b221a2a000c1eb03fa0804000815f03960914036444186be0d541418b4516522c145c3830104d20edc49a42458806386c12281f30952102c5ae865b160909161ad8355063609142038b03164e2d6c1808b41164e0d7c34b83551b860a0c5bb826784d224f2122cf6b048901b60e5815f0002100c10081eb00da1104133424596ba2d145948b0516da09142ab8742888313a427784c7007e0d341ad857903e60f9c750849109520bd40e38ae308822da4588814b15ed11061a6835b05ea0d5418d844116462c045ae8ae7061212cc4ba810510e111067b5844115f62ca45708b37060a12cc166897488830c0c2208b0f15be2c142aa82cd0c8e1e0c7634441848a1c243ab84410966196e0a58aec88830c0c34a814b139625d4343865b15e91076134893a859715e44614267881610445b6415f8002057c10281fd169208045af83b7040a07ac596820116be2c1c180835506be07f401f800108060d6c18d873d05022d245698267069a0f1449a406d800201b42018c8c84d71a6479341cb8002057e2018db880030814000815f03962dfa0afc001040a1074308820116be07ac59681fd169209ac5838e4d00ca16341178ec70efe34f40af826305fa11042588ead1721072e0008205083a18441008b5f03d62cb40fe8b4904d62c1c34b82cb15a6099c02e815f039639b42bd82fd151e2e52165c20503d607f41008001169210743088b5f165a09ac5838e331be909ae34c806119520c0469e857b0396215c5c84001883a3934308820103fa07ac1aa835b184e000418d826b1e32160c1658b01156e23fc58883031d8e073458282690842355458648ff9c362c14032822f0efe34f413184b11d5a2c32165c5830d3201846548e9d039e34f45b28b6904c61782135c1eb06b60d54100800106361074726869715f609ac7b58b2900c616241f98e65167212c4349859708c22cd2135c03f00da1084043400183d607f4100841d184e328c3b58ddb000215ec2c1826b1ed500060f581fd0402107461386110d2e00041658f19039e3c7c13182fd088223fc686c59d151f131434948ff9c9a184469e8f1f05fa073c1318f1909e61a5c27484e509de23fc34985970ebe385a47fc4b107e61d7c567444185fa0804220877b8ebe2b1a220c41d0c2239b43af8adc859700040f581fd040210746138e4d06aa0d6c6868b2907e612c4220877b063a0b2a3bdc69906be0d542cb8f150c2911067b48e2d157d0b2e0f582cb15c208040fe841d184e328c3b58ddb007e2ad46dc8425164e00dc3bd845f14e62a3c598843504aa02da135c35b06aa07ac1008e1b063a0f3434c8697035217042a78b270aee2cdc4be8ae109820b2a000c26b1c3609ac0f581fd0402107461386110d32))) (q (q (ReplayFast.packedGroup 6 0x22634b815e800f00047478557080e01943b38a81078e160c0d38a43024a1dac3b487711bb6184472681cf1e3e0fcc7a0826305fa0bfc258851b1d5a29e439d84670c06293c39f806f1dae27f42408a4b011200cc0038f211ca213ec26f872d01e625f4324402981ae00042d28217039601b40148059081e048401785571d1e29543b58ddb15a9048620780590b022c9c0908b7b048a07442d64245881e01642c087690c2239340e78f1f07e6098c17e84b11d5a2ddc39d81471595048676a8e5b048900a606b80010b4a085c0e5806d035200a4593805702423b543088769082e09162c1877903a33abc30b874516e504865b6869716f60484262859d1e0a1544349840305fa0742014c1cb00da155c20a8245049a00a46ed876b0b563d647b58e33167100a603681cb048a093420a802904ce09d459b897d15c109d620a85570d2e015c0e882fd029e343457640298aae00bc20a8e51086a3b4c248806d0396091412686990d2a012407a827500ae074417e811f023607040dc85f91aa62e0c0ba8029154109d607a80490d3213cc1b084e909ca06a45948b39079a374c0e0811e849b10542ab835506b619fc2bf831d0b561dac3b48ddb0c223b545948b3700ee25f457084c11c31091620a85570d2e1a542bb82450afe16ac3b587691bb618447698ed5092209d2122c577082a155c34c84f30d2e0d8427484e50d2a06a412283cd0a9e374c2bd85ab0ed6376c769826709220bbc33d4245882a155c34b869516523d643b58ddb1da6124433941218d3213cc1b084e909ca2dec5b683cd1ba5035e1228121081e01642bc80010b4a085c0e5806d0d2e1a5412682cb01ae2cdc25382758cf60bbc18240d78b82165c59c857b0af2013427984e50aaa26ac323876b0ed21df47268e65094a0fac2318abf04ea01bc76b80d70c6a115a252c4910952198c1668ae0859701642bc8b3505962cdc2aa8788860b053c57042cb8d2e1a543ad424d824209142e08579039601b434b8695049a165c261875b0b8215ec16584a5081e1cec18289ab0ed2316c0a78ab2860b053c57a42cb8b8215ec2bc804d01ea12a41f5840f05961da44d58b9f0c3603a426d8aad089a2e6a165c6111c9a3b1c7338f3505fa11840a1806f15b109361228121081e01641f685c10af600042d28217039601b42d1824d05962e8c4d587691c9a0fcc2588f3518b62b72165c5790d2e1a54253867b05de099e0a78af6849b103c02c87670ef2154c2aa86170e8a035c5cd829d1032099a090c2450af200042d2821703961a5c34a8a5d0eb601942e08001069a0d6c53e8555024207cc24884a914a6036416688250556093453a82cb150239b4323878285971a542cb8a790ff61a744d0412180ca100c3b38a810242165c53c42458002091453685c10b3229e4274857903520f2c272869909e60d846e986af150109162e080010b4a085c34a824505962e0c126843f089a03a455042cb848a072c00085a5042e0d341ad82cb083207cc25380d9104a0934133424580da091403b8620848b154c0e580010b4a085c18285c10af601b45948057097e2e2c12287690c223c7c17e8eba848b17042bd8553097e2e2c2cb8245170d12fe3b98ed4860b170430b8745060a2ca45c180570aa618645c3859717161d9c20181f30952053c57643058b82166418282cb094b053c57943058c320b2c133c14f15e1072e036800106aa0d6c5328b2304ce2d6c2e085fd16ba072c2c98599063a085c5af8b65097e17042cc8b650b262d7c2bd8057060a1292310c4c108320fea252c5c10b262d7c20b84a48bfb099c5ad85c10bfa2d7c2c8858f16d21abc5b245fd84ce2d6c2e0857b00022994591805700da169420782170c4212943b486111c9a073c79a8263158e01bc76b80e9153112962e0857b0d2a16a42aa8b67094e3b9a133cb230002099c5ae85fd042e2d7c2ab800114ca10242c6802f00ae188425285a88c43185c3a2862116c517f60008a6504ce2d742048b2306be0d540d481ff0ada2cf43bd85b30b6a163c1418b6504d21d842fe894a8ef72cf4591869906be1a5c1aa854f0ef60a0c5b282690ec21f642fe85bd0fc51dee741841d8b7a208a133c6990d2e06a41e6826716be15b44f54267964601b40008a6503962da42c5835b06aa0c741e685a5082a085c133859916ca107479e84bf8c2e18643a28b62883b015c182c7690c22073c52682630ef5099e0008a65005e1a6434b81a90a9e15cc0e08b63060a1dac6ed845e83971a5c262815f8b3a1a22036c0010d2e0d541ad831b00da07fc0af8a6516462d7c580858303962da420e87c316b6099c3e684bf16b9099e34b8f3d0c2e1d146e1826716c51f362c1805713061da23e1c5c10b2e2d9427481a90796139434c84f306c215e46e98b5d03fe2d7c34b86950f9a2d9c3e181b91db91f362aa81208f8720941a6869506b620642538b2e883b10542078b5b16ba16742e041cb8002057c5328b23160201b40ff8b5f069a0d6c74e86110ed2072c20e8403082a103c5ad8b5d0596209479f81f2883b06cc5b3881902922b9a182c6970d2a10540d98edd16cd072e03681ff02be2d7c5918b011d3a18443b4858300022994155824d16c6072c2078b5d060a09145b241cb8aa62c8c5808e9d0c221da433f8583039616a418282678c322d92014c0290aa6) (ReplayFast.packedGroup 6 0x299434c8697069a0d540d480630b123d041f98a810962167c349854f078a074c1db80890fae181453c4003800e07b400080e114e203cc534855701ce16040f38a6103d229941e48697069a0d5434a85330ae615dc0e181c114ea29f478586250ed6376c4be8a53000a0fcc258800314ae16245408693078a074c1db86d7011218ec4f940039bb625f4529877d024203d4540811f0c8e124432f83d51e421744001873e800b160403180050052295a079c0e7000e07b400080e114e216040f38a610d321a5c1e585790b8218bc72f81d703b6167c53c8a810b5a1da47268ef70b12293c52b8461046e0fba073c00703da00040708a7107da3962070c0e1000e079c0f6806c81c3001c0f386990d2e103c07083cb0af2397c07385ad0c5e186c5a840e781ce001c07085c103b6075c34c86970af20f2c72f840f0b0201643b48e4d1cca1f14258846108c6053456c81471619039e00380e10d321a5c2bc83cb1cbe103c2c0805903d2079c59e8b650c3a16b43b48e4d08c23992070c40f0b02001c0f481e701e6069c59e8b5b16ce06cc0df81b90c5a00bc3b58ddb14e610d407380e115321a4456341a781e6103c2c08059034e00bc0e68a47029e072a060c4c3018107360d982ef005e103c2c08059029e29140e5ce8f14aa1dac3b48ddb1c9a03c453987c509f606de23f849b085a146c3c641b38d2e1a5476e41a781e62de40a7814d15d62c0c2558e0682431a5c2cf83190d2503ce207858100b2001c0f481e701e626ac3b48e4d0f8a39942588b5b0d32053c0a68aeb16061cbc03a80f51d02050c528895703b62b2c30a846916ed03ce2078059005e296478940c18d2e01762cf8688800f000402e8a5d000e07ec0768b2081131a6430a405d8112000402e80070b0607ec53080c10ed2184478c8a4f02420bf40798a811d3a1c0c52b4121839a3b1c131826914da09ac53c40f381e60bf418a83f914ad03ce34b81b71b8629b46848a7881830174000800703f6298404485830c5e169c2aa81cb14f9017600381cb0112017430887690182103c00381fb034e07cc07980e70b061a6434a8f650b52185c09081b3155a07fc5cd41218112017430887690182103c2c185a90c2e015c00381fb034e07cc24980f30e16039c3a3877f09620484122868d0b2e0cd45cc84491555091634c869500a62abc0ffc2550e1d048634c860b02422e820f9c40f039607fa0d3c0890182103c02e86110ed2001c0fd81f3034e07fe7898b54834f022402e86110ed203042078ca3011103c62ab84151da5030602e86110ed202242c1800703f6072c06085c101e2154c2aa8b5517122e6c073841908962ab2078c4170b5218bc49b40c1800e072c02e86110ed21c1c6ed808903f63d9420b85830b5203043178b408183160c2d4802f08ee29ca04ec2550bf101760448417000e07ec044805d01da160c02b8f1f05fa0ff40d38b4103962d5404e81b316b206dc7898b44813b155c01783c70ed6376c5398ed312fa10d42488ae500920b9c08f80f10d8a030404e8ac31d3e2a4a0e5c6970d2a072a02ec089000e07ec34c84f30d2e0d8427484e50d2a06a41e5857901da01740ff8dd316b206cc0e58b5483ff01745a28f1316aa07ce2bc86970d2a0ba4253867a80bb17042c180571e3e0bf43b48e4d03e62d442cc8597168a2d647a08e9d15fe01742318ac283e7293456187691c9a15e41e5858300ae3c7c17e83fd04c61a64279836109d213940d4875f15fe3a740968b590f8a374c5a241cb85d23b72079c62509b502260038203000229c40fd806d81da2d2202ece4d0efe12c47524029892239fa003c0290112001c0e5806d0d321a5c0d480f30b822dbc1e3805d079a153c2a885730aee06f45c78b9303e6131434441f3965a069c1aa869506b60c745ca858b06063b54323870d13a624142e9853080bb00a400380f30b822cb40008b7f1ece0174090c6970d121a2c25882fd024103ce044800700522cb4036854100ba16742cb84c30d1a03cc55280db15a6061c0e8ce2b14a103ce5c88b7f01e62b4c206873a81e701140d4806f011a009409b8e2a80bb001c0148b2d0002085c0e5835506b60c745ca830300ba0abc384405d8d2a274435a89d28053072c00081ff00ba16cc2c885b5005203ca0afc9b1065a275a079c69514161ad45044029835215b401480f303e60d6c1aa831d069a0f1476284a705ea07443848b2115c2057c59b41d196b22bdc5d1815f876e0b344bf40f386b60d5418e834d0d0e1d0c1e2870880bb06a42b680290112072c03686990d2e0d541ad85c10a9e017459480f3063a196c5c5405d80ba102420e869510a21ad442540f38d2e03ca090cef50efd017634b805d01e62dea02ec05d164d022600381cb00da00040d48a7103fe15b40448a5d14c20d7c1aa835b0b22163c18e8a8105061d5c53c40898d321a5c2a78089150203ce261868881af0f14402408994ba01761aa835b0cfe0c0c18e880280531a6434b83cd13d5001e0e5806d00020d541ad85a5042e035c0148a5d14d2160c2ab800714da022402e8a4f1c660c74540830301e63d642d384030ff6355453c40f38b061da430881cd04c613040a340898002001c53685830d2e02243b486111cda3c7c54082fd1a190226000800714da01dc2ab85830982022454087670b4e100c3fd83ff14f1)) (q (ReplayFast.packedGroup 6 0x5b20d3c00704ba09640468dfa81c30d5c1a482f081af302c2058c0c80d7001c13280dc8023003447a40078022211c00383328023004407080070a5606cc0cd401f8956229a008c20b000f01ac003884701ae007c15680070022072c2f58f491e9e0b441be822105d2243a0a3c2af141901ae003806b108d03061d1874080d71aec425401f800e211c1e58147003e0f3c229851301ad007e0a38007108e069c00f4023855e190200fc011003e02cc1e781470796216c2a385390bea001c03582a3079e051c1e5885b0a8e14e42fa80c105220dfc003806b141a008a0d3cf4901ad051e003823d108d030600388470d2a035a04ec581060900a61af82fe800f14b400340198816105c6094007813a065c00c801f0a5603440608db3106e00a404e83cd000e2e1a060c01f0032034441b809d079a2a1204ec147108e02740cc80c10d36082a060c147108e0274060852b036503060d38816813b051c4238e83079e0f2c04e85070182114c2f688b88417069c409409d90620f441b7809d028e211c74185470a7200441e5801f0a5a14ac05a83c90bf2082c6d980a107962aa421d8a9c87a30dbc04e8147108e3a0c008801f0a5a14ac05a83d107930ab41e443d18f62151c29c83cb0bf21e8410585d501462aa46d9409d813a0f443d2850506de20ca1e8c09d0a02140c1b787b0813b0274403846b10110f2600c80dd1b660f1e1a6835f0002095a1b7c147108e14ac2968e830032004400f86951a0636cc05d834b01ba18d46ee409d828e0dbc418836b08e613ac37186e70e9a0274411428988fe041c144409d82b6211c266809d1082041c28e847f05130a24394436f8f4a11ac3d34147828e08f21b0cc35087a33920e0c37b03810cce35f8812828f3a0c0a380d6860b155c01c878685ff000412c429f820e39d2073c29f01cd0b8e74b810707b10b461c582670bd637e46ac42cd82163d4a148c1610a2a36ca13ac50d095d08f623a846f104d045e15a88de8047064c1d381610046152c15183c506723b6c1b1821b0a321f4c3de88030fea05741cd8e3b056a0dbc08b406b8fce01ac2c387d303261ef40e5884b052208f441b412187760d8a035c1cb1aba145c1c681610d2a151c29c85f7055204840bd824904aa150429c801904ea0f141d28df100d6083c165c4290b7d09d6011854b07763b6c1b1426b96ae0f12090c1cb1aba151c29c85f70552229c1c681750a72008c2a584ab05c637dc09041cb855e229c6ae85eb071a145c0e5817b10321504135885f078a0e9477885bd00d509ae453838d0a2e072c0bd85390a960b8a134c5e91ab9099e1c585eb0d4d09361c58c5e828f144c0a342459e7604a424e4237851a032610e80c915d107fe0938ecc83e717ac6b241dd8db20b420e6c52102ba11fc37c8f3a8397004400f8f49172e02da0e1c38d02f507061998cea83671a540b085171b65069e35c8850828f0f3c1e58da081c3142434a83cf07a20382090cf5104ad03ce14f8dd481c3058c07040f19af2351411c8c7081cf0e9c72b40e18a4e13da06bc6b710a103062838e0c813b211c267883c81131b9c3a6849880f3125c1ed406d8a6614f42fb40638ab216a202fc509142100a6231846115b1001e2328ace800b166c30a400380be118c7a04001800e00142018ea3000a000c00381ed000229b420b8b7e800b06a400380290aee022400181e7168a03b40024029800a001c0f481e703da06a40148063013a168404485c10aa201e403686230b521dac6ed80c116b60534581407980f2388204ec0630b9e00a40028003000e07a40f381ed16ba2dfc5a28f0b0ed6376c0a68b05029e2bb404e8b6d018300bc22f409d89e613942548cdd1d7a115a031c0050006001c0f4835f09e606a403183cb009a15e42e0808903b607745ae814d160a053c57684a9017a03d46f68ebd1c46373c55d406380c600a4002800703d2079c04e8573038607045b18b73169a2e6c785876b1bb603c44be814d09222bc473f8b0a813b018c01480050006001c0f386990d2a06a40448b4517122db431789ab005e1a3c3b58aa11bb6390c21a809d1705022634c8697079a3cba031c003000e07b434c869703522dfc5c783cd0b420222014c0050006001c0f481e703da1a6434b81a90af61704014806316fe2e3c1e680898ae6153a031c00703da079c0f48003000a15ec2e08001035200a434c8697069a0d542bf8063011215cc2a783cd16ba10ac06b408996c6014c0a680c11615018e001800703ce1a64279836109d213940d48b4516b22d341e685731ba500a601486290c462d22014c02916b62dbc5b6857f16f6053458184c5024100a62bd852f005e10ec7288ddb0ed616b45af8b7f00f205346a48b06800b000c00381e703da000434c84f30d2e13940d48a7114c229b41e685a10b82153c53485510ae615dc0de81c114ea29f431285ad0ed61dd46ed845108760f5400286d70bad001634a8a1f0cba174c47b400381ce001c0f6800101c229c42c081e714c203cc534855707e206a434b86990006000400380e103da29c4073800514ae00a4031854f0046007c03a8d430286293c0e98ef7011229e2031c1d703b6166c53c8ef7028e293a014c5810d321a5c25883f300be293c014854f03b61c0a014c01f1a85001600180e7000e07b400080e114e216040f38a6103d2) (ReplayFast.packedGroup 6 0xb441c581af0352007412f851307760ef41d383a50eaa14642a880cf14763b6425f86bb0042005c09e89d10f720c1c0ff87f084bf0b441c581af035a06a41d485eb04be357427442d1801e007416880b309ca11ec05b8177035e2e041d4c3a9147511ee1de80ba819f005c00e818d019d0b4623d82d1035e137c2608a3a89bf11ec16881af075213062608b8088f706bc2898519077a13940ce43078a5e1ee2168c6950a9214ec0a882d1060e0e0428983bd1b82139c6b285f7054e2ebc5244307860e11ea260c38d034511ee0d781a0860f0b440a88549035606a423d84e501ba0eb41838215098a229a23dc1af03450ea635f86bb10190c1e3db8d5c85a305440d781ab001e008410383a9105e11d407787cf0fde046405184e5071e0ef440581a1065e0eb40c483af189e319c54a87c90ffa1f7c18382d0875305440d780dd098220ac1d4847a898311d423b884307530abc0d1423986e213aa0d7c6950a1206bc0b0838d0982340c2808b8102f6229c6ae823902a218dc1d482070abe005c2928e9b09bd0ea60d5800f004206a475a8214847306bc2608d03032a08e4272838f075220043dd87d113023502260c4c104711316175833a847306bc0cc8810835f08e440881ad0d2a0e040d784e90a320ef41b184f500be065c26285090a9e0a8c2298baf1d422922262c4e9098a0abc28c44c584722042194c38704e508e61d98239070e131419383290aee066a194c80106521fca2bcc7e5158a1eea262c4c11a06131414b87d0898b08e41c383650982340c1cb83b90e661b943d687f3020a13122bbc3450a8606ac2a681af063a0c6c09d86888473130468181510d2a14241d984c11a0637743cf8dc1071e2e0430b828b0c6e3c0c29383ad0752157c3e0833b0e721eb411c87d08abf152400780170042153400e8087099a133c247845a8a9f152429d88c1055217da28cc1ad03520e0412b80ba8a27058c34a854e89831af4424447b88ea11ec41644bf835e06a41c182f087530cb44004391866a12fa1a0c6b9109d0a3614683b884730dac40d83b90e661b947538839170220a20e1c513147905460e18239098214641d4832702a105fe04f816a82a3040c3e8880106d20a5c1a083910e621ccc39a86ef0dca1b7c26281750aee200400b8021027a1eec0938c4d02a205fa262c4c502d61eb21d4c5190386130411c8327017606bc0d483a9070e0be433887d1100220ec1a087310e661cd437786e50dbe3a9c3d6855f0aef065435f80ee8abf20040d087bb024e2514725883f099a20821d4c84f03860c9c11c85190fa220041a087310e661bbc3728a770f5a1b0442281950751151e2a1853b0356003c00b81a9010e16fc1094531870a3d3228cc0bb1021130611c81c301760cea1d4c7bb164a20d211cc0bb0472204211ec5190a8e1fb211cc1c3066a0c9c05d87d1052e08e411e87bb072a1f2439887bb072a1bbc54d8834847b0eb40ca84e50982211211cc7f3001e008400e80b3098a1eb408c81051871070e335857914fd037628b81c2817702ec19c80dc836708e442740dd8cd602ec2bc80dc81771f4405d83a5074e0ea41c787f30f7620043f2815d056a1b243788ac4817706cc05d82398d6e211205dc0bb0d2a213a0d9c7d1047202ec007801d0a62066405981b30b9e157c3f981a90f5a027c363823d1515157e34a87f70f5e027c0828a86847302ec1a68e6881bb0ce453f40bb801e06b400b81af003a08e41c084e506c6014406e85cf0d5602ea11cc7d10abe0dfc1bd8577144e14ec2a681a90cea08e434e884e8473164411c82351a991646632823318e9157e0d681af0abe0d8a2c4c84f0b121fca2c5c4110f0d162632e883a8aef01446e085770af20efc53f4579801e005c7794577877e19aa2afc00f002e00740b080b301b9154e0d681af06fa3c7478783628aa317c41c58f1c8a9f0ea41c08dc08a970df400781ad035200741568a8d1e39151e08287a88a431ae429045418f5e1ad43d5453d902a1ad440645398be63c72298c00f0042066408c452f81861f82097c685025d0c36342830c8a431af44264519820e042c3d14501801e00746818b81016d13a6007801d0166161c33744e582c21a541c68dc089bf150c0d5854d0d120c8226dc345063513163d6809f0fa1130640886c1109d0c3615a830c897f074c71244a98abe3cdc79943ef850e0fbc14044a58026002405a449d8be22a42249cdaf001a391a129cda304a61d02240c3870d5111a6094874884a71d343794247848e094c1b141238b2e37742e1812288cf01cc1fd445f8b8616641994451808e0db41f585750d5910b62e280910865001e0038b60883b001c584441b800e38da20ac007165504de003813684a3001c1284407800e27121ffc00715f90ff60038ab887e3001c3d943ef800e106a1f2c0071ab50f6e0038a5e87ab001c53143d1800e38fa1e7c0071c090f360038e928797001c6f94115800e04521e4c0071cdd0dbe0038e5e8247001c0914333800e153a012c007004909ae1bd826a80c716340328a5b14b2018a182c04107c90bfe003866b185106ce00081b3162a2a4c11c8b4c85a31b2439942919cb229c42068b7e84cb23ac06288a2847b0b3c54342218b02018a105c59b039709f430a41b38002072c0d98b1c839708cc1188aa8836708d4545416d820e))))) (q (q (q (ReplayFast.packedGroup 6 0x3722bcc11f0042029c06e44b78a9e12dc08f45698912195a22dc01b0916116a2a1c3891aa102ae05380aa857b17bc33c41af857a06ba28cc21f0542095a23ac46f08ea283a25fc65d11610b1e71780dc847b0d442118519114e145c6b2854307020b1c42f84bf054e3d240f98f2b0bb206640b08695141a0eec04780b700760a9c26884d5047a16f40eb8212858f108c1a885191e92145c0f985431e563594453819902c209241c08695055e283416383bb87760ce468842c7855e176426884d50e7208f42de82c70b3619022a7c0150012047a2a1c351084603740cc8e2f114d1466211819914761aec51b44a782a218fa211c3510a9e14242b485890bd21a9468184230516150c321863f07fa05442de866709a5108e1a8854f0ad216242848d030bd209a43528b81070e0d944f48519094e133c30984230136225c1cb83b90e661b940b585790b21108e22b8455085e108c3218639054a1852253c51909a6129c22a809b112e0e5c1dc87330dca05ac082899a8b23041447d4589944611ac50b4063807215940314585865e041469b4579813e1ed40b58105132515a651b86bd13d103ee07d82808aa33904652454f946a1afc4f4454d857a0c92055c0ab0041152e2f785df0049150e2a188ef052624322a0c4f70caa123a29dcca71c910d461a88a388a330cbc4cd43e98d2e38a21afc51907d10d4635c825d8aa227a42a7853b04ba0d7c0cb889706a223744938a770dc61bbc4968a2287b73b4409f4351854e0df42f68351043e190c101825884bb14ec44b835f0a9e065c12e88dd124e29dc37186ef158a259a12ec19706fa0ab42f6863f0c86163c46e86150a9a172c454825d07b61bc21e7c2a3066e28341a387ca86bf285c1e7853b112e0d7c72486e30dde065c2bc88dc86bf285c72486e30dde065c1af85690a82152a1afce490dd21c4c1af89668a8315041be82ad141915e63cd8d41125a26f22b4c46b119d152e56288ee879f0f3c44b85690af2392437186ef0d6a236c6a0879b138d0f3e44b85690a961ad41e789648af31ad450a43cf958a1ad437883cf142915de10e828f048115a60cb853a8abf0ebc0c8435f851e08741af4553820e3b222a8c53b033227a22a7c6b5146d153606180c512a9152e35a88da816317b40588b1a83ff0a840ff4549816233ba2a3c2930726087453587c88a870a5c4a14541958a350449d453b8a7628d229ec127139114ee35b8a388a73067c1e5452f8a2e07ca290c5d501491466006848e81f703ec03a8142893b087c14e849c847b0e0411e45138b6e190a286c225026d14062448b1289eb14a408a819089d302a40568020895f15a42b3842c88a313dc1c58d5c8267122c099810f1ec50d4e1c6851708a20374025835307d615c4216445f813633c220dc42f0049105610a83c30425101e1b5832f1b6e1dba1f2c4ff020e022475343db8dca2c5a1eac0890fb50f466448e96879f1b947244295852a1afc14a86b713e90f360d581908797087c1a382bd04b211ec0228020877b0cac196897e86831424356433d933a28bc32e8a3e86670a7416f40f38bda03ca165c2cf0dfe06d2007c00f08bd048e0078122834f003c0d34007801e001a128c00f0ca108f6007841a838b003c20a41b3801e0cf209bc00f026d06b600782508357003c20341a9801e07120cfc00f07c9054600783da8233003c1ea4115801e0f42067c00f079d032600783cc8177003c1e5408b801e0452012c00f066500860078024803b1d9435440178c0a0322007c1ad002e0ef40a8800f09d206642a5400f877a054411585430a7606ac00780210a9a06a405d80cf0116083c10985bf0806046433a801c823306ac0d483bd0116083c1a0811881170ef40a880bb019e0d040d9808b02330ce440840cf877a152429d8389016214e2045c53b0a9a19d41de80bb0a8e100c0d981510456003c010801d803a02d41a08119086a141c408837d07763c74067844d09de12bc04540bb8176067a0d9c3bd0a8614ec0d581a9059608420d6c0170365022e29d854d0cea003c0108119035208f42c48cf3011633fa05dc3bd035a06a477680ba878318dc6ae40a5814a2d0c40e43bd877a0a9400b819f05460ef61de82a90782005c0cf43c185560ef600b84e9077a06641578a3b0d6e1aec42643bd802e13a41e087e5077a15242a1800f003a02cc28685410c1a13d46e085010faa213404f85ff15551406286850089eb005c29d85490a1a003c00e80b30a8615340b1858509ea140628086b71475143615784e88a0313a40cb87d10af22b6c3d644f58fd21f543d787bf013e030c54144e9802e0d0440844e7837a3aa2272c6410b86190a26fc217007e0842260c40513dd12fe1748448881f0af46be4221881e088223dc2a11b7d10b61c68f2287fb15a42b386a487e30034004814287df0eac1ab82bf07dd0ea62868ab0848f0004123416d89fe05b203cc03700f10c5e1a78316874b18cc6e6435186fa3a2a001c40b00050b461a882d08717111c2164029869a00a21bbc00116310d660008af884a302ac12841c5838a0fc219ec69517090ae61ac82b884770cf411d435f86ee29ba16bc00105ad0c1e1d28a0685a30d7c1fe425f857e195a0ffc21f1a2906be34a8cb0833f148429e40cf8aa602ea00bc1af0d2a0b441c580171b82067c1548552802f) (q (ReplayFast.packedGroup 6 0x12922f3c1a710f5159e2e587a7030e068c0c786650a5a0942252c3ab053a02d41ae821f159209640a883e906fa1e643d382bf0446066a183c4cf19b90a8635c8a0a84b3179c65640b5853a0ccc04680b502c20e2412c84a509ce0a8212cc0b5060e1e8a05ac0b506fa09644ee846b13c5096635c862f1455069e35c88a0816b0ccc046829d043e069c2528259008a02d2252c5cf0bce014415041a7853a2b2419981d3043e02342528abd1cee2d2c0d381bb0f16159c10946f7843e2f046df41858dee148c0c247a98ace1e2a3d3c6970d3200923d0c36b1b6e3a9a057c2ab0bda02ba2e0c2ab0b822d4c6da42738f4209cc4f847a5980203a4636473781c632f2146c73705190f2607280ed1785095e1c483c90156095a25fc4bf11cd09360ef824c8f471e8c35c86b513e11e8e52086bd13e91e8614d8297125d1e3628b8161114e3574309838b0f1909361268a3a8f3f077c4ce40ef83be03ba3c6ce41019d1e1e147890683c7077c0f1478383be25aa3bac1df14751a4e04182128543087c1d583e902a20a8410f83ab07d21dd40f08693033e096235dc54b1d5116de07c811e88df16dc06380c311a9077e0ef86bb08de28a23bfc855120d1afe6e486da83bf077c23786bf13c51df63af88968ef704a464b4687843a1a1a183c2a9060d1de6183819c8d830fa4067439387261b023bac2a11b9511d62dc84748cd719ac3b9c105021621e21e5c74b07951dc625886fe8ecf13fc74a45138bca144a1e5c4fd079506be1c0885e82cb05940d742c381fe0b0a1ddc3bf0775116e0b2845a803b1a5c00e42cb806a0b2a3b2c1d904291b06360886e8ec3104c60e46718ce227623afc68510e51d6e2e78051084d0bb628b8d5d0bb219ba130c2ed04c10e4e05083928eaf0dd45168f428eab00b40da4751888e18e2143c151050e1b24168474d884e190a2eec243004106a610f85c10bba06a232fc1bf1abd129e2d880c90a26129a03dc1d5010601ea0c5c16303150d5e0df88d901c103ee1ab80fa89eb3a8c32f4243844a3d6a099c3af0266090c0d5889909e911d62f2864283bf11d47a481de8e930a3c74646198c32190202ec05d1ca91c3629f89288587195416144df8422137c767441b8e1a3a5a1ccc03b1d09077615a839903b90f8622a8e2707c2106a3a2cc0d08223022332c3470cc91ace78882148d4b03d473044e38cc6138c359466d8b2e0092331c51d0cc517262e4836e8ccf143c352863f0cda199c0a8472f8e5e380226dc34709b51d0e6aa8e090c811c6e38d8e8c8247048c14246ab87561aaa2c4c38d0a2e358c2c442f3866a0bca39fc5e70c85119e33480ce85f7119c17d412f856a04ba39dcacd0675119e233872e835f087c1d581ae8e5f166475182848597158c165472d825a04a445a47299e56234409f470f8e1e219c08588848e1f041408389888e1b1c343714393813e240a1b3c32f06ce0ee2146c36907260a32386c7511b610a2637182890dcd19c63388876838b07140bd4709825a04a44594663825a1a146d8450d86fe051a144c74d02b60a2223dc48f003600547958662879719746cf402985420eb41c48163043e00a217ac6ef12d10a6619a8e5484e70a6448840a786ae0d2417a406b8a1a09ca014c02907d2179c0cf81511b4900a6150821f075a0e240b0847b04b200a4053806b06c60a0406683ca887310e424c46ff9e12269a37cc6351ab91bd60df8218844f172c11384328dd70cb443946d98092084a36bc37b06722322364c2a50c121bd2362c3ab1cc51b0605188528b6318242d846b7865a22f2356c32f1161089e11382828d57074c353cf5705bd1a4e000806a8d232094109468b8702051a343c15b0dd637aa33dc3a11dc119d605180a110b104f603a813c8b9b173421945b18b6219022e6c5cd06c517c61e485f08c770aac31d45d586e217521c1c3831a8d097634d825c861b0e7418645d786ce175a199c21f06650e461d5839080f3158403c458b8aae162a0d6c255035906a615281a8861b04b418641b3871a06ca338c81d121119be1c380bb0d5119ae083897a8cc7071406e4589838e012402280dc85c300ec2c4414585c2175c0a2465f8422323410b406b843e01aa32dc04107d51946709880f04b1192625785be83bf11bc0ef463b8bda2b4231bc08507be10aa317c46b143d18b6514846b143917be2f7895b018a22b2312c5b9004914e62cc85f483bf1adc515406b83be14e403583628a730afc0f085388c431224213461d812a374230dc42f0c29186615882168c1b06e40708db48adb064c06a440f883e103a242cea30ad9103e2108484826b04d4207456d8ada164c10b456d842e15b4107460b84263d7c6f846038552243a2ffc01b001a2d1c27a45f380e2019c10b44f189e217ca2fec187033903de0b280f68beb190427286148947394c251811e8be713bc58f83628be3008405580988bdf031c06188d2821b24cc4b1810d10c5175e1b9837110f90b4e1698d0e8bab0ad40828cc28adb15b42df45d3820a25e22e8c2c11af9172e2e48b6a8b5716ac1de89a6897f12fc46b45ab877a16aa2e0c1b9055636aa2dbc95d018a22ba2d5c32f12ed169e19689d28b3f25fc4fa865d13c9088e1c4816106c6088c10f86148b3b0e5c1d08f46879b0ebc1e64543843e0a742a145919d4635546e54589807a) (ReplayFast.packedGroup 6 0xaa40dc8f2c81e7025c219406b81e601ac4eb40f3894a1eec252815f141208ec48a8197118a0e8c156816f14160de42828a0102e22e3404d89f901e6141c2f6864308ae18fc2c7861a847705bc50583790a0a129404f8a01032e05c6462876302e105be11d816f110108ee0cc84a482df12940cb88c5074614240af8a0903e624547a489f906ea1e620afc471140101ae39082a100d62204134878a80d705a425287210542340c48a83690a120e5c18989f90fc20a5c275881b0a061ba4389806b129a1a1c052823b0b9e377c4c2406b8e420a9425287210542340c48a8695072e0ecc0b788c502c606544408297062627e440d8503064e101c0af8985056e0e1c36281d30f960d5c0354313894a1c841508d03122a0a5c04f839707660c4c2c2898482df1af43e886e30e420a843c587bd04d217a4440866702de280a3e8c6ef16e228023dec3b314121e2c18989848f77066444047b9820e3a4474b43139a720c4a3d7c3970f91077e0ef87bb0f5d1ec63d88d01080a33f23d8c40b0f611ede67180e519151ec62088cfa88bb35747a7845d03451e665c68a008f1727e42358a008e4f039464c46f7813e0e5c2c2469f88263012143c3af050d19760a381c88873140c3a5810708fe10e4393452380e60c8a1cac223097e0cf43c5819511250b3611186f7097d088e34f833d04460b3432e819911420dc474b86e30dde24b451542cd84460cf43c581991125088e2cf871b0d3e19742918223059a274a111c69f0cba167c3d88973065e0e543cc86f10dde1b94398816f0f92228449881ff04451ec61ca829306ce1cc43778799953628aa3c5ca330d3e0cf4282876f0dc61bbc35c859f032e12fc1d18a9b14411c6e35c8a328d3f15742cf899113461a7c4cb833d0e3621ac0cb8e97097e1d8e4a886e28e37066419e46f7832e0cf2297c99f14821974518430983921a6c14a4267861232620e4c2670a5e072233dccbd030e3462297c7750a1f09a41cdc62f08d61f4a0e4c1c903450d0e04b836285ab004c28b86951aba09a42ec88d10866037438d84f684cf072414a422d9c8e12a20e4c7d501de1dd40e4822d0a5e099c3cc852f1e9211ac3d8426783e613e413386591e920b543de846b0ded0b5659f85d4845b1dd47a4878a839308b40e4839e845b1dd47a4878b0eea3d2411687b708d61ee2116c79f06ea1dd47a481690fc602e40ad8381056a0cac082839b02d61b9c368871d05aa1964354850f023a30ec1e18c39045a0e741a141c98eea1d8c3ea81c901de148c7a4815d0f1638ec37886e50f061f4c3cf867b04721ecc29787aa8f171f44235878a839306bc19c852302fa06743e781c90f3d00f6013803d18022f540258049008630245f987ef176100f6013803b007a00fc0208c3b19ea33b467b87ef814215946eb8cae8bfb098c15183ab066e17f41a383c48bfb17f419b87ca8b9308947078099050237146e385c88fdb1fb4668840519a91fb6208840b199d1dde3bb89d08fb71f6c208840b1a451cb6094812d116d15d62ba872d13691fa635a88e68fcf041408588928ad314dc69d413f8ad22b0409f46a787561a9a3f2c37f11911f8e051809f0f611f861158675013e21fa2e1c5c3087e18523bfc6750efe027c43a47738cd61dcc43243138542275a0f2c21304320c4c0f246258b6618922e3cd9b0822364a15ec47308f2287200ec6a91bba007415e4115891214a408a80210b8e131a3ddc1070f751c8635e8a0880331c8420880188fb734a42028d24860f0c1c70945758e5a049c46343418aea0d02390c7210826101460c4721982a10346c8458586d6161238dc4830916047a240c509090117fe29183a31b5a060a122c32f021609121cfc7c103261eaa0b9c37502e609021cdc10514361f6a151c2a30f060a8c1cd847112b50e6e15182af055223cc4ac839b12e206640cb886111560dd404f892d0de21b943da816b12c2041439c899e873723cc0cb8959115624b437886e514ee0664430430b873e030c38d8a96849b04a409688ba83930cac093839b056a38ec37986df0e420c2c0e48e4b02ae01f425285170eea09342de82af0b12084a25bc3ad12da17fc25b47df86fa0ab45be47db856a041455147bf8f7e0cbc3ecc0ef0f3d15c62b585710c8510f6643843d1b2d06de1c386a90cb21f644f88a311452065c3ed815b09fe041c0db810709fe0e8c1298a36836f236c0db88ca8fb7066444f47d9899a1f5e3eb89ff08d627da3ebc4731439154e28f81290aa5077e0ef8a88867b077c19e478f83be1e3a3eac1df147d1f4e0ef8a188d87077c36147d183be26da3e7c1df13991f360ef89ce8f8b077c51747c383be28d23e0c1df11c11efe0ef89ec8f7b077c4c547bb83be26523dcc1df12411ede0ef891a8f67077c49547b183be221a3d7c1df10d11eb60ef88908f57077c44d479983be22323c5c1df137d1bde0ef898e8c5f077c512456783be238a252c1df14090d761ba817e837701dc034842a83570c1c21540b5853a02d41118ac90dee06ec1c4837d06ba087c6da81ab0665096e29584f683570d342e581d30336063c06581ab026e199409a824f023906ee56480b5053a088c0dd8cb504b5096663480eb1acd04d62cb85c7026a1a22111c29d016a0d7410f8ac90666074c1d587990c0e09640a887a7057e0fa4111837d0ace))) (q (q (ReplayFast.packedGroup 6 0x14d42194171820e27920b7c5a10b2a00620b1c6bd117d05164cf832f13e104ce1d18ee2824739141a083e6822b35740b740f19e223c5c14040e18bfa0b7a06bc65d0ee9033611580cb82d201ac0d180cb08e61f4a065cf4902d202043d9809f0faa06740658783051e1b54063862e81970e9c15780d703a60cdc2fe828106922322057c105020e23e204ec57107d501863f3855c807b027401e8527061100f6057809d00c211342f6803d00d6032c18483af032a3cc40208de903220e643ee40cb854a16c2057c061088e113c2f2803d00d6058c29482a5015d01562f2805501910276030844d088e113c2f685e50bd200f4035843502c6065c153809d0a5202be2d88055094d02760c982a700d6185c1d781e30d1a032c3ee803b073202cc1128e0f05020e940fa81eb015e362c6c1805b013a3622065cf31054e01e62d88de880c300f403582a515a101563d38dd880832ad41f880b2807b0ebc0b1840301c2033401e80d70a0e065c19d81a900820fec34684d3032a0aec02a80c907c23ba474280470032369c31240558c1216cc743404181ae00f40cb83af067634e40b181a90a4e0a9407080cd080610d426481330e86010410185b90b661e9c0308d9900f2015406580f1022a31841198c84822b08c411a8d60819711b449140798c42032202ac03d01ae065c1d780410b72100c264843501c20a94293833b1a7204cc066874300c23b140b181a9040607dc10684b1064e048c2068197075e058c1318efd05060544300818706ca015403c822f0b1a1c2c3a3846d07e901e608a8bf880c316cc2dc820303ee083419d82c5075e058c0d480cb04c6048c0308079080a103413b8bf517fa158c11787070dfa06d469f802701662eca03cc20d00c2051434f84130ac21e9c16283af02c62ffc5fb8039036a1bec38086111c2201e45ec82d901260b4460d85011a7a130c02a41459aee03b4609412389b219cc3268703098d01860308405081a305a030c7611b2501061d7840301c2033415280d70e8600f40cb833b0266058c0d4843504c6048c304827d04f20b5c1098399010e3bbc02087b108aa3afc0648601030e0b943ed80610b8e10142058d9480c3069437d87010c22384403c825900c2073c11785831b21048e152864081af0c240e4803d01de0c9c0be839f0f3e1414040876f020a0f6201ec03d01c202fc1d78163015e065c2d581a91a72065406b86eb10f5035e04080d708da278a06bc32d0b4e241414b8eb6815f03bc01fc7cf06561e7a01ec03d03921a6c06b82a501c2033420180871dd202bc0208455007e048c0a281f9074a1b34184414581d631ec2058c78807b0a9407080cd080600f401fce0909e900f628381970a4e035c03e82a501c203342018187032a021c7778ee9015e010401f845508a617a42f284ed007a048e6b784051ad900f609183510d1a134c24881710efa1bfc01e8105052e157415d893102a205120b8c0eb18f9051635c87711aae24441188c7c8247132426384d905ee051408ac1150d7221ec17189e4822b045414b8930822b279c171887c81af0a94070818f022a06540b880d7024505c606684030e85035e07680cd080629940758bb101ae04e4704874481af032c0668403075e058c02384451b3200842c8848b090e123406b856b06bd0456152840301c205c409181150d1a078c0768c10822b038406682a5031e0784201817101ae15ac0c380cb02c6083c2ca87a71d8a135c24183e3088a109c08a83e0841f15ac07783af041e20943c08ec51b9617440a84171819a05c20f0c403027205c67048ea3042d035e0b880d681c303840f08197080613520f0c0e108060ebc0b182a503c21efc2d581a9045907860708403054a0ebc0b181e1067606a4077822d8a4e06540c88ab507e202cc11641e181c2100c15282fb075e0c24293819109260ada070c2a501c106fe07180df176103860708195032609a414a41399bce30242068d7e81c30ebc2948b4f0d9204e4201872f02c6038425482910b720a1c3d38489088a0782070c3af169e049415681970272100c39782a1058e16ac69c8f29010e3ba40df80410cbe038422a86590502173c0fc87ed08da037c44786c714550b1e20182b71dd20b1c189c0e501d630aa163cc6d01be19ea15bc3c902450ab60be81c901de068c1cf87cf0f3e020419586d285430ebc5a7812502fa0c9c150833b032e07241cf879f01021b4a150c3af169e04e4201872f02c606a4150429180320a4425c874c85430ebc5a7813908060a84156808685430ebc09980ef0a0e2d3c0b184a9054202cc2188225050207dc14884bc855b00ec020820d0fda039406f8c6f080a31c2150c4a9008e07860f080ed01c6104c65f41e183c2039413bcc05080a300a0f0cbc7080a2f12091cc01081a35ba03bc0770645022e0d1808b054a0a82045c2a50bc60e3434d81c9075a058c34a808b02460fbc1b1822509520b8409b408b871a1a6c0e483ad02c6061c045827703c21b02150c1a30d360724150813b03a6022a150c1a3058e10b2045c1230196033434d81c9075a058c07786950a2e09a42c480dd044e063c04584f701f2008417088a71c8219e4257821282471a6c0e483ad0322068c270838d03a6048c353401988560064035423b867608420e2c385038905c620b840d1b0905be6ef811c82bf) (ReplayFast.packedGroup 6 0x68415780290ef106c61898404801f1904007801882bb03bc3cf803f0962078c3e08e310f9d045e08b839a82b72fbc07280eb19421c6462b41178eea07240d080ef022e1e7c1b9819d007e0abc571854903fe345408181b10f06086c3e781dd02ba1f0208bc1a101de00fc3ba81c903261f643d583711292056c28287cf0dc6045c1ce82b503621c9410d87df073505ee2c183408223159c01487cc81631fa447240ad815a0dfc0cc820c815b03b40c98199015a02c41cf81410f1e073c03e87750b7a190c07180e9192e31341f0844d1bdd02c60cc80ad01de073c0c980b1066e1e3c0a081110eea0aa403e85bd042603b4074864308923132088c0ad03260cdc0a081990f1e0aa40fb82f701da038c32082b1192d02c60cc80ad09a20aa40cc80ef015a073c03e80d703260bdc05885bd042e09440db814f007e02d40bd81110eba0c220dbc1b7034a17cc738425180fa05343c781b7034a02d40ec8e78822304440ba8a51095105ee0768ce301d205d462640ad815a066406b80ef02f60cf433b839f01da038c66240ad815a05ee26581ce815b0664077839f00fa064c26b825106fa14541bf819315c605ec0568e7100e21dd428985bd038e1052128c56d074e066407780d7067a135c1cf807d06fe064c0b082f70b7a0df450687e50c8619040e48eab064e173c2e5827904fa1e7c1ab84f1082a12ec0d880010892380c1b184f9056609421beccab0a9e03421abc5bd013a0062184c0e301da323a17bc1990ee9035e1bf869b0332035a172c54303aa008214ac095011a1e720bcc17911510a4623f83e484eb23f4492870510b108ce11989dc8447088c25f42658cea245c04f888284a70314061817d10ba253c49c8d4101421bc4372881d0c1e0994681846e83bf340c6d4417f865a2702070c06505c9032e01481950196268c49886f71141032e4fa8197005306840c98775055e03841cd81df03421dd4157817f01de064c3d580291e92032c2de83a907ba0bdc1fa84ed085e09d4386861482ff05fc0ef87b2841b051c3ba41df8342064c19b837d0c05068e302835682ff06840c987ab013e0dd419b85cf02fe1ba4389857705461e0c2fe81d30732243a0bfc7ab074a05fa0d0c1a30eea143c14a40298eea068434d82530f5608341bc80ef03be00a41578d4b0dda1e5c19e84d70d42173c5684253832600a20d0c0290d161f52019c4ff020e11fc28e815b02520e8c0608f4b08d2094c37886f30d021b943a586df0d9e05b424c8153096a10e42b0803305220b1c365866081170e8c2a94029834603bc0d08029052a037426885290f1900a60ba830901de068426884b7052a00a4045407380e600620f0c34303c1101663680df1979100e01b876b07ff376c37e8aa705a10e961d287aa87fb04e43c3434b86960d241a2821305ae085a1fdc5af1e310fd631e877487e70ab43eb43ef865a270a1f3c5bb055a16e42dd83e3837e28a21f0c6410a460062153c9db09fe21d2150c3e1054e0a8460643e198120a246c04343868613da1edc773023a167c67c43d9865a24121b5c36b06d221621e4c895020a0f064cc810710d902be057885882e305c443d43bb8d8e1ae443d43a5820a1f621d0c619036d0e7e157877487330d14775435f88c2118c66543578742031c3a48d6b0aed0d061818f1e8657076434940e1828e0d24070423584fe08d218bc46704ed0c46329868885270c4414b829311d90c46485828f12810c2e297829b0b3d0c0e30882ff8ed20b4a17dc0111e620f6a17bc4371636047211ac60704690b9677a82ba85b3192c33642d58d7224c2169c4030b510b462018f20858f100c72842bd88060fca15dc4031cc90ade20185ac80d711cc03542ad88f201aa153c41300d50a86208806a852310240354289882e01aa078cdff01e10a1e147830a82d305a433540fb869e03ea031c40b00c5057e19c815e850718cc3d44277890203ba133c4fb0511096619b83ba81f70c5c07d425186e60b4a113c095044d08de3d38250846b1e9c1ff42338d72287a107c22d041e08c635c8972845b1ae4515420f8d72181447382371261083627e85050f5904be6b986231ae1049e093812f19420c04666412f8606099a093ccb7197502063d189f1024e350437986cf0e7228c43318080824f267c4f8832d025e020651b832d0eea049c266806b010217fa0fcc21f06fa0e9c1b141e18b9a13da0e7c08100d506fe236806a836f0f2439b8c00834b1e940768efe817706fc7588c2a80db14241fe852b071a073c036841f0b2616fc176878d017504e614b88e88177107c2c98f4d0a9e3802036c1cf114e357428483fd0a561a5403684cd0b7a16d405d85f71a9e15142e2847b09ed02ee28488a71aba152c720838d034a14246ae85df0cde02ea079c4a3095101b60e784d300d614241fe852b00da0b8404380f30b660af2079cd5d0b7e17ac17682d480db01ac03683c1057901b60e7835300d601b4040813904ee0edc31881cf114e35741c681990a120ff429580f30cf214d40a28e410f1a10cc6558f4c81e7142433481b70bb20bfa05dccab086501b60e788a709a635741c681990a56142434a81e100da17642d980bb0c4a06cc19d84890c9e3904263831101e60d8a036c06d0c9107860358d030579073e4538d5d071a14ac34a84ab093e06961c58f4c831f)) (q (ReplayFast.packedGroup 6 0x21436c42b5887e1f1c34442b388ca3322158c0d50bde32642ba846b0e590aa648982e2854309b429e88dc853b224c4f28a33124a284c290896285370f644884295865e2772142c28310c6031c447428390b221ec2a3886284f7027c492426590e6027c482423d865e21aa0c2c3a3030a030210fc9a50d7226ea10dcbe701c6327a0eecbbd01d230920e4c77f065a0e4a0dec1d30be906be077845682f306d470a82d2828f037c0748bcc814717bc0e4406b80d6051c4f1812311a501ae0bc83b3141e01ac0ae821f014605b40cb8193084614740d789d913c2099c33841af8a3a283c510826716e905fe18b81ac828f05f4051819b04f605e40a3817f03260d420bfc3a30e821bc43728a2b1c92283a0bcc0a3111d051e051888f01e205b40f9892302da03c405181f304ca0e041ba8179035e051c19c817f0dc61bbc0608d41137a26cc0c9806a82ff13ac0b58105130d05e6078825103e609941c082af02fa0354254807d02f2051c0de417986ea22a40bc86f1051e1b94275894e8147028c0c9827a814704444f1823d02c205b41cb81dd1e761bc437787110e62283c35c8a2b0d2a065c1c68d5d1246173c051829706d21f2426e824106ce05fc4ad821b0d8a26420eec12f11a505b63168477141e11ac0ee416582ca0642044c47f020e05b427f808885030fc40a0812f017909ee0358a0e84bb0f04162810b0791096e6828d330292308a129c6430c8213942b8859b0f4e109c2fc42519e9207cc05c424f8d6a28aa126c665034908b62128304843f08b44f1420d8cca0cea101c0c1117d07fe4af85e103fd05fe0bf89e283ff257c002832083ef03c46ee411581e204520f6c6470595078e0f8831c83bf02cc05c8091035507762388a1c83af03bc0b38dba839f085410c82a51bc9072e0e580ed01d62ee20e5cc7501d2301a0e4cc3101d22f2a014c295005106f61298028836f077c01441ad9bc200a20d5c9fb005106966988028834306ac014419f8a6200a202fc05f005106767a68028832f340c01441958f3a00a20c9c4cd005105962938028825f06540144123832e00a208cc52d005103de285802881e3142401440ef8a0e00a2056c52b0051025668d80e51941021e34289d280df1a6434a879280db13dc12785b6803b00a400e850b0a86074c0ea806d03fe01bc29280871d72151434b80950992116c08f409580521a5c2a2852503fe0e242858f4d08b602aa043c02900de01b4681801d03aa150c1c484c9012a19dc56080ab023e3d32037c02900da07fc00e838900de14640f681eb060e03ba037c029003a01b4037819503a605040ea8389015600a46818087012b075c0cf8ea903da139c08c4087891a0b0432b8101095619da037c1d30d1901b6014801d03aa0a740e9854302220e2410f819502c216ac19d806f010e13b4277836304f617c4245806c810f00a40ca8111053a00740e981d703aa150c1c4850b010e3b2c35487a2810f00a419d85ab0712142c0b08087028237b42928f4d0f461a542284087805201b429284c7099a021c242406f805200740e98111067616ac0eb81d5053a0e2410f850b02c20d3c1ad82c300de03dc17280ab0b92025412d406f80520a742a18389032a3d34571806d099213340378087015a0a82036c0f108450076014812300da00740888389043e065414e85ab067604bc57181930ca205942648677039e30245ea8c0f07e6125c1ca416580522b8c0ca814102ca01ac2ba419380520cec2d584cd08460504136816597c203b468c412f80520074088833b0b560a7409181951dca0692091c02900da007408881950a860a7409184cd0106133c214833b0846050410881bd025e059465580d105090596014806d0cee065400e81410222108c19d85ab025e047c3468ac102a203c2097c029067616ac1c48f4d04aa190c0b28d19025e09320b2c6770616347c6c686290499048e14e854300da00740888389043e1cf40438285050200540b28ae302460cec01483891e9a06b432187a282cb00a41a780150a8601b400e8111023e132425084ab06761a3432b816507ce054470f4165853a08440de81510f45048e10282831d5101be1b68cdd1d5101b600e8111093a0cec037812300520b841c481610992133404380150a9e3d3403681ad1ab9048e0148111067616ac681819508460a74078c68d028203c46908d750e120a6c12640f182821bfc3bb826d05363462037c029003a044419d849d02c201b414e8216803b00a40c981650756058410f83890a16150c199806f003a00a40b2854306662b2424e829d0712340c0b0821f07560fa408b80f10ab60c840d0819d0712048a0d0c2030b1e1aea091c06702461faa0cec38904ae080c1008123805200640d5812280df00a40378a51099215e20ccce5b1b1d064e08880b503fe1e8a0aec4cf0051045e26480288223066401440ef9e220062056c3e70b7d00fe2dc873e805300a40ce81dd00521f040e4862f022e0e8c54d86f10dca00fc3d58a770f6500fe31781c90052068407783b3015a00fc3cf815d04ba1f3c19f810b0f8a132c0df40cd8396137a014c1a103261eac3ec817d022214143b786e70e3a1b8c38f869b00521dd408b80ef0f9e1ecc2ea830d067a1f0c26580cc8223072417e8029036e04420eec7750a1a06820dbc1a101ae067208bc1170eea) (ReplayFast.packedGroup 6 0x45202ec327025e0aac131815d0b7a01742108115023a20640bf85a1042904565d3814d1869017619382630b7a00640f8805d186a30dc6208c3d0aae066202ec12f067a098c0ae85bd023a04540bf86690c6a168c02e868c85db01ac23588cc83070abc0cd88a70cb2098c2de82d5117e0a8c19381830d6e08540ed82ec85470aac1cb82a285ab11fc399874b093613ec46641838d5a22fa0a9c33d055e108c155826302ba16f40be851f02520e8c0cd818301ba229c379810310321b7c3678ee302a60c9c03e8019042a0fb40e781db096a0bb423f8997065e279201dc33d054a0aac13185bd00760ad414f829d9a1618e2118c103018704cc0d3403b855e0a7409781a705560a74097833d055e108c152812904960a1c11880c30d5e098c2de8617087a00ec65042878462069c14382d4853f098c2de82b5184218e214ec263067a0abc21182a505560574133c29d0496179c14f851d04cd0cf60c98262851b0abc15581b482730a9415782ab123a04e46d4828d12a50cce2f481c31a7218e43098614835f10bc2ed81ae840b0814435431f8c6a12a2185c56508050af601b830a80cb019415e42eb854a129a171c06b1451022e045803285ab0b5448842a7823a0bac13b424183763a02107cc5d033e19da051c20f0b3e028a0b3c167068504e643a893f120e087409c877f06ea090438a86d10eae183c1ae82a713be1ce42e9413987fa04e449f4295852a2632151c7c911490a8618f8a3280a70a84029415b84da0b82029c15b055e0504346805311ca28a471c82a280a7189c30f862b00a634cc59d8d2e82b71a340a08d1b01da056a0f9c65b013a3374004860a822f045c50b408d8cee0f6c08e808d0aba33e42eb81f305c60e52113c6bf02ad05be2f481a5044e390203cc19300f103de07b81610ad208da062c0c50ef5015607b81610c721d444ea816f0032015420041c581ee071218fc6b913c90c76235823284bb1edc0ab87e704ba1b743728e4910d50c5e449896311ae14ec5194313810a020c010430d87561532185c56507fd0af672686110b1a0af2184c33502390c1e6048cf702923472174c2e904ed01860308772849b0cec33c824c856701ac1af82b31b0d05e62ac81788603118c76142bd9e3e04b415e41998b060c040cc83f880e71194035404380863d14059406780ce01ca0c0cedf03010ab615683e2852311fc27f8291020e0f544fa43058d72169a17bc3d10ecd01761d6805d063d08c6118894682c7058c472401f803e0372177c42300be0d42172cbd117e6052c5ee42e188463d241a842cf990e31542598c82859312cc2318ccc852f1c9c68c4147828e30cc0718bba801f003c3214289833e066a090c3bf0241092e144824b143907a60d0857303d23c1c6f18e7a851308cc0918263022205741318193047d09ae01d8d2e847f287c4448a13119a022c50b40cd887e0332102c2af06721834157837b078a0d3c135823f040a39f40114263837e01aa125c6b5143d08be2ac8754845703bc3d38de9004a00542178dfc83e7228433e886a822f1a144dc409f866e07fa035c06b13c6027c088888e813f07cc115809f022e1bc408286e5132213ac39c8a0f145629dc307845f1245045e0f9806b13c6027c37886e509d6352c5078f491455027e11581171446027c06088d2845701ac4f18a2103e6027c74b86e30dde08ac46988a90f3617ba115c8d31a8227020f9c06b13c60de41ba8a2b124603c40f9409f80d6048c4f1406b8d7228ac0cb8923072e0a5c11588d3025e223c04f8585132234e4035422b876605f40cd86b9145609a403541b7824605020dac77f0d7206dc0da8675013e222a0dac675123d069e47386b9117d05ee0cb80b50b820cea046c55d020a069a01dc05717de10942108d271a5a160401d868f18ad00ee02b8bef084234b42c084251a4e155c033803b011a00840bd82d31a261da40f586111a2e08bc1318b4682f706d469685810ab205ec5f784251a4e00e4315858b05a61a3c21a876b0ed2315c37e8e4d08b2000c1158e99194106d620f84211a5e2fbc0bdc62b00af0a2415b807d00ae344c17080e3194203a40768c571a360114046824b0166229c088812f01aa0a943d140578ed61bf4144815d00fa156401681b5058a03a462b875919ce0b241678d211a6a2fbc1708d130ab20a2431580ed1a360f0c19d82fd03de345c02b817a85c32fbc2d282e103f603b468d42e19a5e0a240ae8d21029e339c177875901d2315a165c47f09fe041c1f2808909321d3c37086ed02aa352c3da812d120226a40508587134906f63b882910ebd03861b6815d0895037e0cd819308421094214815d0b560ef416580df190632040708ad1037a31cc07282f7185d03860fe81f118c631ac763858d01c21c1c2358ddb0f29037e0c9815d085210840cd82cb01be0c1415281f105c2335425182e4860b037c07585ab15a2330417b81bd83b606f217bc4df05ca007425142e18326037c0ae8425059616ac0cd8429054a07c417b82e119a10bde0f881fd054a064c06f815d0852066c16583bd05ca128c02d8cb9098236f476342e58b5603740ce86770446136c0e88cd885c3128c3ae84db03390b2e211819b00fa080e30b82b70eda1e14101832f076a1574458874101ba04a437981031139080e10189e512fe1b0c1e586f08587)))) (q (q (q (ReplayFast.packedGroup 6 0x98c015842508320f4c19e82af08460a94155815d0b7a04bc0338d99176a0a340d783330bce0a4413d4027867a0abc21181290056098c00384250b7a12cc01783df0096011c0138071176e04bc146402f8056098c0038425055e0a94155815d0b7a01cc017812f00ce3a145dd828d035e2d1c1998e610bce01340838bda805f098c0ae819b005e069a039c007055e0cf4131815d0ad20fac039819b04d2069a039c263000e057419e82af0ad20fac01583d308460a9415585bd025e019c74281af0666179c148804d855e0a82013c581025604a415282af0556098c30b802707be012c026804700e204bc033828d017e2eac5d3855902f2052c0828789050501c60cd80dd034d019e1d6816480af342c610402f9e023572015c263055e0cf43468007084a108c0ae85bd0c2e00ac4e18e6b025a1a1402b8d2e805700bc19e868d000e0abc015842280cb09a41a9402b855e0f4c165826308320a9415585bd00ce00ac31c85fb00ca3574142402b84c616f4157833b084a0aac412821507a60b2c20c82a502ba18d41b682b300e237c430980730056179a039c2af0bd2229c0de828d18f9019e15783d305960a94155826302ba16f4033863506da01cc2f4817f06a6168c0de828d03de31f2039c5e7025e08c40cf406784c616f431c81ad0bf601962f3812f050d00be003833d055e108c15282ab04c605742de85ab007600bc31c81ad0bf60c1427189a6805f098c2d5803b0b3a1a3421283d308460db401780650336067c0898f01060a1bfc01c4065825e05940de805d025a05341328bba80bb098c2de861704d500ee1f789e4805f1a3421183b1031a04bc0a386ff037a0fba003c0ad067a0abc21182a50556098c0ae85bd005e001c22a8195035e18d42f285e909da10c401d819b00ca06441d6805d0d1a07c410384210b460acc01285ab162619642f3891305ee0a82032c2630b7a019c069405d855e00ec017800708aa17a419e805583360eb4346818d0086051a01dc02f000e065421882ab054a2b5c279826308aa17a4157891902ba16f4097803b041e19dc0cf810f038a098440c83130eca0ec201dc0ad054a00bc003812f04c6057415582af067a108c22a85e9032a10c456b84ed0bca18d448c85bd00560e140cf810f038a0c4c00c83f704562c4c300867f071e00e60d38469054100ae152812f01aa0aac157802b04c60574051402b855e098c103842101be0aca003c02f055e0a94155826302ba16f401c842f01221d4419986150af616642cb859b1dce006431b820703fa020c0598007064204bc2d5802a807302b4017833d055e108c48c82a50232098c0ae85bd035618d42ed82490bca17a401c853f0d2e390411b84f71582195401d812f02ee02a406a836306260ec402a8321064e00ac0d385ef0252337c64f403b854a0abc155803a8087108c04386b90dfd00e601781ab0bd2179415282af0556098c0ae8673007200ee0cd8f3100863b5c0568635055e098c2de8191069e0d141d680d9067616ac22482b30842073a01cc02f035603242bd85e504c605742f48673067a04642de812f02ee05d4054803b089200e42108f0d042a0c9c015403b815a0ae406c402b854a03540178435067a0abc21185ef034e098c2de8617025206040998c9f193600ac2c54039854a00bc13185e9019218d419e82af084616f400c81f10626168c33f868d0bde3d8423e8e35034d00be056833d055e108c15282ab0232098c0ae802f01723cac097817702ea00e40f8820703fa0c4c048803b0f1a017414f83210b560ac202ec2a50556098c2de87c705390116056835b0a8100ee05682b905e100e615282ab005e02e40978b3302ea0cf4157842300720114094803a808b04bc15782630b7a069c10d82630b7a01140a480e31921011637c82630b7a2f240398c1e8077098c2de821a807300bc15580b902ea04bc19e82af08460464131815d007215ec2bf857d007606140d3403b914e1be477c825a80730a9415580b9025e2ccc0ba82af084600e401d812911ae069c4538659008a0c1c0a6814b17ad011609682630c2e155c169876b0ed218441fc80450296052415e8bfb03ce0b92022c2af0252069c0c182d5117e079c151814d17a500ee15580b902ea098c2de8019054a04bc59986170076155c169876b008a2f3c0718c8a808b02b415580b9054a04bc5998f2b11a20abc48c8263057a0d6402e8045016e024427b8efb1bd100ee5f18d1d029e339201cc32703f600ec01c8be301c6326a01cc2af04c6185c2ab82d30ed6376c02e8039057a0b440998183034d01765ee80e3192500ee0fd81ef055e098c30b8129025a235c0d381830292042c084817917ea2fc42ab830307f100be01d8153067a098c0ae85bd0c2e0bb4097828d00ba019408a8c4f18aa31445d481ef03f6155c0178c4b1892160c169858b02f20c2c1988360822b098c0ae85bd022a2edc63d8149054e310208ac2af084604b413185bd0032185c15b82a50ed61da437e861107f204540f781fb175a31640a4822f066230da08acbb118ce05246f281db187605fc08e406584c616f430b81f1040e10846338c7b18ee313c63c858d0aae019417f405d84c616f430b805d0296053c62a8c5117520adc0fe876b057a312202ec327025e0abc131815d00ba069413b8347068a04742d5831b03e2) (ReplayFast.packedGroup 6 0xc9405a82b4802702b419e835104c6057408c800715a2173c02880050012187402285bd0c82139410580bf00263c6c109821100fa021419383cd0302069c131800502ba0cf4035811108d608fa009c2630b7a1904272820b04fe16c456885cf00a200fc12382350f4e08440fc833a801302b400382630b62001456885cf00a216f4272864102320cf4004842100f23c440098399042e084c21980010ae608dc27b81510d5619340d287c701ce1cea004c06b000a00240cb802c805302b42af402788d6045a004c00704c616c40028ad10b9e014408c80090d5600a4015817f019e009c2d5833b1ade0394664402b80d600140164029800e098c03580090d5600a42d8800515a20464015802d88d6092a015c6ab00d6173c028817f019e009c2d5833b05920a5a013c0ad0d2a0e9c02f8381004d00a6056800704c6001456885cf00a2046419e815d08460bbc1a883a70dae01bc351856f0cf2009e3268d0703c10026056800704c616c400285bd09ca2b4419e868d056a0f3c03381b303350016003847504c600b42d887a7001200141f6863b15a2173c02885bd09ca190408c833d02ba009c0158045006a09fc049820b00520d8c212834b0d2100d6056800704c62b442e7802d000a0fb401385bd0c6e00241e685e9067a0b840ae807b0d56008444c82430336026c36b80530efa021c11186c6805b02b4004800507da098c0038ad1067a0b842e780510b7a1394320811902ba015c30a8d0b0b36123c02a801900520c4c21881d7008a0d54192816504da17bc55b402984c616f400c8029062500260028263000e2b442f4833d05c218ec2de864102ba185c03580090b2e166c3048ee7168e01540168035056e1da4308803504c616f41f6801908c6326c64a80631d8e016c1008126806b098c2de8463193d00b625982630b7a0fb400c807d003618dc2318cc719a6336c65d8ce101d61584619819900ca02ca004c0ad000a0fb4131800715a211d42e780510b7a139408c87a7004a17d424684f7004e00aa002c00704c616f4320833d000a166400480151bd10026056800708ea098c2de8641000a16643d3833d0a46108456885e905c218ec2e78051023200b403c806b1e22002428d8213042e0f347678327005e1b5c19a844709ee11f40d3826d018a03b4113402d800e098c2de85390c810016056800704c618ec21a8ad10b9e01442de84e50c82046419e815d0c2e18dc013802d00aa00640418005062610c40ca84e90bea342c08d857b091e13dc576837716da2dfc01a858a800b17a413185bd00b201c4002821080e3098c2de801900fa0b841938065168e01c409183370bde09b464e40718336179c033804305520a4c6bd4065822204bc0d385ef0301016613185bd003217a410081eb06422d1c02c812302b617bc64e405984c616f430b804319ae36746bd83fb1ad10156131800715a217a431d85cf00a216f4272833d02ba10941b680590036005411480650426085c41282d70672071402a4065815a098c56885e908ea18ec2e780510b7a13943208253091a0dba02cc26302ba001c56884250b7a0cf432084e500b23d7c30a4059815a00043ad80319a16123a017c2630b7a085c1a582e706721252016c0ad004e098c2de8637000e11d431d8ad10b9e0144320811902ba16c417587a7005613dc24683cd005a10941b6802f0426085c41282e70dae0a22017c27d03aa1772016c0ad04c616f431b82eb000e11d42d887a715a2173c0288119004e00ac27b848d079a1954720833d05c218ec0ae8195003223c403e808306261aac274808f03363c941d386d700a60d8c0e3826d0efa0d9402d87b71a561ee40f6402b815a098c175800715a217a431d85bd0c82057427684470862110c00c808306262b04160867702021b5c1c881c5098a20640cd8211075e09f40c84027815a098c0038ad10bd20cf417084750b9e01442de84e50c8204640ae868d0b2e015c11b831107560f3c0e987cb0862110c14c832700d6006403e8313026a040c08e8159025e1b6c17a81a6800f00ac17e8263000e109420c833d055e108c155815d0b7a185c013802d17ca2f9c2c0802f19ba2f742ac82d30ed218447268ec700062f7c5df81ef1bde2f845d4828d006204bc10182c502f100be1318007084a009c016841917ca295c01582af12320a94155815d009a01ac2318461177e2fac06a86350126342c09783ad17d208242f38bed12261ee434e8a32805b009c131800708320cf41578423054a0aac2de802d005e013407480e318a632740708d990c7204bc2fd8286809b098c0ae85bd038634e429a8332805f0aac07480e318a637bc64e402d84c6057419e82af0846001c016802f06a6012e125804788d601aa017c2af025e0a94155826900d61184143402d804e00ac131800707a60cf41578423054a0aac0ae85bd0336019c6cc802d035e0ccc5a385e71cc203a40448c350e36053c0b48335189d00b602c82630b7a185c66e828d1892315401682210b021da40bc8e4d058a0aec08e846b0e1e30d2013c33d055e108c0038263083200ac0ae8129008e04bc03380270292053401784b305563664152806b168e39840748461188e015c621402f85563664131815d01d230fc1848c78804f098c0ae82af000e0cf42118129008e009c0174047833601940d3402f800e)) (q (ReplayFast.packedGroup 6 0x1a54194401b800e098c0c9804d000a1d740cb80b902ba02ec14a8015015e1dcc08680a504790056612801381c62e9a006c263010a12a2004c0ad04c600140c9800b12321a54078815d0c6a06b422e818f01f9001e131819308460134002875d032e02e434d812502ba16f430b8327000e2b4431c81ad03ee0a2c14682070bf63b0419d836505fa051c358868300120adc3b4876d0c221e1436183b90e621ccc39a87170dca1b7c13a815702aa01fc0868f1f04e1002613185bd176e038c6174007800a098c0c9804d0eba065c05c85cf000e021418f8263064e16f432080470271001e2e7819b000e0c9c002818904c6064c48c875d009a065c05c869502ba16f478081bb02860c3c0108315066a3b3c0048363013201ac1b286a309da097c067800d0c8211ac09c400d832e01346d48005024a098c0ae85fb0c6a3d7c03e81570dba1b7c3728735001a02bc3d78772801b05ac14240098d2a03c41a4809703160692003c005031224640cb86950036003400a8131067606b41c385d904521072002c0ad04c605742de8617067a04640038ad10c8213942e78051000a002400d800d002a02740188abd08660c8c00c8013040207d40128b470bea342c02d857b0a66165c0158695032e13dc11480f901fe04847278423049a0b1402f40258012098c2de8007000a0574006809d002a0cf432083230032004c0fa8ad1006216c401f8025033600a413c817b056a0c341a8806b004e0164096846b043d009619e826302ba001c5688009006216c401f835100260c9c2de8005001a027400a86410646006403e801b02460cdc36b805301a2047402b40138012006c13185bd000e1394002843300621904568811902ba004c2d8803f004a066c1e7801300620464003826315a216f432084e5000a002400d84330b62057401f802503360cf40164025815a173c02882630b7a0ebc014827d042200042b98f1b09ee009432a82468027002413185bd000e139403580310c822d1c0ff80130d36065c01a8054802702b4004801b04c616f400384e5000a10cc56885cf00a2046432085f50b36084400084f701f22d1c0ff815d001a027400a833d0646006403e80310b86004c1c185ab0119015e08b826d04b900fe0bf80cf023a12347ae4031815a001c00282630012003400a801b15a2173c02885bd09ca04640188695032e0e34795819d038a10cc036403182220014007c31d00d5002613185bd000e19040ae8ad109ca00140048031007e003c02b81ff066a170c30a8613114d015e01f812f0012035201fc00f00120014003826315a2173c02885bd0c82046419e815d007e018c2e5804500ca0cdc0fa819b075a015c192406584c6057419e8119000e2b442e78051000a16f4320800f00c6172c02284e500ca066c1d6820b0635019600780050062098c031800715a216f42728641141a07041c080cc80c7098c2de800709ca1904033809f033500fe007800504c616f4003864115a200fc033819b066e28346748219070207a201fc0ad000a00c40078009000e098c56885cf00a216f432085fb09ca046419e815d017e148c2e583e103420f4c2b88e3d043207942fc817f019e0cdc34d85510c8a108c13185bd0342086419380b90c2e072c6d482cf0aaa0a0c15b80891ce500c6056800f00120014003826315a2173c02885bd0c82046419e815d14f600fc0cd80670b96018c1e3803109ed018e0028263000e2b4419e85bd01c23acc1f0403f801e098c0038ad10b7a00fc0558255065500fe1c48007007e003c13185bd09ca1904568833d02ba0674032806300ba0b642cb831103720bca032c389033a040c097833d032e0d440078a7b03b2019419380c280cb0e240ce812f001e29ec004800704c6057403784a300ca06c2037c2630b7a299c28881b904ad019613180df01e5018e1c482630b7a0c8419a805d033a112434980aa80bb098c2de82c3023d003e19e800f032e004c021833d06a21a3402c812d08810166003805d0129004e19e819706a20014131800715a2173c0ae81230222014c08b80870efa0284363865902be0b32007c009000a001c1318ad10b7a19042e18009000a098c2de80070c822b440ae85e303e6003c6f287230031003e002826302ba16f4003864100122b442f181f3067a1a3430b8013068a069401a8423076204bc0c680b900b20cec26282c502fe19a4174857b0b32003c02d8e4f00bf05e46d482ce80b3004c0048035076204bc0c6869b00d601560038263081e001405c833d08461a3456885cf0b7a185c0d8829b03920b3c15b876d0f0a1b0c1968369034624f201ac005067a048c016c053008e045a009c0ad04c6001c56885e30d2a00242e780510b7a190408c833d02ba004c0b2802d0222094402f838109520f1418982590672025c5ce402d815a1a542e7805104c616f40cd88a7071a00b426f8211042e19a416e8313091e059a016c38d114e1a5419d82db098a0d8c3c880dc80270014131815d0b7a001c320800915a2178c0f986950b9e01442728119067a2a7c2e583e1008a02141b18e1d070e0e0411d4009815a0014003826315a2173c02885bd09ca190408c85b1001209fc30e820b0026065c0bf85e3019e05bc26f823707020832009c26302ba0cf408c800715a2173c02880050012187402285bd0c821394105827f0026) (ReplayFast.packedGroup 5 0x4bc001801d032619dc0a0801103a2074c767839901f6084c744819d00d204fc1758728800f0004152800504c6057407a8007023a017409781d30279001e002826302ba001c19a81930501001e00280f500020a94131815d0b7a001c05e87530de9001e131815d000a3af400082a50b7a04bc0c983d71e7200bc10c400184c605740008111025e064c2118003034e0e8c003863b00721abc14340078002012c001c263032604bc002815d0b7a065c1348353071a1ca4120819c8003000c003833d0002026c002819b030e0494131815d0bce02841508233020e18ec00589130f7201f406d81dc8003000c19e8351000e098c0ae85e7054202241e980ad000a002419e8263001a18ec02080ef0b7a06ec003819b0312246400085370a7e151468582bf1bd217d43a88019046e081c0f14001815a0014003819b00120cf4131800d0c76010409880ef0006057475e89190b7a123c00786410ea218e4145804509ee173c2f2834d000219cc17c80cb07761ae42cf400f815a0014003819b00120cf4131800d0c76010409880030bce244c077815d1d7a246409285bd00ee397431b80190c2a077c059807d1dce111c31a81d70f7201141a6800105261c6c17c877315c900360018007001d002613180090c76000c19e8351000a001c0cd8187024a05742de85e71226002c00981bb001a01ac098851b0d1a010c619841b018e1c6c4a04013800e0cf413180030bce0d440ae83d301120a82006c263032a10c41898021002a013c030400b800a098c0ae85bd0d4a0a0407a80bd0ea6012418486b300310026001833d06a20014003826302ba16f4004828101ea1d4c08e8335095a099a004c003000e00140cd81870bce0024083800c8013098c0ae82a0800f098c0c98005036e29ec19b82630b7a0abc56881c109be0c64506812300221cac0ae80030cee008c2cd8075068e04fc0648da91d9e086403e836505f6049411f831704461ee462287e70409000e00282630326000c1578381141a06da001c04d000a098c0c9875d032e02e40ae8423000e06d400480bd001600340cb80b904c6057430b801b056e004c3b48e4d004a00a400180270832038c5d940299856053c5d24027976a053c63c4025845a1084616800318fd006e13185bd18f630bc1db832d029e31cc5db81f1084231ac1808c82802700dc1318617056e155c3b58ddb008e0b1a006c2630b7a185c6128c41056e1da47268003187e1084009400b836a251c48889e510f605c44ee828f043a13fc044843b02e500261318085000a064c1f8800b03361d740268197017205742de800d001218e42e785d90452009408e801a804b))) (q (q (ReplayFast.packedGroup 4 0xb8c01580d7049d0096091802480570b8c35e89e2802300040c9801108e2288a000c001055900a60008162804f00040b64025800202c2011c001028900860008080803b0004139401b80021e8a00cc0ad093d005600089d0802700044b74011800228da007c0011461003600089f0801700044cf4009800224ba003c001113d00160008a1c800700044728a310116227a000c2630326002c0008263054a01ac00186d70846146c004812f000a2b442e78051075e06a40038041030e16c40bf812502ba06c42f3803b1226010c20d400b84c60004152800515a2173c028800300120ebc0d485b102fe057409786d7024a0c9c2f382a1122609ba003c0050012061c00180070002098c15285b107220cd409d82df1df2029a004c0ad0002000c36b800704c60a942d885bd09ca2b44002819b0326067c0a0838b01ee0e42001c263000a002400181930281000e0028001054a00243818003024616ac19d800b001a0024091833b0b56001400082a50e0600f40d8400d817206c2005c009067616ac0008263054a000c0ae85bd032e0e8403e808c8013000c0008263054a16f4320800503a600240cd8187027604c416f8077044a04dc18986370342084a004c00103a6098c1528ad10b7a0cdc53d84de8007001c0008263054a2b44002815d0b7a) (ReplayFast.packedGroup 2 0x6c004802b000a004401384710b0e0034003800f003a0dac1cb82f70f42196413b8022801305740004005825e04440148161005a0444017801b0d2a229c6ae8005001e007c1c58018800b00440068f3b0de61b3c01080150252147c6d88245039a19fc00580050b0e007400480170722004a017c471005b)) (q (ReplayFast.packedGroup 1 0x41411c835d141e161c491400188e200040038123002200140ae80028013002401280068013002412782e28013004400281bf02ba05f42388002800f) (ReplayFast.packedGroup 0 0x44002800700121a6c091800111a6223c06080330de2288437287391322))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25899 : (runProg 6 (evenMask 217) (s25899,get4 s25899 0) p25899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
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
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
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
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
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
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h40 h60 h63 h64 h72 h76 h80 h84 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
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
  have u104 := (R u40 Z2030 40)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25899 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4502 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1029 84),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1817 u103 103),Z6818,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2797⟩,⟨⟨(R u12 (R u8 Z159 8) 12),(R (R Z5154 u60 60) u124 124),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1195,Z6024,Z1195,Z1195⟩,⟨(R u45 Z2095 45),Z6995,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u63 Z3011 63)⟩,⟨⟨Z455,Z5443,Z455,Z455⟩,⟨Z1368,Z6252,Z1368,Z1368⟩,⟨(R u45 Z2337 45),Z7259,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3495⟩,⟨⟨(R Z746 u16 16),Z5606,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1530 93),Z6582,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2578 49),Z7691,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4578 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1853 108),Z6876,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u64 Z2851 64)⟩,⟨⟨(R u8 Z262 8),(R (R Z5190 u60 60) u124 124),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1231,Z6068,Z1231,Z1231⟩,⟨(R u108 Z2166 108),Z7066,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R Z3183 u61 61)⟩,⟨⟨Z510,(R Z5483 u103 103),Z510,Z510⟩,⟨Z1410,Z6404,Z1410,Z1410⟩,⟨(R u45 Z2397 45),Z7351,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3575⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5648,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6696,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2617 113),Z7835,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4684 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1119,(R (R Z5869 u60 60) u124 124),Z1119,Z1119⟩,⟨Z1943,Z6911,Z1943,Z1943⟩,(R (R Z2891 u104 104) u128 128)⟩,⟨⟨(R u8 Z303 8),(R Z5269 u103 103),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u93 Z1299 93),Z6122,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2224 108),Z7112,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u64 Z3280 64)⟩,⟨⟨(R Z561 u76 76),Z5535,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1477 29),Z6456,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2513 113),Z7501,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3641⟩,⟨⟨(R u84 Z924 84),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u80 Z1646 80),Z6736,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u49 Z2682 49),Z4314⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5111,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1147,Z5984,Z1147,Z1147⟩,⟨(R u40 Z1983 40),Z6950,(R u40 Z1983 40),(R u40 Z1983 40)⟩,(R Z2968 u60 60)⟩,⟨⟨(R u8 Z359 8),(R (R Z5304 u60 60) u124 124),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1344,Z6184,Z1344,Z1344⟩,⟨(R u109 Z2313 109),Z7170,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3439⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5568,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1498 93),Z6514,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2530 49),Z7534,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3756⟩,⟨⟨Z980,(R Z5725 u103 103),Z980,Z980⟩,⟨Z1755,Z6768,Z1755,Z1755⟩,Z2770,Z4406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4524 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1033 84),(R (R Z5783 u60 60) u124 124),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1822,Z6829,Z1822,Z1822⟩,Z2820⟩,⟨⟨Z194,(R (R Z5162 u60 60) u124 124),Z194,Z194⟩,⟨Z1199,Z6046,Z1199,Z1199⟩,⟨(R u109 Z2121 109),Z7029,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u12 Z474 12),(R Z5456 u103 103),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1380,Z6274,Z1380,Z1380⟩,⟨(R u109 Z2358 109),Z7308,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3503⟩,⟨⟨(R u80 Z756 80),Z5618,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1534 93),Z6592,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2589 49),Z7703,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4594,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1091,(R (R (R Z5832 u60 60) u103 103) u124 124),Z1091,Z1091⟩,⟨(R u108 Z1864 108),Z6889,(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u40 Z2856 40)⟩,⟨⟨Z282,Z5230,Z282,Z282⟩,⟨(R u84 Z1238 84),Z6084,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u108 Z2177 108),Z7085,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u12 Z519 12),Z5499,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1414,Z6416,Z1414,Z1414⟩,⟨(R u109 Z2421 109),Z7364,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3593⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5661,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),Z6715,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2651 u20 20),Z4162⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4710 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1131,Z5954,Z1131,Z1131⟩,⟨Z1967,Z6918,Z1967,Z1967⟩,(R Z2916 u61 61)⟩,⟨⟨Z320,Z5280,Z320,Z320⟩,⟨Z1321,Z6130,Z1321,Z1321⟩,⟨(R u108 Z2269 108),Z7119,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3325⟩,⟨⟨(R u12 Z567 12),(R Z5543 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1486 93),Z6472,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2517 113),Z7507,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3651⟩,⟨⟨Z936,(R (R Z5695 u60 60) u124 124),Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6742,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2719 113),Z4336⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5122,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1155,Z5992,Z1155,Z1155⟩,⟨Z1996,Z6961,Z1996,Z1996⟩,Z2979⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z5422,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨Z1348,Z6194,Z1348,Z1348⟩,⟨(R u109 Z2320 109),Z7202,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3455⟩,⟨⟨Z671,Z5577,Z671,Z671⟩,⟨(R u29 Z1502 29),Z6528,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2550 113),Z7603,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3793⟩,⟨⟨(R u84 Z1017 84),(R (R Z5740 u60 60) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1762,Z6774,Z1762,Z1762⟩,Z2774,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4542 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1037 84),Z5797,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u40 Z1830 40),Z6837,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨(R u65 Z227 65),Z5173,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1205,Z6054,Z1205,Z1205⟩,⟨Z2136,Z7047,Z2136,Z2136⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z492,(R (R Z5461 u60 60) u124 124),Z492,Z492⟩,⟨Z1392,Z6288,Z1392,Z1392⟩,⟨(R u109 Z2362 109),Z7314,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3528⟩,⟨⟨Z776,(R (R (R Z5629 u60 60) u103 103) u124 124),Z776,Z776⟩,⟨(R u29 Z1554 29),Z6660,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2603 113),Z7735,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4612 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,(R (R Z5847 u60 60) u124 124),Z1107,Z1107⟩,⟨(R u109 Z1906 109),Z6898,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u64 (R u40 Z2860 40) 64)⟩,⟨⟨Z293,(R (R Z5244 u60 60) u124 124),Z293,Z293⟩,⟨(R Z1251 u72 72),Z6102,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2189,Z7091,Z2189,Z2189⟩,(R u64 (R u63 Z3218 63) 64)⟩,⟨⟨Z550,(R (R Z5506 u60 60) u124 124),Z550,Z550⟩,⟨(R (R Z1435 u20 20) u60 60),Z6432,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u49 Z2505 49),Z7390,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3614⟩,⟨⟨Z883,(R (R Z5669 u60 60) u124 124),Z883,Z883⟩,⟨(R Z1604 u127 127),Z6720,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2660,Z4184⟩⟩,⟨⟨⟨Z88,(R (R Z4724 u60 60) u124 124),Z88,Z88⟩,⟨Z1137,Z5962,Z1137,Z1137⟩,⟨(R Z1971 u104 104),Z6922,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z5287 u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1328,Z6146,Z1328,Z1328⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z7131,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,Z3337⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5554,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1490 93),Z6480,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2522,Z7512,Z2522,Z2522⟩,Z3716⟩,⟨⟨(R Z960 u20 20),(R (R Z5702 u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6750,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2742,(R (R Z4358 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5132,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1170,Z6008,Z1170,Z1170⟩,⟨(R u40 (R u8 Z2040 8) 40),Z6973,(R u40 (R u8 Z2040 8) 40),(R u40 (R u8 Z2040 8) 40)⟩,Z2991⟩,⟨⟨Z406,Z5426,Z406,Z406⟩,⟨Z1354,Z6216,Z1354,Z1354⟩,⟨(R u109 Z2324 109),Z7209,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3462⟩,⟨⟨(R Z695 u16 16),Z5582,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1506 29),Z6550,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2554 113),Z7637,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3799⟩,⟨⟨(R u84 Z1021 84),(R (R Z5747 u60 60) u124 124),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1788,Z6793,Z1788,Z1788⟩,Z2780,Z4454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4556,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1041 84),(R (R Z5808 u60 60) u124 124),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u108 Z1846 108),Z6850,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2841⟩,⟨⟨Z244,Z5183,Z244,Z244⟩,⟨(R u8 Z1217 8),Z6060,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2158 u44 44),Z7057,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z506 u76 76),Z5474,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1406,Z6368,Z1406,Z1406⟩,⟨Z2382,Z7332,Z2382,Z2382⟩,Z3540⟩,⟨⟨(R u80 Z819 80),Z5636,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1564 29),Z6676,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2613 113),Z7761,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4658,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R (R Z5860 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1931,Z6905,Z1931,Z1931⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨(R Z297 u72 72),Z5253,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1286 93),Z6113,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2219 108),Z7101,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨Z556,(R Z5524 u103 103),Z556,Z556⟩,⟨(R u84 Z1450 84),Z6444,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u113 Z2509 113),Z7490,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3620⟩,⟨⟨(R u84 Z920 84),(R (R Z5677 u60 60) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1627 u16 16),Z6728,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u84 Z2667 84),Z4238⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5099 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1143,Z5974,Z1143,Z1143⟩,⟨Z1975,Z6946,Z1975,Z1975⟩,Z2946⟩,⟨⟨(R Z352 u103 103),Z5298,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1336,Z6156,Z1336,Z1336⟩,⟨(R u45 Z2297 45),Z7160,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3410⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z5562 u103 103),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1494 93),Z6488,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2526 49),Z7520,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3735⟩,⟨⟨(R u84 Z970 84),(R Z5717 u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1736,Z6755,Z1736,Z1736⟩,Z2762,Z4384⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5141,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1190,Z6016,Z1190,Z1190⟩,⟨(R u40 (R u8 Z2049 8) 40),Z6983,(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z441 65),Z5436,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1358,Z6240,Z1358,Z1358⟩,⟨Z2329,Z7245,Z2329,Z2329⟩,Z3467⟩,⟨⟨Z715,Z5599,Z715,Z715⟩,⟨(R u29 Z1510 29),Z6560,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2558 113),Z7655,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3830⟩,⟨⟨(R u84 Z1025 84),(R (R Z5758 u60 60) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1812 u103 103),Z6806,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2785,Z4472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4504 u60 60) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1030 84),(R (R Z5771 u60 60) u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1818,Z6819,Z1818,Z1818⟩,Z2803⟩,⟨⟨(R u84 Z177 84),(R Z5157 u103 103),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1196,Z6030,Z1196,Z1196⟩,⟨(R u109 Z2110 109),Z7003,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u63 Z3016 63)⟩,⟨⟨Z459,Z5445,Z459,Z459⟩,⟨Z1369,Z6256,Z1369,Z1369⟩,⟨(R u45 Z2338 45),Z7285,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3496⟩,⟨⟨(R Z747 u16 16),(R Z5609 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),Z6584,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2579 49),Z7695,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4580 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1858 108),Z6879,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u40 Z2852 40)⟩,⟨⟨(R u8 Z263 8),Z5208,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u84 Z1232 84),Z6078,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u108 Z2174 108),Z7082,(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3202⟩,⟨⟨(R Z511 u76 76),(R (R (R Z5485 u60 60) u103 103) u124 124),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1411,Z6408,Z1411,Z1411⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7353,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3585⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z5650 u60 60) u124 124),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6704,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2626,Z7844,Z2626,Z2626⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4694,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1121,Z5874,Z1121,Z1121⟩,⟨Z1956,Z6913,Z1956,Z1956⟩,(R (R Z2892 u104 104) u128 128)⟩,⟨⟨(R u8 Z308 8),Z5271,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1304,Z6124,Z1304,Z1304⟩,⟨(R u108 Z2225 108),Z7113,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u64 (R Z3290 u60 60) 64)⟩,⟨⟨(R Z562 u76 76),Z5536,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6458,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2514 113),Z7502,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3642⟩,⟨⟨(R u84 Z925 84),(R (R Z5690 u60 60) u124 124),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u80 Z1649 80),Z6737,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u113 Z2708 113),Z4316⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5112 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1148,Z5986,Z1148,Z1148⟩,⟨(R u40 Z1984 40),Z6953,(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z5305,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1345,Z6186,Z1345,Z1345⟩,⟨(R u109 Z2315 109),Z7176,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3451⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5569 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1499 93),Z6516,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2531 49),Z7536,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3763⟩,⟨⟨Z981,(R (R (R Z5729 u60 60) u103 103) u124 124),Z981,Z981⟩,⟨Z1756,Z6769,Z1756,Z1756⟩,Z2771,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4534,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1034 84),(R (R Z5786 u60 60) u124 124),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u40 Z1824 40),Z6830,(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨Z218,Z5163,Z218,Z218⟩,⟨Z1201,Z6048,Z1201,Z1201⟩,⟨(R u109 Z2122 109),Z7037,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u12 Z475 12),Z5457,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1381,Z6276,Z1381,Z1381⟩,⟨(R u109 Z2359 109),Z7309,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3505⟩,⟨⟨(R u80 Z757 80),Z5620,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1535 93),Z6596,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2590 49),Z7721,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4602,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1095,Z1095⟩,⟨(R Z1867 u104 104),Z6890,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u64 (R u40 Z2857 40) 64)⟩,⟨⟨Z290,Z5231,Z290,Z290⟩,⟨(R u84 Z1240 84),Z6088,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u108 Z2178 108),Z7086,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u12 Z521 12),(R (R Z5500 u60 60) u124 124),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u12 Z1416 12),Z6426,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z7367,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3594⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5664 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),Z6717,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2652 u20 20) u60 60),Z4174⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4712 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1133,Z5956,Z1133,Z1133⟩,⟨Z1968,Z6919,Z1968,Z1968⟩,(R u113 Z2921 113)⟩,⟨⟨Z340,Z5281,Z340,Z340⟩,⟨Z1322,Z6132,Z1322,Z1322⟩,⟨(R u108 Z2270 108),Z7124,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3326⟩,⟨⟨(R u12 Z568 12),Z5547,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1487 93),Z6474,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2518 113),Z7508,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3708⟩,⟨⟨(R Z957 u20 20),Z5696,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6745,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2720 113),(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5124 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1158,Z5994,Z1158,Z1158⟩,⟨(R u40 (R u8 Z2034 8) 40),Z6965,(R u40 (R u8 Z2034 8) 40),(R u40 (R u8 Z2034 8) 40)⟩,Z2982⟩,⟨⟨(R u40 (R u8 Z369 8) 40),(R Z5423 u103 103),(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1349,Z6196,Z1349,Z1349⟩,⟨(R u109 Z2321 109),Z7203,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3456⟩,⟨⟨(R Z692 u16 16),(R (R Z5578 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1503 29),Z6534,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2551 113),Z7625,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3794⟩,⟨⟨(R u84 Z1018 84),Z5743,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1763,Z6775,Z1763,Z1763⟩,Z2775,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4544 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1038 84),(R (R Z5799 u60 60) u124 124),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u40 Z1831 40),Z6839,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨(R u65 Z232 65),(R (R Z5175 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u8 Z1209 8),Z6056,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2145,Z7054,Z2145,Z2145⟩,(R Z3051 u127 127)⟩,⟨⟨Z502,Z5462,Z502,Z502⟩,⟨Z1395,Z6354,Z1395,Z1395⟩,⟨(R u109 Z2363 109),Z7318,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3531⟩,⟨⟨(R u80 Z806 80),Z5632,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1555 29),Z6664,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2604 113),Z7738,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4616,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,(R (R Z5850 u60 60) u124 124),Z1108,Z1108⟩,⟨(R Z1920 u103 103),Z6899,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2867⟩,⟨⟨(R Z294 u72 72),Z5247,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1254,Z6104,Z1254,Z1254⟩,⟨Z2209,Z7092,Z2209,Z2209⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z551,(R (R Z5518 u60 60) u124 124),Z551,Z551⟩,⟨Z1440,Z6434,Z1440,Z1440⟩,⟨(R u113 Z2506 113),Z7393,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3615⟩,⟨⟨(R Z906 u20 20),(R Z5672 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1606,Z6721,Z1606,Z1606⟩,(R u84 Z2661 84),Z4194⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5090,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1139,Z5964,Z1139,Z1139⟩,⟨(R Z1972 u104 104),Z6923,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z5289 u60 60) u103 103) u124 124),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1329,Z6148,Z1329,Z1329⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z7135,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,Z3366⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z5556 u60 60) u124 124),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1491 93),Z6482,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2523 49),Z7513,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3719⟩,⟨⟨(R u84 Z967 84),(R (R Z5705 u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1712,Z6751,Z1712,Z1712⟩,Z2743,(R (R Z4360 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5135 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1172,Z6010,Z1172,Z1172⟩,⟨(R u40 (R u8 Z2043 8) 40),Z6976,(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,(R Z2993 u124 124)⟩,⟨⟨Z429,Z5427,Z429,Z429⟩,⟨Z1355,Z6220,Z1355,Z1355⟩,⟨(R u109 Z2325 109),Z7212,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3463⟩,⟨⟨Z696,(R (R Z5584 u60 60) u124 124),Z696,Z696⟩,⟨(R u29 Z1507 29),Z6552,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2555 113),Z7638,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3800⟩,⟨⟨(R u84 Z1022 84),Z5748,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1789,Z6795,Z1789,Z1789⟩,Z2781,(R (R Z4458 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4558 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1042,Z5809,Z1042,Z1042⟩,⟨Z1847,Z6852,Z1847,Z1847⟩,(R u40 Z2846 40)⟩,⟨⟨Z247,(R (R Z5184 u60 60) u124 124),Z247,Z247⟩,⟨(R u8 Z1221 8),Z6062,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2159 u44 44),Z7058,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3158⟩,⟨⟨(R Z507 u76 76),Z5476,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1407,Z6382,Z1407,Z1407⟩,⟨(R u45 Z2393 45),Z7341,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3542⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z5640 u60 60) u124 124),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1565 29),Z6680,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2614 113),Z7784,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4662 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1116,(R (R Z5863 u60 60) u124 124),Z1116,Z1116⟩,⟨(R u40 Z1936 40),Z6906,(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R Z2888 u128 128)⟩,⟨⟨Z298,Z5254,Z298,Z298⟩,⟨(R u93 Z1287 93),Z6114,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2220 108),Z7105,(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨Z557,Z5526,Z557,Z557⟩,⟨(R (R Z1462 u76 76) u124 124),Z6450,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u113 Z2510 113),Z7491,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3632⟩,⟨⟨(R u84 Z921 84),Z5678,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u80 Z1638 80),Z6729,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u84 Z2670 84),(R (R Z4242 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5100,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1144,Z5978,Z1144,Z1144⟩,⟨(R Z1976 u104 104),Z6947,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2953⟩,⟨⟨(R u8 Z354 8),Z5299,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1337,Z6162,Z1337,Z1337⟩,⟨(R u45 Z2299 45),Z7161,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3432⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1495 93),Z6496,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2527 49),Z7522,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3737⟩,⟨⟨(R u84 Z971 84),Z5718,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1737,Z6762,Z1737,Z1737⟩,Z2763,Z4386⟩⟩,⟨⟨⟨Z139,(R (R Z5145 u60 60) u124 124),Z139,Z139⟩,⟨Z1191,Z6018,Z1191,Z1191⟩,⟨(R u40 (R u8 Z2050 8) 40),Z6986,(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,Z2997⟩,⟨⟨(R u65 Z446 65),Z5437,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1359,Z6244,Z1359,Z1359⟩,⟨(R u45 Z2334 45),Z7248,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3488⟩,⟨⟨Z722,Z5601,Z722,Z722⟩,⟨(R u93 Z1527 93),Z6564,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2575,Z7658,Z2575,Z2575⟩,Z3837⟩,⟨⟨(R u84 Z1026 84),(R Z5762 u103 103),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1813 u103 103),Z6807,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2787,Z4476⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4516,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1031 84),(R (R Z5780 u60 60) u124 124),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u40 Z1819 40),Z6820,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u63 Z2807 63)⟩,⟨⟨(R u84 Z183 84),Z5158,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1197,Z6034,Z1197,Z1197⟩,⟨(R u109 Z2115 109),Z7004,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u63 Z3018 63)⟩,⟨⟨(R u12 Z471 12),(R (R Z5451 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1370,Z6260,Z1370,Z1370⟩,⟨(R u45 Z2339 45),Z7288,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3498⟩,⟨⟨(R Z748 u16 16),(R (R Z5614 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1532 93),Z6586,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2587 49),Z7699,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4590 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1859 108),Z6884,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2853⟩,⟨⟨Z267,(R (R Z5219 u60 60) u124 124),Z267,Z267⟩,⟨(R u84 Z1234 84),Z6080,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u108 Z2175 108),Z7083,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R Z3205 u128 128)⟩,⟨⟨Z512,(R (R Z5491 u60 60) u124 124),Z512,Z512⟩,⟨Z1412,Z6410,Z1412,Z1412⟩,⟨(R u109 Z2409 109),Z7356,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5654,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),Z6713,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2628,Z7846,Z2628,Z2628⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4698 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1124,Z5886,Z1124,Z1124⟩,⟨Z1957,Z6914,Z1957,Z1957⟩,Z2893⟩,⟨⟨(R u8 Z309 8),(R (R Z5274 u60 60) u124 124),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1307,Z6126,Z1307,Z1307⟩,⟨Z2235,Z7115,Z2235,Z2235⟩,Z3319⟩,⟨⟨(R Z563 u76 76),Z5537,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1484 93),Z6460,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2515 113),Z7503,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3644⟩,⟨⟨Z927,Z5693,Z927,Z927⟩,⟨(R Z1654 u128 128),Z6738,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u113 Z2713 113),Z4318⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5116,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1149,Z5988,Z1149,Z1149⟩,⟨(R u40 Z1987 40),Z6956,(R u40 Z1987 40),(R u40 Z1987 40)⟩,(R Z2972 u60 60)⟩,⟨⟨(R u40 (R u8 Z363 8) 40),(R (R Z5307 u60 60) u124 124),(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1346,Z6188,Z1346,Z1346⟩,⟨(R u109 Z2316 109),Z7178,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3452⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5573,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,Z6520,Z1500,Z1500⟩,⟨(R u49 Z2532 49),Z7559,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3767⟩,⟨⟨Z988,(R (R Z5735 u60 60) u124 124),Z988,Z988⟩,⟨Z1760,Z6770,Z1760,Z1760⟩,Z2772,(R (R Z4410 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4538,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1035 84),(R Z5791 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u40 Z1825 40),Z6833,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R Z2835 u127 127)⟩,⟨⟨(R u65 Z221 65),(R Z5167 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1203,Z6050,Z1203,Z1203⟩,⟨(R u109 Z2128 109),Z7039,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z478,Z5458,Z478,Z478⟩,⟨Z1383,Z6280,Z1383,Z1383⟩,⟨(R u109 Z2360 109),Z7310,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3506⟩,⟨⟨(R u80 Z758 80),(R (R Z5622 u60 60) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1536 93),Z6654,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2591 49),Z7724,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4606,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1096,Z5843,Z1096,Z1096⟩,⟨(R u45 Z1873 45),Z6891,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u64 Z2858 64)⟩,⟨⟨Z291,(R (R Z5232 u60 60) u124 124),Z291,Z291⟩,⟨Z1242,Z6092,Z1242,Z1242⟩,⟨Z2182,Z7089,Z2182,Z2182⟩,Z3209⟩,⟨⟨(R u12 Z522 12),Z5501,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u12 Z1419 12),Z6428,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z7368,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3595⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5666,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),Z6718,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2653 u20 20) u60 60),(R (R Z4178 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4714,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1134,Z5958,Z1134,Z1134⟩,⟨Z1969,Z6920,Z1969,Z1969⟩,(R u113 Z2927 113)⟩,⟨⟨Z343,(R (R Z5282 u60 60) u124 124),Z343,Z343⟩,⟨Z1323,Z6134,Z1323,Z1323⟩,⟨(R u108 Z2273 108),Z7126,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3328⟩,⟨⟨(R u12 Z573 12),(R (R Z5548 u60 60) u124 124),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1488 93),Z6476,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2519 113),Z7509,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3710⟩,⟨⟨(R Z958 u20 20),(R (R Z5699 u60 60) u124 124),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6746,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2726 113),(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5125,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,Z5996,Z1167,Z1167⟩,⟨(R u40 (R u8 Z2037 8) 40),Z6971,(R u40 (R u8 Z2037 8) 40),(R u40 (R u8 Z2037 8) 40)⟩,Z2989⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z5424,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨Z1352,Z6200,Z1352,Z1352⟩,⟨(R u109 Z2322 109),Z7204,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3458⟩,⟨⟨(R Z693 u16 16),Z5579,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1504 29),Z6536,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2552 113),Z7633,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3795⟩,⟨⟨(R u84 Z1019 84),(R (R Z5744 u60 60) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1765,Z6776,Z1765,Z1765⟩,Z2776,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1039 84),Z5803,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1834,Z6842,Z1834,Z1834⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R u65 Z233 65),Z5176,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u8 Z1211 8),Z6057,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2154,Z7055,Z2154,Z2154⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z503,(R (R Z5470 u60 60) u124 124),Z503,Z503⟩,⟨Z1396,Z6356,Z1396,Z1396⟩,⟨(R u109 Z2364 109),Z7323,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3533⟩,⟨⟨(R u80 Z807 80),Z5633,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1556 29),Z6668,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2605 113),Z7756,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1111,(R (R Z5854 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1924,Z6901,Z1924,Z1924⟩,Z2870⟩,⟨⟨(R Z295 u72 72),Z5249,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1255 29),Z6106,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2211 u44 44),Z7093,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨Z554,Z5521,Z554,Z554⟩,⟨(R u84 Z1441 84),Z6436,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u113 Z2507 113),Z7395,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3616⟩,⟨⟨(R Z907 u20 20),Z5674,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u64 Z1613 64),Z6722,(R u64 Z1613 64),(R u64 Z1613 64)⟩,(R u84 Z2664 84),Z4196⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5091,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1140,Z5966,Z1140,Z1140⟩,⟨(R Z1973 u104 104),Z6926,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z5290 u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1330,Z6150,Z1330,Z1330⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z7139,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,Z3393⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z5560 u103 103),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1492 93),Z6484,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2524 49),Z7516,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3722⟩,⟨⟨(R u84 Z968 84),(R Z5709 u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1733,Z6753,Z1733,Z1733⟩,Z2754,Z4362⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5139,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1184,Z6012,Z1184,Z1184⟩,⟨(R u40 (R u8 Z2045 8) 40),Z6979,(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z434 65),Z5432,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,Z6224,Z1356,Z1356⟩,⟨(R u109 Z2326 109),Z7227,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3464⟩,⟨⟨(R u80 Z708 80),Z5592,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1508 29),Z6554,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2556 113),Z7641,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3811⟩,⟨⟨(R u84 Z1023 84),(R (R Z5750 u60 60) u124 124),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1791,Z6796,Z1791,Z1791⟩,Z2782,(R (R Z4460 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4560 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),(R (R Z5811 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,Z6853,Z1848,Z1848⟩,Z2847⟩,⟨⟨(R u8 Z251 8),Z5185,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u84 Z1228 84),Z6064,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2162 u44 44),Z7059,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u64 Z3169 64)⟩,⟨⟨(R Z508 u76 76),(R (R Z5478 u60 60) u124 124),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1408,Z6384,Z1408,Z1408⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7343,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3566⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z5644 u60 60) u124 124),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6681,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2615 113),Z7785,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3889⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4664 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1117,Z5864,Z1117,Z1117⟩,⟨(R u40 Z1937 40),Z6907,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R Z2889 u104 104)⟩,⟨⟨(R Z299 u72 72),(R (R Z5255 u60 60) u124 124),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1292 93),Z6118,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2222 108),Z7107,(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨(R Z559 u76 76),(R (R Z5529 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1469 29),Z6452,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2511 113),Z7492,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3633⟩,⟨⟨(R u84 Z922 84),(R Z5681 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u80 Z1640 80),Z6731,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u84 Z2673 84),(R (R Z4244 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5107 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1145,Z5980,Z1145,Z1145⟩,⟨(R u40 Z1978 40),Z6948,(R u40 Z1978 40),(R u40 Z1978 40)⟩,Z2965⟩,⟨⟨(R u8 Z356 8),(R (R Z5300 u60 60) u124 124),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1342,Z6164,Z1342,Z1342⟩,⟨(R u45 Z2306 45),Z7165,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3433⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5564 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1496 93),Z6500,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2528 49),Z7525,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3738⟩,⟨⟨(R u84 Z972 84),(R (R Z5722 u60 60) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1749,Z6765,Z1749,Z1749⟩,Z2764,Z4388⟩⟩,⟨⟨⟨Z141,Z5146,Z141,Z141⟩,⟨Z1193,Z6020,Z1193,Z1193⟩,⟨Z2083,Z6990,Z2083,Z2083⟩,(R Z2998 u124 124)⟩,⟨⟨(R u65 Z447 65),(R (R Z5440 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1360,Z6246,Z1360,Z1360⟩,⟨(R u45 Z2335 45),Z7251,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3489⟩,⟨⟨Z724,Z5604,Z724,Z724⟩,⟨(R u93 Z1528 93),Z6578,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2576 49),Z7680,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3843⟩,⟨⟨(R u84 Z1027 84),(R Z5763 u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1814 u103 103),Z6808,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u63 Z2795 63),Z4494⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4520,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1032 84),Z5781,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1821,Z6826,Z1821,Z1821⟩,Z2817⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z5160,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1198,Z6036,Z1198,Z1198⟩,⟨(R u109 Z2116 109),Z7025,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u12 Z472 12),Z5455,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1374,Z6272,Z1374,Z1374⟩,⟨(R u109 Z2357 109),Z7307,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3500⟩,⟨⟨(R u80 Z755 80),(R Z5617 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1533 93),Z6588,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2588 49),Z7701,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3855⟩⟩,⟨⟨⟨Z35,(R Z4592 u103 103),Z35,Z35⟩,⟨(R u93 Z1083 93),(R Z5830 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1860,Z6887,Z1860,Z1860⟩,(R u64 (R u40 Z2854 40) 64)⟩,⟨⟨Z281,(R Z5227 u103 103),Z281,Z281⟩,⟨Z1236,Z6082,Z1236,Z1236⟩,⟨(R u108 Z2176 108),Z7084,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u12 Z518 12),(R (R Z5496 u60 60) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1413,Z6412,Z1413,Z1413⟩,⟨(R u109 Z2412 109),Z7360,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5660 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),Z6714,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2650 u20 20) u60 60),(R Z4160 u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4700 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1128,Z5942,Z1128,Z1128⟩,⟨Z1960,Z6915,Z1960,Z1960⟩,(R u49 Z2895 49)⟩,⟨⟨(R u8 Z310 8),Z5279,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1309,Z6128,Z1309,Z1309⟩,⟨Z2241,Z7116,Z2241,Z2241⟩,Z3320⟩,⟨⟨Z564,(R (R Z5539 u60 60) u124 124),Z564,Z564⟩,⟨(R u93 Z1485 93),Z6470,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2516 113),Z7506,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3649⟩,⟨⟨Z934,Z5694,Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6739,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2714 113),Z4334⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5118,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,Z5990,Z1154,Z1154⟩,⟨Z1989,Z6960,Z1989,Z1989⟩,Z2978⟩,⟨⟨(R u8 Z365 8),(R (R Z5310 u60 60) u124 124),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1347,Z6192,Z1347,Z1347⟩,⟨(R u109 Z2317 109),Z7186,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3454⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5574 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),Z6524,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2549 113),Z7568,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3774⟩,⟨⟨(R u84 Z1016 84),Z5736,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1761,Z6773,Z1761,Z1761⟩,Z2773,(R (R Z4412 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4540,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1036 84),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1828,Z6836,Z1828,Z1828⟩,(R Z2836 u103 103)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u8 Z1204 8),Z6052,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2133,Z7041,Z2133,Z2133⟩,(R Z3049 u124 124)⟩,⟨⟨Z491,Z5459,Z491,Z491⟩,⟨Z1389,Z6284,Z1389,Z1389⟩,⟨(R u109 Z2361 109),Z7311,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3527⟩,⟨⟨(R u80 Z759 80),(R Z5627 u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1553,Z6656,Z1553,Z1553⟩,⟨(R u113 Z2602 113),Z7725,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4610 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1101,(R (R Z5844 u60 60) u124 124),Z1101,Z1101⟩,⟨(R u109 Z1905 109),Z6895,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u40 Z2859 40)⟩,⟨⟨Z292,Z5233,Z292,Z292⟩,⟨(R u84 Z1245 84),Z6096,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2187,Z7090,Z2187,Z2187⟩,(R u64 (R u63 Z3216 63) 64)⟩,⟨⟨Z531,(R (R Z5503 u60 60) u124 124),Z531,Z531⟩,⟨(R u12 Z1425 12),Z6430,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u49 Z2490 49),Z7386,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5668,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),Z6719,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R Z2654 u20 20) u60 60),Z4182⟩⟩,⟨⟨⟨Z87,(R (R Z4722 u60 60) u124 124),Z87,Z87⟩,⟨Z1135,Z5960,Z1135,Z1135⟩,⟨Z1970,Z6921,Z1970,Z1970⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z347 u72 72),(R Z5286 u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1327,Z6136,Z1327,Z1327⟩,⟨(R u108 Z2279 108),Z7128,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3333⟩,⟨⟨(R u12 Z579 12),(R Z5551 u103 103),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1489 93),Z6478,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2521 113),Z7510,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3715⟩,⟨⟨(R Z959 u20 20),Z5700,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6748,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2734,Z4350⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5129,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1169,Z6006,Z1169,Z1169⟩,⟨(R u40 (R u8 Z2039 8) 40),Z6972,(R u40 (R u8 Z2039 8) 40),(R u40 (R u8 Z2039 8) 40)⟩,Z2990⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z5425,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1353,Z6212,Z1353,Z1353⟩,⟨(R u109 Z2323 109),Z7206,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3460⟩,⟨⟨(R Z694 u16 16),(R (R Z5581 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1505 29),Z6548,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2553 113),Z7634,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3797⟩,⟨⟨(R u84 Z1020 84),Z5745,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1786,Z6777,Z1786,Z1786⟩,Z2778,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4548,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1040 84),(R (R Z5804 u60 60) u124 124),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u40 Z1837 40),Z6845,(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2840⟩,⟨⟨(R u65 Z239 65),(R (R Z5180 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u8 Z1215 8),Z6058,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2156,Z7056,Z2156,Z2156⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z504,(R Z5473 u103 103),Z504,Z504⟩,⟨Z1400,Z6362,Z1400,Z1400⟩,⟨(R u109 Z2365 109),Z7330,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3536⟩,⟨⟨(R u80 Z813 80),(R (R Z5635 u60 60) u124 124),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6674,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2612 113),Z7757,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1112,(R (R Z5857 u60 60) u124 124),Z1112,Z1112⟩,⟨(R u40 Z1925 40),Z6904,(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z2879⟩,⟨⟨(R Z296 u72 72),(R Z5250 u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1281 93),Z6108,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2212 u44 44),Z7096,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨Z555,Z5522,Z555,Z555⟩,⟨(R u84 Z1444 84),Z6440,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u113 Z2508 113),Z7489,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3617⟩,⟨⟨Z908,Z5675,Z908,Z908⟩,⟨(R u64 Z1624 64),Z6725,(R u64 Z1624 64),(R u64 Z1624 64)⟩,Z2666,(R Z4222 u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5093,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1142,Z5968,Z1142,Z1142⟩,⟨(R Z1974 u104 104),Z6930,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2942⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5295 u60 60) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1335,Z6154,Z1335,Z1335⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z7143,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,Z3395⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z5561 u103 103),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 Z1493 93),Z6486,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2525 49),Z7518,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3733⟩,⟨⟨(R u84 Z969 84),(R (R Z5714 u60 60) u124 124),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1735,Z6754,Z1735,Z1735⟩,Z2755,Z4380⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5140 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1186,Z6014,Z1186,Z1186⟩,⟨(R u40 (R u8 Z2046 8) 40),Z6982,(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u65 Z440 65),Z5434,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1357,Z6228,Z1357,Z1357⟩,⟨(R u109 Z2328 109),Z7238,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3465⟩,⟨⟨(R u80 Z711 80),(R (R Z5595 u60 60) u124 124),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1509 29),Z6556,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2557 113),Z7643,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3823⟩,⟨⟨(R u84 Z1024 84),Z5757,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1801,Z6797,Z1801,Z1801⟩,Z2783,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4568,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),(R (R Z5814 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1852 108),Z6870,(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u64 (R u40 Z2848 40) 64)⟩,⟨⟨(R u8 Z261 8),(R (R Z5187 u60 60) u124 124),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1229,Z6066,Z1229,Z1229⟩,⟨(R u108 Z2165 108),Z7062,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u64 Z3171 64)⟩,⟨⟨(R Z509 u76 76),Z5479,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1409,Z6402,Z1409,Z1409⟩,⟨(R u45 Z2395 45),Z7350,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3572⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z5647 u60 60) u124 124),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1567 29),Z6692,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2616 113),Z7789,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4682 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1118,(R (R Z5866 u60 60) u124 124),Z1118,Z1118⟩,⟨(R u40 Z1940 40),Z6908,(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R (R Z2890 u104 104) u128 128)⟩,⟨⟨Z300,(R (R Z5265 u60 60) u124 124),Z300,Z300⟩,⟨(R u93 Z1293 93),Z6120,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2223 108),Z7108,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R Z560 u76 76),Z5533,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1470 29),Z6454,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2512 113),Z7495,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3639⟩,⟨⟨(R u84 Z923 84),(R Z5682 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u80 Z1644 80),Z6732,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R Z2675 u124 124),Z4246⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5110,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1146,Z5982,Z1146,Z1146⟩,⟨(R u40 Z1982 40),Z6949,(R u40 Z1982 40),(R u40 Z1982 40)⟩,(R Z2967 u60 60)⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z5303,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1343,Z6172,Z1343,Z1343⟩,⟨(R (R u45 Z2312 45) u61 61),Z7168,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3434⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5567,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1497 93),Z6512,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2529 49),Z7533,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3741⟩,⟨⟨Z979,Z5723,Z979,Z979⟩,⟨Z1751,Z6766,Z1751,Z1751⟩,Z2769,Z4402⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z5148,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1194,Z6022,Z1194,Z1194⟩,⟨(R u45 Z2084 45),Z6992,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2999⟩,⟨⟨(R u65 Z452 65),Z5441,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1362,Z6248,Z1362,Z1362⟩,⟨(R u45 Z2336 45),Z7254,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3493⟩,⟨⟨(R Z745 u16 16),(R (R Z5605 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1529 93),Z6580,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2577 49),Z7688,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3847⟩,⟨⟨(R u84 Z1028 84),(R Z5764 u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1815,Z6809,Z1815,Z1815⟩,(R u63 Z2796 63),Z4500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25899 ok25899)
