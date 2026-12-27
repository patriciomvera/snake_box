import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s33107 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 9002803822876323872788) (lf 57349)) (node (lf 15637881009) (lf 136352529563702) (lf 15637881009) (lf 15637881009)) (node (lf 15638143113) (lf 1008900880974069804) (lf 15638143113) (lf 15638143113)) (node (lf 16443547845) (lf 828747553519894548) (lf 16443547845) (lf 16443547845))) (node (node (lf 1122439) (lf 3539291) (lf 8560036937906308562980) (lf 1122439)) (node (lf 8781442908838841073806) (lf 1135023662652096579) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965261) (lf 7896026217641687826484) (lf 7583965261) (lf 7583965261)) (node (lf 132507057823949) (lf 1071971070926241872) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161191059) (lf 963859940924637212) (lf 9076770962947600744504) (lf 14161191059)) (node (lf 65424633159703) (lf 7896026204447548293148) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 7822338327135587500096) (lf 135804116164759) (lf 135804116164759)) (node (lf 16309182643) (lf 7231790286609372577804) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478164998020038606860) (lf 1080971124496269356) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107757) (lf 954868679756480542) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 9298167937122211463254) (lf 16980353237) (lf 16980353237)) (node (lf 8389566557) (lf 6789149494732342476814) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1597587) (lf 3506487) (lf 6125057705276382412822) (lf 1597587)) (node (lf 15772016811) (lf 1080969474624847936) (lf 15772016811) (lf 15772016811)) (node (lf 42336231399437) (lf 1135043457082949676) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577798375) (lf 747687708499165220) (lf 16577798375) (lf 16577798375))) (node (node (lf 3020136461) (lf 3309929) (lf 9076626836764408348708) (lf 3020136461)) (node (lf 106114751783085) (lf 136354475016259) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134419) (lf 1080962874132250676) (lf 14430134419) (lf 14430134419)) (node (lf 62129856700463) (lf 5534689829625983565832) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 810733704834072708) (lf 107214061027358) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7010591510958326464662) (lf 8855401011470265925660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384981) (lf 9298122889031309770816) (lf 14564384981) (lf 14564384981)) (node (lf 139104664461525) (lf 7674638245168773726220) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 303139) (lf 107214061289518) (lf 303139) (lf 303139)) (node (lf 4362543153) (lf 131948912164894) (lf 4362543153) (lf 4362543153)) (node (lf 6510338137) (lf 747682759421771784) (lf 6510338137) (lf 6510338137)) (node (lf 8389533761) (lf 7674674275065304383502) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 7969786155846221561878) (lf 10000375941)) (node (lf 130303739076749) (lf 1008918479804039244) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1116992774823395374) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712016103) (lf 1071947981182058534) (lf 16712016103) (lf 16712016103))) (node (node (lf 918828892453707908) (lf 3391869) (lf 8707836070477622345764) (lf 918828892453707908)) (node (lf 16308936883) (lf 819740897712521244) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771155) (lf 864791189248278582) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584194665) (lf 9002686722688942260232) (lf 7584194665) (lf 7584194665))) (node (node (lf 118209782145159) (lf 116559171977246) (lf 118209782145159) (lf 118209782145159)) (node (lf 136902151184567) (lf 1135001672419213342) (lf 136902151184567) (lf 136902151184567)) (node (lf 1007711) (lf 8855401037858544992332) (lf 1007711) (lf 1007711)) (node (lf 136905775538391) (lf 8781713105571002810380) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 125906229502117) (lf 819754092724666420) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940561512599404548) (lf 1135039055815114782) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925349) (lf 747682759690207244) (lf 1925349) (lf 1925349)) (node (lf 3457291) (lf 8560262105793049591822) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4764917767) (lf 3244369) (lf 7969930271034297679894) (lf 4764917767)) (node (lf 91277957880799342247591950) (lf 131952334995534) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 52232104501263) (lf 1080959575597367342) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040943819) (lf 1098979474550980664) (lf 16040943819) (lf 16040943819))) (node (node (lf 3288457229) (lf 878297595318222876) (lf 8560226095687728234544) (lf 3288457229)) (node (lf 134702322573461) (lf 8855211860285916020764) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254343) (lf 1080963973643878454) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507191877809) (lf 8707836055084459556872) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5973155849) (lf 138546787147806) (lf 5973155849) (lf 5973155849)) (node (lf 94905178124558540946620442) (lf 963869282075574302) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 1135024762163740750) (lf 1810525) (lf 1810525)) (node (lf 136905775456473) (lf 8559964868217642598414) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416508069) (lf 1135014320561684532) (lf 12416508069) (lf 12416508069)) (node (lf 13356277897) (lf 9297969755648862617644) (lf 13356277897) (lf 13356277897)) (node (lf 7852597349) (lf 738668412469018638) (lf 7852597349) (lf 7852597349)) (node (lf 3440927) (lf 9002686729286012026900) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3522863) (lf 7969822183543728963604) (lf 1138821)) (node (lf 1044936280432230564) (lf 918839888039215168) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1044953874094915720) (lf 8265096202707324796972) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1892455) (lf 1062934734143586324) (lf 1892455) (lf 1892455))) (node (node (lf 80396297311661228071944203) (lf 3440993) (lf 7231916400593078714404) (lf 80396297311661228071944203)) (node (lf 35737416622125) (lf 1080981565829988419) (lf 35737416622125) (lf 35737416622125)) (node (lf 16174948557) (lf 9297978767246163886132) (lf 16174948557) (lf 16174948557)) (node (lf 132507057627309) (lf 1099008061853302892) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7748434236364146507923) (lf 1080971123422527516) (lf 9076689904751377694788) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 918820091125661724) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 1117004870659440704) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329169461) (lf 6493929530858903093260) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 121506572181645) (lf 1135001675037114412) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592303) (lf 136352327270430) (lf 4362592303) (lf 4362592303)) (node (lf 16980353181) (lf 1117024664016519264) (lf 16980353181) (lf 16980353181)) (node (lf 16980541676) (lf 8781397854696597929998) (lf 16980541676) (lf 16980541676)))) (node (node (node (lf 1409359877) (lf 3473723) (lf 7305649325995941199894) (lf 1409359877)) (node (lf 26941055082509) (lf 136352327295040) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 7822230230848925761582) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911015) (lf 891802896575283236) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049483) (lf 3162479) (lf 8560172045895129923620) (lf 95118293049483)) (node (lf 132504104607919) (lf 136355549306992) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972369477) (lf 8855392017465150701620) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192058031) (lf 7969660047360073564168) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7822230220957683957892) (lf 100066497314846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651826838) (lf 9298239962830412316700) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885015) (lf 9298239982621621616704) (lf 16711885015) (lf 16711885015)) (node (lf 9298276040563618513108) (lf 8707691942095406694412) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1368227) (lf 1008901980485435427) (lf 1368227) (lf 1368227)) (node (lf 12953526449) (lf 1008922871206674462) (lf 12953526449) (lf 12953526449)) (node (lf 15101321425) (lf 891797947497889800) (lf 15101321425) (lf 15101321425)) (node (lf 211114554949696) (lf 8781478919489890746382) (lf 211114554949696) (lf 211114554949696)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 9002803823975835500566) (lf 13221666949)) (node (lf 1062944631225090188) (lf 136353132675139) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132620) (lf 7822284274044454305838) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175145189) (lf 882802294390292528) (lf 16175145189) (lf 16175145189))) (node (node (lf 5301854223) (lf 3506557) (lf 7305793449980110340134) (lf 5301854223)) (node (lf 8929043885775664726162) (lf 963856087935860764) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307415701) (lf 1116998272918487094) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584194609) (lf 7674638242969750470664) (lf 7584194609) (lf 7584194609))) (node (node (lf 963870385950048390) (lf 117653516083230) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16711622837) (lf 918829986595848222) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608356753915930) (lf 1117015866581188684) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712130743) (lf 6789068429939049660430) (lf 16712130743) (lf 16712130743))) (node (node (lf 56628540203047) (lf 98966985883700) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369609413) (lf 783720898397323308) (lf 15369609413) (lf 15369609413)) (node (lf 1925351) (lf 891797947766325260) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 9076770939857856561166) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208302727) (lf 3473749) (lf 8707836062781040951318) (lf 11208302727)) (node (lf 97318524510375) (lf 16643637315) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364581849158054887438) (lf 1117009267498057774) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1941613) (lf 936856485035114564) (lf 1941613) (lf 1941613))) (node (node (lf 5436219407) (lf 878301993364799516) (lf 9002983982254581809200) (lf 5436219407)) (node (lf 134702322458773) (lf 6715398554930970476572) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151174) (lf 8855392018564662329398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367919587536) (lf 8781713103371979554824) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1261056277933637640) (lf 810742501865848876) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1466539) (lf 1135006070465789982) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 136355548889166) (lf 6510321693) (lf 6510321693)) (node (lf 136905641238713) (lf 9076473702282449567758) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11879637129) (lf 100066497511478) (lf 11879637129) (lf 11879637129)) (node (lf 15638143175) (lf 8855256905078282829868) (lf 15638143175) (lf 15638143175)) (node (lf 7315693637) (lf 882790748645785614) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 7231862348601457147924) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3326259) (lf 8560226080294565445652) (lf 1138823)) (node (lf 1044936280432214152) (lf 105558351306816) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 5302231115) (lf 8855401020266358947884) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 792716006044074006) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 3539297) (lf 8560081973902582349860) (lf 11476787339)) (node (lf 62126769446959) (lf 136353804738646) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728595) (lf 7822338320538517733428) (lf 1728595) (lf 1728595)) (node (lf 139104127393965) (lf 6789032397843495747592) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5704491029) (lf 1134996726765027356) (lf 9002983999846767853648) (lf 5704491029)) (node (lf 135802505339063) (lf 1117004868243521564) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798001593970114710) (lf 1008911876090347584) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664576213) (lf 8559964867118130970636) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551960982613777399830) (lf 819750800632234030) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 963882476215304222) (lf 4228243487) (lf 4228243487)) (node (lf 6510338079) (lf 85221681618958) (lf 6510338079) (lf 6510338079)) (node (lf 16577847519) (lf 7674638246268285353998) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 9076536757075279380502) (lf 4630618117)) (node (lf 90671650296583557193433100) (lf 1135014321366990912) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939107644646129676) (lf 9297969756748374245422) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908841) (lf 1062939682415673380) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093893) (lf 3162487) (lf 8707755005684329529380) (lf 112710479093893)) (node (lf 16174817457) (lf 1135039055815114819) (lf 16174817457) (lf 16174817457)) (node (lf 51132995510293) (lf 8855401024664405458996) (lf 51132995510293) (lf 51132995510293)) (node (lf 1080995317913796782) (lf 6789077433839769534472) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3691175955) (lf 105557613084702) (lf 3691175955) (lf 3691175955)) (node (lf 3825655861) (lf 819749693805658142) (lf 3825655861) (lf 3825655861)) (node (lf 16711950553) (lf 1008918473160114252) (lf 16711950553) (lf 16711950553)) (node (lf 9298262528114529304756) (lf 7969930265536739541004) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 55528894341157) (lf 1080959575597277230) (lf 55528894341157) (lf 55528894341157)) (node (lf 614467) (lf 1008923970718318622) (lf 614467) (lf 614467)) (node (lf 1013431976714764496) (lf 1062934733338279944) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195139) (lf 7674737325460087685134) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3457357) (lf 7674674279463350894614) (lf 1006706695)) (node (lf 26941189349391) (lf 116559171977294) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028331806795) (lf 7896125293534955274286) (lf 61028331806795) (lf 61028331806795)) (node (lf 16712081641) (lf 1044931880975925296) (lf 16712081641) (lf 16712081641))) (node (node (lf 43433863667727) (lf 3244417) (lf 7969822198936891752496) (lf 43433863667727)) (node (lf 64324987297813) (lf 6641602571436743295004) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 7896125297933001785398) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129454063665) (lf 8781442887394336833544) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825393685) (lf 123151745310750) (lf 3825393685) (lf 3825393685)) (node (lf 499763) (lf 1008901980485435422) (lf 499763) (lf 499763)) (node (lf 1810587) (lf 1135043459230433356) (lf 1810587) (lf 1810587)) (node (lf 16577880247) (lf 6051207674188580175886) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282355879) (lf 963869287243235380) (lf 12282355879) (lf 12282355879)) (node (lf 12027736550504854511682) (lf 8855220876281263800364) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1990891) (lf 1062934733606715404) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 8781713106670514438158) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 8781695096670051434518) (lf 13355835527)) (node (lf 96218744414351) (lf 138551552344142) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412365) (lf 1117010367009701934) (lf 53331750412365) (lf 53331750412365)) (node (lf 68726792233005) (lf 1071964473856475204) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5436219401) (lf 918823944650850332) (lf 7305793459875714990136) (lf 5436219401)) (node (lf 1098977826827436180) (lf 1116988375568859164) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038939215052822) (lf 1117010367546572854) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1085497268139327664) (lf 6789041407241773760524) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 221203) (lf 918841537910636588) (lf 221203) (lf 221203)) (node (lf 4362575925) (lf 954863182198259742) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 1117010369559838804) (lf 8389369933) (lf 8389369933)) (node (lf 1121531563521802424) (lf 7231862345302922264590) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15637733513) (lf 963870386754863158) (lf 15637733513) (lf 15637733513)) (node (lf 15638077637) (lf 7896071249239915102252) (lf 15638077637) (lf 15638077637)) (node (lf 6778560549) (lf 936826796073680910) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 8560027921910960783380) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204363) (lf 3473717) (lf 9002983966861419020308) (lf 1204363)) (node (lf 11745468587) (lf 963875884313002048) (lf 11745468587) (lf 11745468587)) (node (lf 1053954476615417994) (lf 1117015864433705004) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798663) (lf 882790749182656534) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 3178857) (lf 7305739405685070168100) (lf 1155085)) (node (lf 7583703085) (lf 1080987066810892384) (lf 7583703085) (lf 7583703085)) (node (lf 14430150867) (lf 1117004869854134324) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368015970476) (lf 6493893499862860808200) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117108525670547) (lf 94562496643102) (lf 117108525670547) (lf 117108525670547)) (node (lf 100617327796375) (lf 136349911466012) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 8855392024062220468288) (lf 6510288983) (lf 6510288983)) (node (lf 139104933028021) (lf 7305649320498383061004) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1835164) (lf 878307492130979886) (lf 1835164) (lf 1835164)) (node (lf 12819292335) (lf 1135019264605519902) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 698136016694919176) (lf 15101321431) (lf 15101321431)) (node (lf 16510599358) (lf 8781442890692871716878) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 6789194535126662774806) (lf 9463472261)) (node (lf 130303739125901) (lf 954875282128011340) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 7822239238048180518958) (lf 130305886871693) (lf 130305886871693)) (node (lf 197919610052710) (lf 891803996086911014) (lf 197919610052710) (lf 197919610052710))) (node (node (lf 918820095354028164) (lf 3449251) (lf 8781587017975575740452) (lf 918820095354028164)) (node (lf 7717969971) (lf 138555109695612) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726248130400632852) (lf 1117015864970575924) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913489) (lf 7969669054559328321544) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3691175943) (lf 112163272884254) (lf 3691175943) (lf 3691175943)) (node (lf 106115288719541) (lf 963864884028997662) (lf 106115288719541) (lf 106115288719541)) (node (lf 761931) (lf 7896161338824648720460) (lf 761931) (lf 761931)) (node (lf 1684411689229664342) (lf 8707836057283482812428) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 12148121765) (lf 1135002774548742190) (lf 12148121765) (lf 12148121765)) (node (lf 1663171) (lf 1080987063388209182) (lf 1663171) (lf 1663171)) (node (lf 876611) (lf 698136016963354636) (lf 876611) (lf 876611)) (node (lf 3449251) (lf 8560226076996030562318) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543626759) (lf 3408207) (lf 9076626829067826954262) (lf 1543626759)) (node (lf 61026184060943) (lf 117653516173379) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806735) (lf 9298077843139431333934) (lf 61028331806735) (lf 61028331806735)) (node (lf 109412288176133265261412394) (lf 1107982275759226928) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 11678113930) (lf 107212852936732) (lf 7674737344151785357360) (lf 11678113930)) (node (lf 101716973740197) (lf 774704903049543708) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 9298077847537477845046) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107217) (lf 7969930263337716285448) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5973155863) (lf 16644333598) (lf 5973155863) (lf 5973155863)) (node (lf 516139) (lf 819754091852234782) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 1135023662652096590) (lf 1728715) (lf 1728715)) (node (lf 9150697582724241866934) (lf 7231799294908138962958) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15503646887) (lf 1080962874132160564) (lf 15503646887) (lf 15503646887)) (node (lf 1035945575395639430) (lf 7822230229749414133804) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990819) (lf 698140415144149006) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 7674521155976508391444) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 7231871364596804927524) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 1080980469741125716) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223439) (lf 9298167915131978907694) (lf 6510223439) (lf 6510223439)) (node (lf 139104127639757) (lf 1071965573368102982) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1225023082331226120) (lf 85767142006812) (lf 9076689898154307928120) (lf 1225023082331226120)) (node (lf 31339772698647) (lf 8855247889082935050268) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 1117024661197946934) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662547) (lf 5534689831825006821388) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286173) (lf 963864884029186092) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 136351656099870) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 9298239993616737894484) (lf 15101305037) (lf 15101305037)) (node (lf 1024123) (lf 8560027918612425900046) (lf 1024123) (lf 1024123))) (node (node (lf 12416491657) (lf 1080963977066709046) (lf 12416491657) (lf 12416491657)) (node (lf 15637979273) (lf 7896125292435443646508) (lf 15637979273) (lf 15637979273)) (node (lf 15638241445) (lf 1071941932995690510) (lf 15638241445) (lf 15638241445)) (node (lf 3375405) (lf 6789194534027151147028) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 548871) (lf 3408175) (lf 7231952420594004721684) (lf 548871)) (node (lf 15637815433) (lf 1135007172595253302) (lf 15637815433) (lf 15637815433)) (node (lf 1044953874766020804) (lf 1080958476085739564) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16443547813) (lf 882790749048438804) (lf 16443547813) (lf 16443547813))) (node (node (lf 1122437) (lf 3318163) (lf 8707610890496253411364) (lf 1122437)) (node (lf 8781505959783715651726) (lf 1135023667417153620) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7584096337) (lf 8264961099116549947444) (lf 7584096337) (lf 7584096337)) (node (lf 132507057823917) (lf 1062968269717995608) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013723795) (lf 963856087936163868) (lf 8707908139066776682552) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 8855256896282189807644) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122609976533143) (lf 7896125303430559924288) (lf 122609976533143) (lf 122609976533143)) (node (lf 1108019665060905138) (lf 7674512144379207122956) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10537312397) (lf 136350985904172) (lf 10537312397) (lf 10537312397)) (node (lf 8389107741) (lf 963875879145439262) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 1117024663345430614) (lf 14832803997) (lf 14832803997)) (node (lf 8389566525) (lf 7674593210272011567118) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 6493992586751244533782) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 1080969471201927232) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162629) (lf 7084360467899201519662) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257831) (lf 792723704772952100) (lf 15638257831) (lf 15638257831))) (node (node (lf 5167620109) (lf 3342697) (lf 7305793448880598712356) (lf 5167620109)) (node (lf 132503030849709) (lf 136354475827296) (lf 132503030849709) (lf 132503030849709)) (node (lf 16309182611) (lf 136351522078772) (lf 16309182611) (lf 16309182611)) (node (lf 13503521126143666995246) (lf 6493920521460625080328) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 954848892909928580) (lf 98966985670686) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 1117010365801742364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043093) (lf 1117015865775882304) (lf 136903762043093) (lf 136903762043093)) (node (lf 139104664461493) (lf 7969786150348663422988) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 319523) (lf 954858789453594670) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 16643637278) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510288977) (lf 792718755695558664) (lf 6510288977) (lf 6510288977)) (node (lf 8389402689) (lf 7969822180245194080270) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 8560081966206000955414) (lf 11074117765)) (node (lf 792728653582860428) (lf 1080976071694614604) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898132676) (lf 9297978763947629002798) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16712016103) (lf 828759092217905179) (lf 16712016103) (lf 16712016103))) (node (node (lf 1171471) (lf 3416479) (lf 6789194543922755797030) (lf 1171471)) (node (lf 12282388627) (lf 918820090991067164) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319253) (lf 7896071254737473241142) (lf 134704470319253) (lf 134704470319253)) (node (lf 62129722695761) (lf 9076473698983914684424) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 100065692762246) (lf 116553870237726) (lf 100065692762246) (lf 100065692762246)) (node (lf 16711622839) (lf 810743593928343582) (lf 16711622839) (lf 16711622839)) (node (lf 680011) (lf 1117010369022967884) (lf 680011) (lf 680011)) (node (lf 136905775538359) (lf 5534689832924518449166) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 8412526040113556504708) (lf 864790095440904244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940565910645915652) (lf 138555109113886) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990885) (lf 792718755963994124) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 8707836058382994440206) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4765048839) (lf 3375445) (lf 8560226081394077073430) (lf 4765048839)) (node (lf 91277957943850287122169870) (lf 131948912164931) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028197523471) (lf 136351119425582) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943787) (lf 1107986673805738040) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435940877) (lf 810737553593761820) (lf 8707800048277673082928) (lf 5435940877)) (node (lf 101716973625493) (lf 1116987276057215004) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 136351656296502) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057856721) (lf 9002983960264349253640) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1261038683465875464) (lf 138551552344094) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1564851) (lf 1008905279020367902) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 1080987063388209230) (lf 6510321749) (lf 6510321749)) (node (lf 136905775456441) (lf 8707538820807587446798) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11208532105) (lf 864791194952532022) (lf 11208532105) (lf 11208532105)) (node (lf 14564335815) (lf 7822239236948668891180) (lf 14564335815) (lf 14564335815)) (node (lf 7047258181) (lf 747682759824424974) (lf 7047258181) (lf 7047258181)) (node (lf 3473695) (lf 6125057704176870785044) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 8707691946493453205524) (lf 1204357)) (node (lf 1044931881714614408) (lf 918839882200670272) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1044953874766020744) (lf 8855392013067104190508) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 7449944167) (lf 738675561106538518) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3473761) (lf 7305703376888051138596) (lf 9597722763)) (node (lf 3288719405) (lf 1080981571400237142) (lf 3288719405) (lf 3288719405)) (node (lf 132506252353741) (lf 8265006135112823734324) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127590605) (lf 5239505895649074839560) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1220629) (lf 136350381867036) (lf 8560262135479863541828) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 7822338307344378200092) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571222) (lf 9298077853035035983936) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104933028083) (lf 6789077436038792790028) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 990878240020267148) (lf 1135014320024813612) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592287) (lf 1135012667535654942) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 9298240000213807661152) (lf 1826911) (lf 1826911)) (node (lf 16980541660) (lf 9002758783581515202574) (lf 16980541660) (lf 16980541660)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 7674584207470803320854) (lf 2483101701)) (node (lf 59926672416805) (lf 136352529645632) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947140) (lf 7896017207143898185774) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781959) (lf 936838887815544859) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479093899) (lf 3285391) (lf 7674737337554715590692) (lf 112710479093899)) (node (lf 12953460909) (lf 136355548889155) (lf 12953460909) (lf 12953460909)) (node (lf 46734814781461) (lf 1117009267900710964) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194287) (lf 6051207670890045292552) (lf 16175194287) (lf 16175194287))) (node (node (lf 954862087519248516) (lf 100060054863902) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653868811560468630) (lf 1135043456009207836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 1135043458425126976) (lf 15101272277) (lf 15101272277)) (node (lf 9298276040563618513076) (lf 7674728317161321299980) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1400995) (lf 1008901984982138926) (lf 1400995) (lf 1400995)) (node (lf 106115624272048) (lf 1080980466318344222) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101305049) (lf 936833943771676680) (lf 15101305049) (lf 15101305049)) (node (lf 211113749512256) (lf 9002839848374808018958) (lf 211113749512256) (lf 211113749512256)))) (node (node (node (lf 13221798021) (lf 3375437) (lf 9076590800270807924758) (lf 13221798021)) (node (lf 1062946280693858444) (lf 136353133649996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854107422429315212) (lf 7896071250339426730030) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175145189) (lf 891809493645049904) (lf 16175145189) (lf 16175145189))) (node (node (lf 5301985295) (lf 3539325) (lf 7231952435987167510576) (lf 5301985295)) (node (lf 1482805) (lf 1008892084880654364) (lf 1482805) (lf 1482805)) (node (lf 134704738771093) (lf 9298023804341949300790) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722499121) (lf 7969786148149640167432) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117659959222406) (lf 117660831105054) (lf 117659959222406) (lf 117659959222406)) (node (lf 16711688377) (lf 95662746484766) (lf 16711688377) (lf 16711688377)) (node (lf 1827037) (lf 9298167931624653324364) (lf 1827037) (lf 1827037)) (node (lf 136905775440055) (lf 7674512145478718750734) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10847144912193109418018) (lf 98961281540148) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15369674949) (lf 7822203208151649861676) (lf 15369674949) (lf 15369674949)) (node (lf 1990887) (lf 936833944040112140) (lf 1990887) (lf 1990887)) (node (lf 3375385) (lf 8707908115977032499214) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355786375) (lf 3539285) (lf 8781623039076013375510) (lf 13355786375)) (node (lf 131403519221931) (lf 16644595790) (lf 131403519221931) (lf 131403519221931)) (node (lf 100949364644900102929465358) (lf 9298113871936450363438) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930637) (lf 972885282054144068) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3288440841) (lf 864780749122306076) (lf 9076770958549554233392) (lf 3288440841)) (node (lf 828761849185206420) (lf 783712102304301084) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103366625961301253300994070) (lf 1117009268034928694) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1085498367919587504) (lf 5534662810227242549260) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1269787) (lf 864785697394393132) (lf 1269787) (lf 1269787)) (node (lf 1466523) (lf 864791188308672542) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 1135039055815114830) (lf 6241820749) (lf 6241820749)) (node (lf 136905641107641) (lf 6125057700878335901710) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15637815463) (lf 100060793167926) (lf 15637815463) (lf 15637815463)) (node (lf 14564253833) (lf 1116992774689177644) (lf 14564253833) (lf 14564253833)) (node (lf 7315693605) (lf 891797947900542990) (lf 7315693605) (lf 7315693605)) (node (lf 3195173) (lf 7305649324896429572116) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 8707800032884510294036) (lf 1204359)) (node (lf 1400875) (lf 107215269249088) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 1117010366875484204) (lf 15772262603) (lf 15772262603)) (node (lf 7986864231) (lf 828744798566572054) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624270987) (lf 3162467) (lf 9002803831672416895012) (lf 13624270987)) (node (lf 7583703087) (lf 1135024764781297750) (lf 7583703087) (lf 7583703087)) (node (lf 5839167571) (lf 7896125296833490157620) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368016167116) (lf 7674476113383164837896) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5704687637) (lf 1134992876326379548) (lf 8707908152260916215888) (lf 5704687637)) (node (lf 101717107859607) (lf 9298077833243826683932) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 1080969471202017344) (lf 1777753) (lf 1777753)) (node (lf 139104664576181) (lf 8707538819708075819020) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551960982613777399822) (lf 878301994572759086) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575607) (lf 1008918473160097822) (lf 12953575607) (lf 12953575607)) (node (lf 6376054863) (lf 96767426125872) (lf 6376054863) (lf 6376054863)) (node (lf 16577847487) (lf 7969786151448175050766) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 6494001593950499291158) (lf 2483200005)) (node (lf 90673421238059478307651620) (lf 112161125417036) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323595) (lf 7084369475098456277038) (lf 130306155323595) (lf 130306155323595)) (node (lf 1621357445551800420) (lf 792724804284579878) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 112711552835717) (lf 3252619) (lf 7969930278730879074340) (lf 112711552835717)) (node (lf 1080969475564880044) (lf 1135039060579942512) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 64327135043605) (lf 1117010367412355124) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 7231799291609604079624) (lf 1974385) (lf 1974385))) (node (node (lf 5838659603) (lf 107215269134366) (lf 5838659603) (lf 5838659603)) (node (lf 4362543159) (lf 864785690750451742) (lf 4362543159) (lf 4362543159)) (node (lf 1117015867454570708) (lf 1080976068271784012) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 9298276040562678857908) (lf 8560226075896518934540) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10773348923200854310916) (lf 136351120121902) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 680003) (lf 1080981565829988382) (lf 680003) (lf 680003)) (node (lf 843877) (lf 1071941932593037320) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 7969885230639977381902) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543577607) (lf 3490125) (lf 7969822184643240591382) (lf 1543577607)) (node (lf 34637904994343) (lf 116553870327875) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232238784583) (lf 8265060175009817395246) (lf 52232238784583) (lf 52232238784583)) (node (lf 16712081641) (lf 1062946279485440048) (lf 16712081641) (lf 16712081641))) (node (node (lf 95667109314694) (lf 3277185) (lf 8560118009296671146032) (lf 95667109314694)) (node (lf 93089501971846011145191444) (lf 6715389547731715719196) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8117540287063797563540) (lf 8265060179407863906358) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7583965233) (lf 7674674271766769500168) (lf 7583965233) (lf 7583965233))) (node (node (lf 5972877333) (lf 131952334995486) (lf 5972877333) (lf 5972877333)) (node (lf 499755) (lf 1080959575597105182) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 1008922871206674510) (lf 1827027) (lf 1827027)) (node (lf 16577781975) (lf 6124994650483552600078) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745419399) (lf 963869282075697204) (lf 11745419399) (lf 11745419399)) (node (lf 12027736546106338197510) (lf 1116988376642601004) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925315) (lf 1098963530625744908) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 6493929535256949604372) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3539287) (lf 9003056025554968707094) (lf 11208417415)) (node (lf 131403384971431) (lf 963886874261880899) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843434573) (lf 9298122879135705120814) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091627) (lf 936857584546742342) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1225005487863463944) (lf 918820090991370268) (lf 7674728341350577111096) (lf 1225005487863463944)) (node (lf 1098979476296204436) (lf 9297942725255005323292) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103367511432038389123694614) (lf 9298122883533751631926) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1990771) (lf 7305550241306580729868) (lf 1990771) (lf 1990771))) (node (node (lf 1286299) (lf 94568939372588) (lf 1286299) (lf 1286299)) (node (lf 4362575917) (lf 963870381587218462) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 8855446078252865290324) (lf 6241755165) (lf 6241755165)) (node (lf 9187586568371679461560) (lf 7305649321597894688782) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12416589989) (lf 963870381587324982) (lf 12416589989) (lf 12416589989)) (node (lf 14027366537) (lf 8855301941074556616748) (lf 14027366537) (lf 14027366537)) (node (lf 15906709733) (lf 972862741193359374) (lf 15906709733) (lf 15906709733)) (node (lf 3211559) (lf 9076536755975767752724) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335435) (lf 3359031) (lf 8707908119275567382548) (lf 1335435)) (node (lf 11611234443) (lf 963875879145463872) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 9298167914032467279916) (lf 1679437) (lf 1679437)) (node (lf 7986798631) (lf 972862741730230294) (lf 7986798631) (lf 7986798631))) (node (node (lf 3020005387) (lf 3211625) (lf 7674674287159932289060) (lf 3020005387)) (node (lf 7583834161) (lf 1080987063388209219) (lf 7583834161) (lf 7583834161)) (node (lf 16309199059) (lf 9298077846437966217268) (lf 16309199059) (lf 16309199059)) (node (lf 9298226494919463764140) (lf 6789041405042750504968) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516339626117) (lf 107213926793246) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 8855392004271011168284) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288981) (lf 1117009268706017344) (lf 6510288981) (lf 6510288981)) (node (lf 136905641205973) (lf 7674584201973245181964) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 15033958556) (lf 918841538044854318) (lf 15033958556) (lf 15033958556)) (node (lf 1564855) (lf 116553870327838) (lf 1564855) (lf 1564855)) (node (lf 1843423) (lf 698139315229851656) (lf 1843423) (lf 1843423)) (node (lf 15973728446) (lf 9002803819577788989454) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 7231916392896497319958) (lf 10000343173)) (node (lf 97318390243469) (lf 954875276826345539) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 7896026214343152943150) (lf 114912724033677) (lf 114912724033677)) (node (lf 197919610052708) (lf 936839992360697894) (lf 197919610052708) (lf 197919610052708))) (node (node (lf 918828891447050372) (lf 3187075) (lf 9002947946860493013028) (lf 918828891447050372)) (node (lf 92487031301390908245950482) (lf 774704900767727644) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974708232082422267924) (lf 1117024661063729204) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856913457) (lf 8559964864919107715080) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5838921751) (lf 10939383838) (lf 5838921751) (lf 5838921751)) (node (lf 12416639157) (lf 1008900880973791262) (lf 12416639157) (lf 12416639157)) (node (lf 1007709) (lf 8855392030659290234956) (lf 1007709) (lf 1007709)) (node (lf 1684411689229664310) (lf 9002983962463372509196) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 11611185285) (lf 1135002771931029550) (lf 11611185285) (lf 11611185285)) (node (lf 1728707) (lf 136354475016222) (lf 1728707) (lf 1728707)) (node (lf 942147) (lf 698139315498287116) (lf 942147) (lf 942147)) (node (lf 3482023) (lf 8707800029585975410702) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 7969876227838769135638) (lf 2617368583)) (node (lf 25841409253391) (lf 117660831105102) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556295) (lf 954858784151945262) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040960235) (lf 882806692436803640) (lf 16040960235) (lf 16040960235))) (node (node (lf 11678113926) (lf 774708756574732316) (lf 7969885249331675054128) (lf 11678113926)) (node (lf 101716973740181) (lf 7822194192156302082076) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834291348) (lf 954863182198456374) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192107185) (lf 8560226073697495678984) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3825377289) (lf 16643547166) (lf 3825377289) (lf 3825377289)) (node (lf 1007679) (lf 918833285130780702) (lf 1007679) (lf 1007679)) (node (lf 1728667) (lf 1008923970718318670) (lf 1728667) (lf 1728667)) (node (lf 136905775554793) (lf 7305586271203111387150) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100617059360903) (lf 136351521988660) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027382981) (lf 8264952087519248678956) (lf 14027382981) (lf 14027382981)) (node (lf 8929278100447367282850) (lf 675618017685717006) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 7969669061156398088212) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3440987) (lf 7305658340891777351716) (lf 1122313)) (node (lf 131404458745999) (lf 1080980466318344259) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583965263) (lf 1117024660661076014) (lf 7583965263) (lf 7583965263)) (node (lf 139104127639725) (lf 972891879123910736) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1204243) (lf 107212853329948) (lf 8560226100085774745656) (lf 1204243)) (node (lf 65424767508519) (lf 1116991674103791644) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 9298239977124063477814) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662515) (lf 6051198665889813790732) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478020865789331144716) (lf 1008900880973979692) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074909) (lf 1135007169977434142) (lf 4094074909) (lf 4094074909)) (node (lf 16980386013) (lf 1135043459767304276) (lf 16980386013) (lf 16980386013)) (node (lf 1007723) (lf 8781388847497343172622) (lf 1007723) (lf 1007723))) (node (node (lf 15637880997) (lf 1080963973643788342) (lf 15637880997) (lf 15637880997)) (node (lf 15638143185) (lf 8265060173910305767468) (lf 15638143185) (lf 15638143185)) (node (lf 16443613413) (lf 698140415546802196) (lf 16443613413) (lf 16443613413)) (node (lf 3391789) (lf 7674638249566820237332) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 7305739396888977145876) (lf 77978150488493595035746308)) (node (lf 15637880969) (lf 1135007169977540662) (lf 15637880969) (lf 15637880969)) (node (lf 972891882010476680) (lf 136350985207852) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15369543845) (lf 936833944576983060) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 3375457) (lf 8781397866791225835556) (lf 1138699)) (node (lf 8781505959783715618958) (lf 1008923970718318659) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716473473078771788) (lf 8855256909476329340980) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 139104396091597) (lf 1062977065811017832) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14161207443) (lf 1008892084880957468) (lf 9003074058645175894072) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1116992773615435804) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 8265060184905422045248) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 7969660049559096819724) (lf 2007157) (lf 2007157))) (node (node (lf 14832345237) (lf 136350985117740) (lf 14832345237) (lf 14832345237)) (node (lf 1564735) (lf 1008911876090232862) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 9298239994716249522262) (lf 16980353229) (lf 16980353229)) (node (lf 114852565098911132447113276) (lf 7969741115451901263886) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1089541) (lf 3359035) (lf 6789140491931134230550) (lf 1089541)) (node (lf 1417261) (lf 1080971125838446656) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 7527082325669036064814) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577847527) (lf 828752501791981604) (lf 16577847527) (lf 16577847527))) (node (node (lf 5167751181) (lf 3506539) (lf 7674728330355460833316) (lf 5167751181)) (node (lf 12953460911) (lf 1135030262339436640) (lf 12953460911) (lf 12953460911)) (node (lf 8929188018558074372242) (lf 1135006070466002996) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194347) (lf 6789068426640514777096) (lf 16175194347) (lf 16175194347))) (node (node (lf 954862087519248530) (lf 98960543219742) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653869361651925142) (lf 9298122869240100470812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272279) (lf 9298167925027583557696) (lf 15101272279) (lf 15101272279)) (node (lf 139104664330421) (lf 7231952416195958210572) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 417827) (lf 954858784151855150) (lf 417827) (lf 417827)) (node (lf 12953575609) (lf 138546787237918) (lf 12953575609) (lf 12953575609)) (node (lf 12986944728738600517712) (lf 828747552714588168) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 7584096321) (lf 8560117990604973473806) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 8707655918795945803798) (lf 13221601413)) (node (lf 1062946280693907620) (lf 1080976068271767619) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8117504253868195217548) (lf 7527136368864564609070) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908967) (lf 828759098861748272) (lf 1908967) (lf 1908967))) (node (node (lf 3154239499) (lf 3441021) (lf 7674638259462424887334) (lf 3154239499)) (node (lf 16308953267) (lf 85767141703708) (lf 16308953267) (lf 16308953267)) (node (lf 134705007239381) (lf 8265006136212335362102) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129722695729) (lf 7674584199774221926408) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117657878806662) (lf 116561319460894) (lf 117657878806662) (lf 117657878806662)) (node (lf 12953526453) (lf 819750793317302302) (lf 12953526453) (lf 12953526453)) (node (lf 1007699) (lf 9298122895628379537484) (lf 1007699) (lf 1007699)) (node (lf 16712130791) (lf 6051198666989325418510) (lf 16712130791) (lf 16712130791))) (node (node (lf 1368103) (lf 918833290969448500) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 7084333445201925619756) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 828747552983023628) (lf 1876163) (lf 1876163)) (node (lf 3408145) (lf 8781623034677966864398) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 8707800033984021921814) (lf 9597689991)) (node (lf 91277957943850287122137102) (lf 131954482479182) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465414) (lf 1135002771931119662) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 891820488761327684) (lf 15772246187) (lf 15772246187))) (node (node (lf 3288457225) (lf 819744752848519196) (lf 8781587024572645507120) (lf 3288457225)) (node (lf 134702591025317) (lf 9297933718055750565916) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 1135007169977630774) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507057856689) (lf 8707908112678497615880) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1261056275651919880) (lf 783720904101576748) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1564843) (lf 1080962874132037662) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 136354475016270) (lf 6510321741) (lf 6510321741)) (node (lf 136905775325369) (lf 8781325797102559870990) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15637733541) (lf 864791188510081078) (lf 15637733541) (lf 15637733541)) (node (lf 15638077639) (lf 7896026213243641315372) (lf 15638077639) (lf 15638077639)) (node (lf 7047258149) (lf 792718756098211854) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 6493992585651732906004) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 8560172037099036901396) (lf 1335429)) (node (lf 1044936279761125512) (lf 918841539252813888) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1044953874766004360) (lf 1117009267363840044) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 7986815079) (lf 747680004065943574) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476770955) (lf 3490145) (lf 7674638258362913259556) (lf 11476770955)) (node (lf 62125695688749) (lf 136353804476502) (lf 62125695688749) (lf 62125695688749)) (node (lf 16175079633) (lf 8855301945472603127860) (lf 16175079633) (lf 16175079633)) (node (lf 139104127590573) (lf 5460866824533992112136) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5704425491) (lf 136349911375900) (lf 8560262142076933308496) (lf 5704425491)) (node (lf 101717107957927) (lf 7896125283639350624284) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 954868679756595264) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641320661) (lf 7674521151578461880332) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10551816850382935736334) (lf 810743601377476654) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309039) (lf 112155421147166) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 1135043460572610656) (lf 6510338135) (lf 6510338135)) (node (lf 16980476124) (lf 9076545759876487626766) (lf 16980476124) (lf 16980476124)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 7969732112650693017622) (lf 4630585349)) (node (lf 59926672416781) (lf 1135012670153392192) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344237589254090412032012) (lf 8855247898978539700270) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781927) (lf 936838892849070116) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835723) (lf 3375473) (lf 7969885242734605287460) (lf 112711552835723)) (node (lf 16174686381) (lf 136355549569136) (lf 16174686381) (lf 16174686381)) (node (lf 64327403610181) (lf 9298113875234985246772) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040943791) (lf 6124994647185017716744) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237015) (lf 107214597963806) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 783720896249823262) (lf 1515577) (lf 1515577)) (node (lf 136904298930389) (lf 954875276826361932) (lf 136904298930389) (lf 136904298930389)) (node (lf 9298276040563618382004) (lf 7674737324360576057356) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1466531) (lf 1008901980485607470) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 136353669611550) (lf 565315) (lf 565315)) (node (lf 15101305041) (lf 972862740790706184) (lf 15101305041) (lf 15101305041)) (node (lf 3162371) (lf 9076626824669780443150) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7231862348606289805445) (lf 3391821) (lf 7231952421693516349462) (lf 7231862348606289805445)) (node (lf 1433647) (lf 1135019264605519939) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 8855301942174068244526) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712016101) (lf 936845489918836784) (lf 16712016101) (lf 16712016101))) (node (node (lf 25840603750411) (lf 3383707) (lf 7305739412282139934768) (lf 25840603750411)) (node (lf 31339638464533) (lf 136349911072796) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206549) (lf 918834384776822838) (lf 134705007206549) (lf 134705007206549)) (node (lf 7584161873) (lf 8560081958509419560968) (lf 7584161873) (lf 7584161873))) (node (node (lf 963870385950048390) (lf 123151745048606) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1116998273120780468) (lf 954858784151683102) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1810643) (lf 1117024662674341964) (lf 1810643) (lf 1810643)) (node (lf 136905775308983) (lf 7969660050658608447502) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10847144907794593103878) (lf 107214463942708) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172895966150788) (lf 7895990184446622285868) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 972862741059141644) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 8781695092272004923406) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134610055) (lf 3359063) (lf 9002983967960930648086) (lf 10134610055)) (node (lf 131403519221927) (lf 138549404860494) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644899552838074382) (lf 8265105211006091182126) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930605) (lf 1044942876092203076) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5435924489) (lf 864776894858919964) (lf 8781695110963702595632) (lf 5435924489)) (node (lf 1098979476296319140) (lf 7895990175650529263644) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 103367511432038939215151126) (lf 8265105215404137693238) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085498367919390896) (lf 6051171644292049518604) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 237595) (lf 878307491996762156) (lf 237595) (lf 237595)) (node (lf 1400987) (lf 918834384642424862) (lf 1400987) (lf 1400987)) (node (lf 8389369941) (lf 138555109113934) (lf 8389369941) (lf 8389369941)) (node (lf 1121531563521933528) (lf 6493992582353198022670) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12416508041) (lf 107214598160438) (lf 12416508041) (lf 12416508041)) (node (lf 15637995657) (lf 9297978762848117375020) (lf 15637995657) (lf 15637995657)) (node (lf 7852564549) (lf 936826793187565582) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 7674584206371291693076) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 9002947938064399990804) (lf 1335431)) (node (lf 3154485291) (lf 954868685058244672) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 9298122878036193493036) (lf 13758980235) (lf 13758980235)) (node (lf 7449927751) (lf 828747553654112278) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624500363) (lf 3195235) (lf 9076590807967389319204) (lf 13624500363)) (node (lf 4362477613) (lf 1135024762163740739) (lf 4362477613) (lf 4362477613)) (node (lf 7718215763) (lf 8265060178308352278580) (lf 7718215763) (lf 7718215763)) (node (lf 9298240007368016167084) (lf 7969624018563054534664) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46732801187861) (lf 1135014318951071772) (lf 8781695128555888640080) (lf 46732801187861)) (node (lf 135802102669479) (lf 963856087936253980) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 136352327385152) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104933028069) (lf 6125057699778824273932) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15101075613) (lf 864786796906020910) (lf 15101075613) (lf 15101075613)) (node (lf 12953575599) (lf 1080976068271767582) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 129752774959212) (lf 6376054815) (lf 6376054815)) (node (lf 16510730462) (lf 8560081961807954444302) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 4630683653) (lf 3473729) (lf 7969741119849947774998) (lf 4630683653)) (node (lf 90673421238059478307651596) (lf 112155421147203) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082829) (lf 7527091332868290822190) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621357445551800420) (lf 828753601303609382) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 112711552966797) (lf 3309943) (lf 8560226089090658467876) (lf 112711552966797)) (node (lf 1466419) (lf 138555109433468) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 9298122882434240004148) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211053) (lf 7305586267904576503816) (lf 7584211053) (lf 7584211053))) (node (node (lf 3691241495) (lf 112161125400606) (lf 3691241495) (lf 3691241495)) (node (lf 4362543157) (lf 918828887084204062) (lf 4362543157) (lf 4362543157)) (node (lf 778333) (lf 136353132691532) (lf 778333) (lf 778333)) (node (lf 2023543) (lf 8707800028486463782924) (lf 2023543) (lf 2023543))) (node (node (lf 10773348927598900822020) (lf 136351119335470) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1614019) (lf 136353803845662) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 1098963530357309448) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 9076689875064563744782) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3539277) (lf 8560117995003019984918) (lf 2617319431)) (node (lf 26941189316623) (lf 116561319460942) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028331806791) (lf 8855355985369596788782) (lf 61028331806791) (lf 61028331806791)) (node (lf 1974505) (lf 1071953478740197424) (lf 1974505) (lf 1974505))) (node (node (lf 9597698182) (lf 89620666892316) (lf 8707691961886615994416) (lf 9597698182)) (node (lf 93091568025198314593337380) (lf 7084324429206577840156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406036) (lf 8855355989767643299894) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 111225344864161882050265136) (lf 7969822176946659196936) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3825393673) (lf 131948912074782) (lf 3825393673) (lf 3825393673)) (node (lf 1007677) (lf 136351119163422) (lf 1007677) (lf 1007677)) (node (lf 1827019) (lf 1080980466318344270) (lf 1827019) (lf 1827019)) (node (lf 16577781943) (lf 6493929531958414721038) (lf 16577781943) (lf 16577781943))) (node (node (lf 15503581351) (lf 1008905279020490804) (lf 15503581351) (lf 15503581351)) (node (lf 12027736550504384708614) (lf 9297942734051098345516) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925283) (lf 698139315632504846) (lf 1925283) (lf 1925283)) (node (lf 3440925) (lf 6789077440436839301140) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355901063) (lf 3277145) (lf 6494001601647080685604) (lf 13355901063)) (node (lf 131403384971407) (lf 963886881576763476) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436465229) (lf 8855446057362144362542) (lf 5436465229) (lf 5436465229)) (node (lf 132507057873101) (lf 1044943975603830854) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1225023080049508360) (lf 918841536836894748) (lf 8707746009480191049784) (lf 1225023080049508360)) (node (lf 1499191) (lf 7527082315773431414812) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 8855446061760190873654) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986913395) (lf 7674485122781442850828) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269907) (lf 107213927071788) (lf 1269907) (lf 1269907)) (node (lf 4362575901) (lf 1008906378532012062) (lf 4362575901) (lf 4362575901)) (node (lf 8389369885) (lf 1117015867118059604) (lf 8389369885) (lf 8389369885)) (node (lf 1121531562716496056) (lf 7674584203072756809742) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11879620745) (lf 963877534855512118) (lf 11879620745) (lf 11879620745)) (node (lf 15638143173) (lf 1116998272247398444) (lf 15638143173) (lf 15638143173)) (node (lf 16443580645) (lf 1044920335231418382) (lf 16443580645) (lf 16443580645)) (node (lf 3309863) (lf 6789149498030877360148) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597579) (lf 3408183) (lf 9003074038853966594068) (lf 1597579)) (node (lf 15772000427) (lf 1008911880586788928) (lf 15772000427) (lf 15772000427)) (node (lf 44535388921925) (lf 1117024660526858284) (lf 44535388921925) (lf 44535388921925)) (node (lf 6912794663) (lf 972859991139221526) (lf 6912794663) (lf 6912794663))) (node (node (lf 1946263557) (lf 3228009) (lf 7969822192339821985828) (lf 1946263557)) (node (lf 11216124835161333678124) (lf 1080987068958376032) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14295916691) (lf 954862082686828596) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007367613317292) (lf 7674485120582419595272) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117108525670533) (lf 95668450738206) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322647) (lf 1117009266290098204) (lf 135802505322647) (lf 135802505322647)) (node (lf 1549291054346977364) (lf 8855401031261475225664) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 136905641205941) (lf 7969732107153134878732) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1835200) (lf 95668451000366) (lf 1835200) (lf 1835200)) (node (lf 1564847) (lf 117653516173342) (lf 1564847) (lf 1564847)) (node (lf 1827031) (lf 698140414741495816) (lf 1827031) (lf 1827031)) (node (lf 135255903944894) (lf 7231952417295469838350) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 7305703369191469744150) (lf 11074084997)) (node (lf 130304007577765) (lf 963882476215304259) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 8264961095818015064110) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803303) (lf 1044926383417786406) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918828892453707914) (lf 3219847) (lf 9076734923155465437220) (lf 918828892453707914)) (node (lf 12282405043) (lf 783712100156686364) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726246480931749908) (lf 9298239976024551850036) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584211025) (lf 8707538817509052563464) (lf 7584211025) (lf 7584211025))) (node (node (lf 47832447049751) (lf 5235040286) (lf 47832447049751) (lf 47832447049751)) (node (lf 136901614297269) (lf 1080958476085461022) (lf 136901614297269) (lf 136901614297269)) (node (lf 778323) (lf 1117009269511323724) (lf 778323) (lf 778323)) (node (lf 13798700558169410289718) (lf 8707908114877520871436) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 15369347237) (lf 1135014320159031342) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 1135030259721961502) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 698140415009931276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3514795) (lf 9002947934765865107470) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764852231) (lf 3490127) (lf 8560172038198548529174) (lf 4764852231)) (node (lf 61026049777679) (lf 123156241842254) (lf 61026049777679) (lf 61026049777679)) (node (lf 43435743043599) (lf 963865983540903982) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726091) (lf 972878684984377400) (lf 15906726091) (lf 15906726091))) (node (node (lf 95667109314694) (lf 878296495806578716) (lf 9076689893756261417008) (lf 95667109314694)) (node (lf 134702591025331) (lf 7895981168451274506268) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761367) (lf 963870381587415094) (lf 1761367) (lf 1761367)) (node (lf 132507192074449) (lf 8707800026287440527368) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5972860937) (lf 16644595742) (lf 5972860937) (lf 5972860937)) (node (lf 417835) (lf 98961281417246) (lf 417835) (lf 417835)) (node (lf 1663131) (lf 1080981565829988430) (lf 1663131) (lf 1663131)) (node (lf 136905775554777) (lf 7674521152677973508110) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8486322024707295297670) (lf 136352529547316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564253893) (lf 8855247897879028072492) (lf 14564253893) (lf 14564253893)) (node (lf 1876069) (lf 738668406630473742) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 8559964871516177481748) (lf 3359007) (lf 3359007)))) (node (node (node (lf 73735) (lf 3473755) (lf 7674593222366639472676) (lf 73735)) (node (lf 7010555477762724118670) (lf 1080980471888609364) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192781) (lf 9298239972726016966702) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307900154029) (lf 1044949473161969744) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10134659219) (lf 954852741669879836) (lf 8707800052675719594040) (lf 10134659219)) (node (lf 65424767508503) (lf 9297969746852769595420) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 1135043457754038326) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880275) (lf 6493920523659648335884) (lf 16577880275) (lf 16577880275))) (node (node (lf 10478164980977407000588) (lf 1080958479508570156) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389107765) (lf 918839882200645662) (lf 8389107765) (lf 8389107765)) (node (lf 15101304989) (lf 8855446079352376918102) (lf 15101304989) (lf 15101304989)) (node (lf 2072701) (lf 9002749776382260445198) (lf 2072701) (lf 2072701))) (node (node (lf 15637717129) (lf 136351656992822) (lf 15637717129) (lf 15637717129)) (node (lf 14564335753) (lf 8855355984270085161004) (lf 14564335753) (lf 14564335753)) (node (lf 15906676933) (lf 747682760227078164) (lf 15906676933) (lf 15906676933)) (node (lf 3457325) (lf 7969786154746709934100) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 1106053) (lf 3506479) (lf 7674674278363839266836) (lf 1106053)) (node (lf 828759099600830600) (lf 1135014320695902262) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1044949476048404616) (lf 7896161321232462676012) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9003074085041038983332) (lf 972862741596012564) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1006739467) (lf 3408225) (lf 6789194542823244169252) (lf 1006739467)) (node (lf 1450033) (lf 1080981569252753494) (lf 1450033) (lf 1450033)) (node (lf 15101206733) (lf 1116992775226048564) (lf 15101206733) (lf 15101206733)) (node (lf 139104396091565) (lf 1071986464089030764) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161436819) (lf 1080949679992627228) (lf 7969885260326791331908) (lf 14161436819)) (node (lf 93696104703966975552176150) (lf 1116998271173656604) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571270) (lf 8855355995265201438784) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329415253) (lf 8707529812508821061644) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14832345229) (lf 136352529481772) (lf 14832345229) (lf 14832345229)) (node (lf 4362592311) (lf 1080969471201902622) (lf 4362592311) (lf 4362592311)) (node (lf 14832738461) (lf 1135043459901522006) (lf 14832738461) (lf 14832738461)) (node (lf 139104597410012) (lf 8560036925811680657422) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 872488965) (lf 3391803) (lf 7231862349700968775702) (lf 872488965)) (node (lf 24741897609229) (lf 136352328081472) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162573) (lf 810743595673223214) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911047) (lf 882795697320525860) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 3539307) (lf 7969876235535350530084) (lf 42334217805837)) (node (lf 16174686383) (lf 1135030259721961539) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 8265096207105371308084) (lf 1744981) (lf 1744981)) (node (lf 16175194343) (lf 7674512142180183867400) (lf 16175194343) (lf 16175194343))) (node (node (lf 954862087049461892) (lf 107214463729694) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076626847213796245654) (lf 1117024659453116444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930391) (lf 1117024661869035584) (lf 136904298930391) (lf 136904298930391)) (node (lf 134705544077493) (lf 7674674273965792755724) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1351843) (lf 963865988708352046) (lf 1351843) (lf 1351843)) (node (lf 12953575601) (lf 963886874261880862) (lf 12953575601) (lf 12953575601)) (node (lf 15101321433) (lf 882790748243132424) (lf 15101321433) (lf 15101321433)) (node (lf 211114554949728) (lf 8707691943194918322190) (lf 211114554949728) (lf 211114554949728)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 8781442895090918227990) (lf 11074183301)) (node (lf 1062946280693907596) (lf 1080976073842098252) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707800064226900869260) (lf 864786791201767470) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905372803301) (lf 828759096714264624) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3154370575) (lf 3473789) (lf 7231952430489609371686) (lf 3154370575)) (node (lf 16308920467) (lf 954848888546902044) (lf 16308920467) (lf 16308920467)) (node (lf 134704738771141) (lf 8855301946572114755638) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584194641) (lf 6789194527430081380360) (lf 7584194641) (lf 7584194641))) (node (node (lf 117659959222418) (lf 117658683621406) (lf 117659959222418) (lf 117659959222418)) (node (lf 136902151184565) (lf 864786790262095902) (lf 136902151184565) (lf 136902151184565)) (node (lf 614427) (lf 8855446073854818779212) (lf 614427) (lf 614427)) (node (lf 16712130775) (lf 6493920524759159963662) (lf 16712130775) (lf 16712130775))) (node (node (lf 30239724199943) (lf 918833285130903604) (lf 30239724199943) (lf 30239724199943)) (node (lf 14295867589) (lf 7527055302971760164908) (lf 14295867589) (lf 14295867589)) (node (lf 1876131) (lf 882790748511567884) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 9002983963562884136974) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 8560262110191096102934) (lf 10134560903)) (node (lf 91277957943849737030778894) (lf 16644333646) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100948774286038799349235726) (lf 8265096203806836424750) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1071986469458493610) (lf 891820486613844036) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5435940873) (lf 819740898585133084) (lf 9002947953457562779696) (lf 5435940873)) (node (lf 134702591025301) (lf 6641611578635998052380) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 8265096208204882935862) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507057660081) (lf 8781695088973470040072) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1261056277933637652) (lf 878297596391964716) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1564827) (lf 136351521865758) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 1135030259721961550) (lf 8389402717) (lf 8389402717)) (node (lf 136905641238745) (lf 9002686725987477143566) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12416589991) (lf 918834384642531382) (lf 12416589991) (lf 12416589991)) (node (lf 14027382921) (lf 8264961094718503436332) (lf 14027382921) (lf 14027382921)) (node (lf 7852630117) (lf 828747553117241358) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 6789140490831622602772) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3309875) (lf 7969930269934786052116) (lf 1597573)) (node (lf 1044936280432230536) (lf 105564055650368) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1663051) (lf 8265105209906579554348) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 792718756635082774) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 3514795) (lf 7969786163542802956324) (lf 13624254603)) (node (lf 4362477615) (lf 136353803845699) (lf 4362477615) (lf 4362477615)) (node (lf 131956429430988) (lf 1116998272784269364) (lf 131956429430988) (lf 131956429430988)) (node (lf 130307497500845) (lf 6493884492663606050824) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3557007381) (lf 136352529350684) (lf 8707836094666878156880) (lf 3557007381)) (node (lf 135802102669491) (lf 8855355975473992138780) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061472918) (lf 963875879145553984) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641320629) (lf 7969669056758351577100) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10551960965571011592206) (lf 810743594935025710) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309023) (lf 954875276826345502) (lf 4228309023) (lf 4228309023)) (node (lf 6510338127) (lf 1135043461646352496) (lf 6510338127) (lf 6510338127)) (node (lf 139104597410012) (lf 6789194530728616263694) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 8560027923010472411158) (lf 2483134469)) (node (lf 59926403915789) (lf 1135012667535679552) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 1116991675311751214) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15503777959) (lf 936838890701586468) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049477) (lf 3482023) (lf 8560181053094384680996) (lf 95118293049477)) (node (lf 132504104607917) (lf 1135039058432458864) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972254741) (lf 8265105214304626065460) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040911023) (lf 6493929528659879837704) (lf 16040911023) (lf 16040911023))) (node (node (lf 2080563219) (lf 105564055535646) (lf 2080563219) (lf 2080563219)) (node (lf 35737953558581) (lf 810742494416699422) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711885013) (lf 963882476215320652) (lf 16711885013) (lf 16711885013)) (node (lf 9150688575524852891828) (lf 8560181039900245147660) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1351717) (lf 1080959579020197934) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 1135023662652096542) (lf 581699) (lf 581699)) (node (lf 15101272273) (lf 1044920334828765192) (lf 15101272273) (lf 15101272273)) (node (lf 3187075) (lf 8781532962685419290638) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3440973) (lf 7305739397988488773654) (lf 1105927)) (node (lf 26941189349415) (lf 1135019269370642508) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523139655) (lf 1116998272381616174) (lf 44535523139655) (lf 44535523139655)) (node (lf 1908965) (lf 972874286937866288) (lf 1908965) (lf 1908965))) (node (node (lf 25840603750407) (lf 3178881) (lf 7674674293757002055728) (lf 25840603750407)) (node (lf 64325255864357) (lf 6420241642551826022428) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 7822338321638029361206) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584161841) (lf 8707655911099364409352) (lf 7584161841) (lf 7584161841))) (node (node (lf 1543675913) (lf 123156241842206) (lf 1543675913) (lf 1543675913)) (node (lf 516157) (lf 963865983540641822) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 9298239989218691383372) (lf 1810635) (lf 1810635)) (node (lf 16577880279) (lf 9002677718788222386190) (lf 16577880279) (lf 16577880279))) (node (node (lf 10847144912192639614982) (lf 954862087988478004) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630279) (lf 8264925065921484406828) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 1044920335097200652) (lf 1892515) (lf 1892515)) (node (lf 3490073) (lf 9003056021156922195982) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3408215) (lf 8707908120375079010326) (lf 11208351879)) (node (lf 131403519221903) (lf 138546787237955) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 8855401021365870575662) (lf 1712209) (lf 1712209)) (node (lf 62129722466349) (lf 1062957274601717828) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5436219405) (lf 878307490923020316) (lf 9003056039848619868208) (lf 5436219405)) (node (lf 1098979476296319124) (lf 8855220867485170778140) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511405016791359471638) (lf 8855401025763917086774) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1085498367650955440) (lf 6493893502061884063756) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 253979) (lf 918828892922937388) (lf 253979) (lf 253979)) (node (lf 104465551409306) (lf 100060793061406) (lf 104465551409306) (lf 104465551409306)) (node (lf 6241820701) (lf 8855401042256591503444) (lf 6241820701) (lf 6241820701)) (node (lf 1121531563521933496) (lf 6789140487533087719438) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15637880999) (lf 954863182198366262) (lf 15637880999) (lf 15637880999)) (node (lf 14564335813) (lf 7822284272944942678060) (lf 14564335813) (lf 14564335813)) (node (lf 7852564517) (lf 936833944174329870) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 7969732111551181389844) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 8560262109091584475156) (lf 1597575)) (node (lf 3020251147) (lf 954868679756505152) (lf 3020251147) (lf 3020251147)) (node (lf 15772246155) (lf 8855446056262632734764) (lf 15772246155) (lf 15772246155)) (node (lf 7449927719) (lf 828744803063103510) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 7231952429390097743908) (lf 7453250302387237781643)) (node (lf 62126769446957) (lf 1135024766928781398) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839151123) (lf 8855355988668131672116) (lf 5839151123) (lf 5839151123)) (node (lf 8855504637150434525356) (lf 5534662808028219293704) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516339626131) (lf 94568939094046) (lf 8707908156658962727000) (lf 99516339626131)) (node (lf 135802102669463) (lf 1080949679992717340) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401685) (lf 8265096213702441074752) (lf 5973401685) (lf 5973401685)) (node (lf 139104933028053) (lf 7231862344203410636812) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1573020) (lf 864786790463569966) (lf 1573020) (lf 1573020)) (node (lf 1581247) (lf 136353132675102) (lf 1581247) (lf 1581247)) (node (lf 6375989279) (lf 698134917183275016) (lf 6375989279) (lf 6375989279)) (node (lf 16510730430) (lf 8707655914397899292686) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 8781397859094644441110) (lf 4630814725)) (node (lf 90673421238057828838834188) (lf 112163272900684) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886871749) (lf 819750794927980590) (lf 130305886871749) (lf 130305886871749)) (node (lf 197919140266084) (lf 882796796832153638) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 774704907278172292) (lf 3342711) (lf 8707800041680603316260) (lf 774704907278172292)) (node (lf 3691421747) (lf 138555109113923) (lf 3691421747) (lf 3691421747)) (node (lf 102762089264516544363790356) (lf 8855446060660679245876) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584211049) (lf 7674521149379438624776) (lf 7584211049) (lf 7584211049))) (node (node (lf 5838725143) (lf 112155286855710) (lf 5838725143) (lf 5838725143)) (node (lf 1405158271937331252) (lf 954857684640038942) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 761939) (lf 1135019264605536332) (lf 761939) (lf 761939)) (node (lf 65427854778423) (lf 8560262104693537964044) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 88255274414894044026257412) (lf 136352529498158) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 1135024762163740702) (lf 1630403) (lf 1630403)) (node (lf 843843) (lf 1107970729612066824) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 7969930266636251168782) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 9002839852772854530070) (lf 4764803079)) (node (lf 61026184060967) (lf 117658683621454) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523106831) (lf 1117004869451481134) (lf 44535523106831) (lf 44535523106831)) (node (lf 2040041) (lf 1098975076504469552) (lf 2040041) (lf 2040041))) (node (node (lf 95667109314694) (lf 85766403506204) (lf 7674728336952530599984) (lf 95667109314694)) (node (lf 93091568025198314593337364) (lf 7527046286976412385308) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9002984002601856041108) (lf 1117004869988352054) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107241) (lf 7674728314962298044424) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5972877321) (lf 131954482479134) (lf 5972877321) (lf 5972877321)) (node (lf 516147) (lf 1135002771930857502) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 136353669611598) (lf 1826971) (lf 1826971)) (node (lf 16577650871) (lf 6789077437138304417806) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282290311) (lf 1080962877555081268) (lf 12282290311) (lf 12282290311)) (node (lf 98531217821735768159698950) (lf 7527082324569524437036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990851) (lf 675618011243266062) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 7231799298206673846292) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 6789149506826970382372) (lf 13356032135)) (node (lf 105015105872015) (lf 1008922871206674499) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192783) (lf 1117015864567922734) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873069) (lf 1062958374113345606) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1225023082331226124) (lf 89620667285532) (lf 7969885253729721565240) (lf 1225023082331226124)) (node (lf 31339772796967) (lf 7896017197248293535772) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415303) (lf 1117015865104793654) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577896691) (lf 7969633027961332547596) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269899) (lf 954857689941966892) (lf 1269899) (lf 1269899)) (node (lf 8389140541) (lf 1080963973643681822) (lf 8389140541) (lf 8389140541)) (node (lf 15101305045) (lf 1117024663211212884) (lf 15101305045) (lf 15101305045)) (node (lf 1121530463204868280) (lf 7969732108252646506510) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 15637815461) (lf 1008906378532118582) (lf 15637815461) (lf 15637815461)) (node (lf 14564237449) (lf 7822338316140471222316) (lf 14564237449) (lf 14564237449)) (node (lf 15638241477) (lf 1062934733740933134) (lf 15638241477) (lf 15638241477)) (node (lf 3326247) (lf 9002758786880050085908) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335443) (lf 3424567) (lf 9076897043945958047764) (lf 1335443)) (node (lf 11745452171) (lf 1008911876090257472) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921869) (lf 9298239971626505338924) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040927463) (lf 1062934734277804054) (lf 16040927463) (lf 16040927463))) (node (node (lf 3020005381) (lf 3260777) (lf 8560118002699601379364) (lf 3020005381)) (node (lf 11879702701) (lf 136354475565152) (lf 11879702701) (lf 11879702701)) (node (lf 16309215443) (lf 1008905279020580916) (lf 16309215443) (lf 16309215443)) (node (lf 1957999) (lf 7969633025762309292040) (lf 1957999) (lf 1957999))) (node (node (lf 117110136348821) (lf 95662008287262) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968320663) (lf 9298113862040845713436) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509781) (lf 1117010368217661504) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905641074869) (lf 6789194529629104635916) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 15033958556) (lf 95662746656814) (lf 15033958556) (lf 15033958556)) (node (lf 1581121) (lf 123151745400862) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 738675560167014408) (lf 1843297) (lf 1843297)) (node (lf 8389533793) (lf 7305739393590442262542) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 7674638250666331865110) (lf 13221568645)) (node (lf 130304007577741) (lf 1008918473160097859) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629957) (lf 8855256906177794457646) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145191) (lf 1062940781927301158) (lf 16175145191) (lf 16175145191))) (node (node (lf 7527046286980775231620) (lf 3375485) (lf 8560262117887677497380) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 810733698323562524) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400518164) (lf 1135043457619820596) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584210993) (lf 8781325793804024987656) (lf 7584210993) (lf 7584210993))) (node (node (lf 118209782145171) (lf 13086867486) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526455) (lf 136350984929310) (lf 12953526455) (lf 12953526455)) (node (lf 778315) (lf 9298113888429124780108) (lf 778315) (lf 778315)) (node (lf 16712130803) (lf 8781695091172493295628) (lf 16712130803) (lf 16712130803))) (node (node (lf 15369412773) (lf 819754099167117364) (lf 15369412773) (lf 15369412773)) (node (lf 11953940565911115702338) (lf 136355548889118) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1892581) (lf 738675560435449868) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 9076734911060837531662) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 3539279) (lf 7969885235038023893014) (lf 2617434119)) (node (lf 91276186993368266130636814) (lf 123151745400899) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 61029271330887) (lf 1008901980485697582) (lf 61029271330887) (lf 61029271330887)) (node (lf 15906726059) (lf 1062950677531951160) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739465) (lf 783712101566103580) (lf 7969930285327948841008) (lf 1006739465)) (node (lf 99517816152213) (lf 8264916049926136627228) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106587207) (lf 1008906378532208694) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507192074417) (lf 8781587002582412951560) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5973155861) (lf 138549404860446) (lf 5973155861) (lf 5973155861)) (node (lf 1007667) (lf 954862082686615582) (lf 1007667) (lf 1007667)) (node (lf 999920077649821850) (lf 136353803845710) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 136905775554745) (lf 7969669057857863204878) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11879637157) (lf 1135006073083625524) (lf 11879637157) (lf 11879637157)) (node (lf 15637995717) (lf 1116991675177533484) (lf 15637995717) (lf 15637995717)) (node (lf 7315726437) (lf 738675560569667598) (lf 7315726437) (lf 7315726437)) (node (lf 3408159) (lf 8707538824106122330132) (lf 3408159) (lf 3408159)))) (node (node (node (lf 73733) (lf 3490139) (lf 7969741127546529169444) (lf 73733)) (node (lf 8781505959783715651750) (lf 136353669611587) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223437) (lf 1135043457217167406) (lf 6510223437) (lf 6510223437)) (node (lf 139104396091621) (lf 1062963871671484496) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013707411) (lf 954848888547205148) (lf 9002947957855609290808) (lf 12013707411)) (node (lf 30239992635415) (lf 7527091322972686172188) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 918839882334961728) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880243) (lf 6789068428839538032652) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164998020038606868) (lf 1080958476085649452) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094009373) (lf 105558351282206) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 1117015867252277334) (lf 14832804045) (lf 14832804045)) (node (lf 8389566573) (lf 9076536752677232869390) (lf 8389566573) (lf 8389566573))) (node (node (lf 12416589961) (lf 136351656206390) (lf 12416589961) (lf 12416589961)) (node (lf 15638077577) (lf 1117004869317263404) (lf 15638077577) (lf 15638077577)) (node (lf 15906676901) (lf 792718756500865044) (lf 15906676901) (lf 15906676901)) (node (lf 3506477) (lf 8560081965106489327636) (lf 3506477) (lf 3506477)))))))
set_option maxRecDepth 524288 in
private def p33107 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22f441e9257029e01047f65275a4ea426a929c04101ca494c7ba52d18bda42ea967c73f0bb54b3602b9284a5971bec1b752c98402426a44ac8bd112a16f2963c4cf05ce1cba907c61b241d4b1632d8696a5870eb401683c2a583196c35852bf8fea4a9295ec6d70c3e1ac295dc4dd25730bd40a452b7844a1a5a95ac39d0f354ace9308692a56307bc84d52af8fa61f7a956c22106dd4aae1f492a982c242ca953c1a30c360c040e752a5834618740e752a382b648ac7f652a1894e13241e190a4a53f152443c929d9186221c2d25299805a4a6294dc4dd028d4a661fa90a4a52f0c5c0a3529584024232946c15d25194a4e12a81cca5230ebc0d1861d039e0f5417a84dd0eb14a3e12680dca51b45bc7f6528b908e49bc0e6528982c2426a943c18300824772942c3af0c3213841ea5235834648d2927d24f0fed4a0e0ae8feca5030c5c93fc4fb028d49f609d83d4a4f703140025279a2ae211293bd0bb09663fb293ac155205549ce4168848a4e30b9c093526f91061fd2936c555088549ae11f8441017549a62ef8636a4cf18dc9039265a3de2262931c257039949862e88728a4bf0eb42f684ad0785143e35685da8a1b14342a9850ea4bb1264285525b8dee18042ed5259895e0f0a92bc02d0782106c0a780e501d63fb47ba92531e35495602092538306485a928c3012489493e41688a30c6549361ee924b8c6e178c85243298c32139c1ea4327864e0d8c19451e38342478a922c1a32489492600580070285491e0038144a48b184402f81cea4871bdc3af8758a4831d1c3a48146a47f152c0a5c39b0f31051e0a58013028d48f63a491aa8e6703f4090472d8e122c7234ec7330b861cb234cc69d0b821a6291dc4870af2113291cc8c70ffb22bc3fe52378c1e18da91ac7f1108607340659208a467085413152318c0a070a917c6f70e550c46188830f06dd48b61cc8320a45703f40a25229909a230c42c52278bfa451a0d9c1a1005e08bc0d9522581fa049a911c65b0d35488604580d2a43f022c05d521d8352486e31681dca38b0e548e25219876a15dc2bc83cc903f22e440f5217811602e290ac17702e602e224dc49b0e05484e04580d4a42306ac10d8022a41f0bec0e7520d849a1ac2905c0150bb5482630e9207875e0f4a902c3af00c60f52901c2bd06dd48060d486290bb547fe31a91fd839a47ee06d8898901722ec40551f9843209f28fbc8c510cf22e443351f59afa11e46ae51f3875a0f02780c02f006e3c021e8c3af07a147c63f491ef9176210a8f6c5510aba11128f5c1a1036547a61d685e30781479e89586b0a3cb1be42af51e3859a179401981b4a3c3178c31b51df8e4a1e2a8eec0fd0245476e2088565085902f605e80090181476623f80f6a3af15fc1e38444a3ab16743ab8798a3a71e5c18a8284a3a305bc1c781350321473e0b7839101a2064a8e6c65109121bc28e5c7210e22176a8e4c3970b361e64312857b0f1a196c8dc51c78b36470a8e2c21905420a0a8e1c3970f3547062ca816f026e063c8dfc4ed237b1ee43f051bb8b0a1e328dcc78b0f1a1bdc2fd85da82570aa43754125824a002c09551b78032004c06a47b3800a1ecc3d851b58cc210628d8c075236146ce39f87990aa61c0a3e6c8b90f9946c61db85050c560f623cec39d0f3946be35d860b0c7146b62f281b2a3570e6c3cb51a9899614ca8d3c60b0d6e18e28d2c09104e2034a8d1c73d0b6a18da8d0c145003203528cfc19d0afa065a8c1c0030002460a8cec2c506dd466e15e8322833716b42478587033546660248126a32f01242678126a32b22ec44c5119a2322c440528ae2a32703f40a45191876a069c0258022a31f17f421f83cca31b462431b48a9917622a28c5cdf90abd46263f5889a907f220c41f51878286006406947eb917a1faa8c2c0ff06dd1fbe02382e9024d1ede3db87ee812f05dc04b51838bc618dc8a583c2a30310642af4875915621d2049c09301a945fe8b38408a2fb45246f2517b8b22165c60047dd872a0eaa08ec11d0fb945e623391778f761f8a8bac0d50032050a8b9c1dd0c5218b43ce517183520772081c103028545be07e814290af215c08ec8cd1109046608e8119004545b60bc8198a2d715fc26951698c56459e1db83d8a2cb0edc31783d8a2c706a431781dca2c315e42438444a2bf233442b515d8dee1ca28adc8b311a145662bd878ca2af22f441e5155910a21b6466886c90b71f4c44347bb8f76216a3fdc8c30ff51ee63dc8870a2a70a941d55151907e220c3f64817902e22e43ea514f8696195c3ba514d8c6e452e41e88bd113545260bb80d4a28f196c34a5145902e22e44625143843209fa464c2190d1e06f412247bd8f7a23228a0c1ab035a0dba3dfc5390f9211ac3df885ea27f0864123513d8fe222ec41d5125870e449289dc7bb0f8e03da89cc8310fa7230c3e951378372090a89ac831102b230c40a513387720eec2af5131870215d488e512f892613b2896c66d046944ae10c836ea25305b42ba817ea24f06e41245125856e0c12449c7e901b722ec3f840d981b2004406d48098f7e20223d7c7af112616f2402c8af100920064668800a247126426a48c191862302890c06501a9447e41787e5919a1f723ecc88f0fc91ef63de87d8a23b05b40508181223703dc3e988c30f89446605080a317fd) (ReplayFast.packedGroup 6 0x21627d8619116a41f43088085217a4944098c7f7105a228c9264085916a41f4762873d09f61d9404283dd214902160a78fed0c56186430881a3076e38b41d685e3005a18dc44d8899117a22ec41e87b10fe20f049509245083614cc17a81310b56169c3ac80050ba21bf40429180916b4c1439ed09b246a13ec03a92a31d891cee0d181ce8b6b068c30892b089f7040c8468ec50c3242ac1d7860f00ae42d439d84dd07aa211c44187f5114222d491b85b50bc2178c85d90a50ed6131c93f92731eea0ea439e8fed029e40ac27d806d03ce42f496c907c8e7b0b9c929834d217a0bd439e473ba1563b1402b92e7217a4c0c815930720fa1cec0a3527f808a49fa39dc6190c1e0bd495287f7105a228c45b92370b6a1cea983d0ab216a4c1608181e721194c0e97390bd215642d476280570206423496992ff83ce41f2973d0ab25fe4a0485a528b83464b9c12e928aa5ff42ac85a87651d8a015c30c860f075e040c84686312056079c83e814f1fda101c92990bb0bc248dc44c88bb0fe2210c93e9244a5f7189496050b5a1363b1402b86190c1e0ebc318820d25f613741ea88471106228445a90b5205613ec03990bd02b648dc7f685b525d61cf297dc6190c62083484d8ec5246a01cc951521b80e606a418f921aa4ff0ed430c860f246e49a42ee927f216d4a3630881a3039e1fdc41691a3914622dc8d14103a5f63b1408192ff09ba4c0c8558619050e18c4105807702ae40ac189928ca60718641d7860f00ae0f54423888302c2055c0ae88a1213640ac7f680fd260242ec17380eb1e3601040c18120a603178491b5197a3c218dc85285e121760b9c8cb5289a5123b1297fc6191d8a040c143863125f6082c9418157205601cc1899192a5fb138c1ea52fb9d8a4a24081c1032165498e0d1926291731524438c871117221ea97cc61125254bde0389166a5eb178c30586bb0c694bc63678638a58f4a7443252538dee180496351a58d9e18628c3c65d0abd040e14386190c620844929902b0416040c762427784720dba081c31300e638b40728f75230e040c8d2827706dd494e14386190c62082c762814f1fda4bc41ee90a525e613dc85e860d249a00b430c85e3075a226c45e883d0782106c07592531e354bce03b9164a5e33b140a78fed050e1864318820b080e01241da81a901ca03ac7ba8f1b00de022c8db8022a5a30e7c0cb52ab8b3e4a561cf819ca4eb018c9554825919a20941b05235a056426c85ac1551d89186685a8619246a49d40388f7500d63b140729294a4eb01ac762807524e948d630c90b5246a081496852d587ee4292968d0b50c323b1491a92d1252a01b40728f74a527068c94952d19d8a40ac0ab90b3029e3fb491a80070026080484680eb1e36060c0908123068a14ac0cf52a9816a048a94cc1831e3548d685592992136019c81592d500d241f430e80651eea019c815909b075e013c0038013002205447f68203246a423445d80e110763c6c1fa8183214a048c05c84a725a2106c1df5299a13642ac76292a92136013c93a807300da41f47ba861d25320ebc0ad8fed01be48d478d88bb250e20ec97452ef85ea051a976c5f30cb61b5c34b52e9a5a24a82973c61508c6481a972c5d10d614afe17c92a48c3342d430c8ec507da186476290b5040a42ac84d92e520560ebc0f8907d00c6187420092e725d24afc1ea52eb85ea45ba974c4dd24554b9e84d90b302be3fb2972c061075e07c483e861d05f24a943fb882d10920f5427184012165136e3a6832689af135c2a684daa5bb018c96e52d582b242ca95fd16f257e211a955d2a5241e0bd496a90bca4af1704358480b90161fc230cd0b50c324aac92b52b185f2073a93fc4410799186685586192166058492b46198c32495e84d927f2529186692b815502b640ac7f680fd25a24a1c78d80df25623dd483e8619028a13ec85e52d18992132c96890a4a5c70d140cb52e185ce132c39752df85b60dba96ed28524de483e0d1920ea4e7037c78d461980aa0bec96992a520561fdc9398618a5b70f0421490b6a5930b9c0925257a4ae42ac96d8f1b01d64b2296cc61b0346073496c81cea5b7495c85592131eea0394964d08d07d24b2296bc183032d4ac607581eb211949de2e685cf0045186630c805725ad495e03f9257217a015c958907d25a640ac0d1861924ee3c6c06f8f7525ae211c44187f5254a073496cc2f5049a461a96bc3af07aa13748d052d3875e0c0419492a524df49bc4235277a4ae42f493f908d0c32015c9098f75246a22ec41d9277259342cc0b092c8a4ef0ebc93b92c8a56307ac846927f81ca03ac7ba92131e35495e92b8201213605840aa815b25a642ca92bd08d25ae495c95892a902aa40ac18f927ea5af42ac1f490b32512055c8158505252d4b5627d8148a5a740ac7f684fb24554afe44182f5257d49de0aa815b20563fb407e804103064a840915257a0fa015403d828701ca03ac1038f751e36495c85992770c3a0ebc02a81a3244209340e687f7105a21241ea84e322ea40aa93bc61d075e0bd418b92a520561fdc271882d10920f5292bc0eb1e3603947ba808b0c3a01540d1862125320fd4852925724ee4a3c0e6527781d63c6c1d787f30fee22f4416883d10920f041e183d508361374929924324ed495e1d7805505ea0c5c952902b0fe6)) (q (ReplayFast.packedGroup 6 0x123fbc61d00c61fc622b92068e7b018c95246f5834e48c20d9c5eb03651bce03192088c5f00cc7804619877246d2281c597239d13fe1da918e821305d408442238356088a20cc3b90831062e0b9818a8387069c0e143cd876a0f32164c1ad059112961dd84a4899b0e6c8ea441780ee458a18ec05d00c63daa060c36906ca0c8a000c00121560304031907d00ba3dd4042831d00ce45d41ecc1d101b1061624c85068003021418e8067000218648d890bd0c1a18bc1db83d909ba0f8485285e30c6e226c44c88bd117620f44588739063a000431783b7010a019c1ec850309fe46c485e81ed21360fac859815f1fda03f40d4803b004618641f090a50bc60eb471686f30dea42ec0c2855f082e023c2ed8f1b0bf600c496d4185830a13348ee43c385961cca000c619010a0f8485283eb216641f430881a3063a019c85b91e11fda226c44c88bd117620f43f8873d21360f0c00081cd049a07fc8468255101a3dd239ec619010a0f8485285e30c22068c18e91b1217a0bec76281cb00b6093406c8f7487870c7407e8085007618642f183ad0785073e30881a310ca073a255c2e106dd0c76255909b20560564859808507d60c7403090aa895702140f6902b20fa12ac39e90b302a63fb430c808500be03040ff908d0e7a42cc30881a310463dd412a81cd0fee20b445180850c320f8492548238182021403586190c22068c0ff908d07c242942f191a50c6a226c44c88bd117620f43f881cd049a203606b8085007618642f183ad0032022c78d803107870f0c92f84a724e242ea39ec05f063912ae815907d00be0c74859902b02b2426a1e9c03522710f06306886524a10c7604283eb0181077632d8692826349e490340c1810a077485983d301823fb40af81ff2135030604283c12056019c30c90ab03ba42cc060860f1c5a00ec07e84ab0bc2178c85d90a5099e0ed409382e721364b7493490bd1176226418e914102610c7618e814289570f0481580fd010a019c30c90ab0182183c9349195246d0f4e30c90ab0c1e42341e980c10c320f0481590ab0346183c1d791a087a722ec44c92f08783186485581dd216603040a98159066e4b4c7f6909b0bc2178c85e90bb232e42920eec08503ba47fc04283c1205647f406081a30c3242ac30783af246e226445d87f1108607341ea825509ba1cf47ba43c1a3fa030430c90ab066f068c30783af246e226445d87f1108649f40e741dd8c32030484d91fd0a2642ac30780851c5e38ac9228ec5246e3fb40a8887125a9030683e83c1018207b404240c1810a3fb4855909b018242cc0ac902b01fa494c42388831142483c92c86188183426c04281dd241e3fb48fe86192156183c1d792371136226444e88bd117622cc41e8843101a23441ea83d309ba4694060859f06530e843d540c1a3fa021401d8533094e132497490a500620efc78d841b030603040cf9217044a0e7c7ba80cb05390776042920f1fda47f484d808500d206a430c90ab0c1e0ebc91b889b1132227444f88bd117622cc455883d1086203441183d509ba0ca431691a507420c7c815813b066e0b2c255824d0e920772255d1fd246a021218fc0fd063d0ca630c90ab0c1e0ebc7f691fd213648dc44c88bb10860f5426e889f1156208c042803b00d218c485e8329205603f40a482f50ede0e8426583370596049a1e0c08520fa07b4042920f2136057c85986192156183c1d780851c5e38ac1d086cf07ee18e4852889b113222742f18035117a22ec459883d108623441e183c107aa0f4c25884ab0822164c2a48879253a1eaa27dc82d0fed04c630c860f09f61894098526983460ebc3f88843039e4aec1ea52598c1e4bc2929c08500d2186430783af07aa4a1426e90bd063f0c7c0a4524d882a1122922d1fd010a18643078637113222ec3f885b52056019c07e9274a46b0a741fb852f214a049494c8031014a0f02907c1e9211947f604286190bc64b528d7c1a3235e095c8fe51ff83fe42328d3c1a304ae1aec8ff51a38d9e18d28d0c7f11086073c1ea82f525354606312865b0bb542de01a91e1229644e2438c035075e226c44c88bd117620f442183c107860f541e984b10956164c208854910e213b2762d20f10cb47ec31b473d80ce4682282d2650c69040e4618864810b3b1439e907d00aa186439e907d010a040c26e91811fda42dc815850500ea42f4975928ca32f1d7c929473da60a1cf289cc3ad0bc64962081c103211a3b1430c873d2272468c85e860d234e03f4042807503ce464c83e82f5034601540e787f7105a228c8cb40858c320214318840aa34f3b1404292832165468e89c92970e79460604290b302ba3b1289cd0b7205542e689c83a2a16f021485981571d8942d61d792fc8f6318b418a92428e7b021494490b289f7186431b92690bc242dc85d925b0cb604c68d390b8810b040c8468ec50c3213ec04284dd09ee13e485e902b00a6055484d8131251a4bfa098c30125fd043630691a2810b040c8468ec50e7a021402a92fe810b1cf427d8103211a3b1430c8085205642d485e860d02623fb4014807523423dd430c90bd0c1a04c47f681e720fa068c30c83dd249a429444d8899075a178c45e88bb107a1ec43f883c3039a043493d413180ea18648c982f5062641f40d18131039d42d6042902b25021cf245ac3ad0785) (ReplayFast.packedGroup 6 0x94e84d80590c22177c84790890bc647841e081cf113e425417a88750c56490c84980fb895a168c09d851c811300140448000818b38ac3688e2e8113082404080c5111e37846ee8f511ed63db47b981a30c221b441d7831d0b66225c44d8899113a455c06d91ef22b61cf40e686f307aa0bd41278253089e114c8c981491e8a03ec15c8f7707ee3dc446180351c5a1ecc25884930112209a15cc2f507aa3dec1d78ddd1bc24a1426f8f7f0c4a490c7be85e10b461e9c3bf87830f0220441b0882b05722252447c63920ea41ec368845700ba1fde30790248c73177c78b908a818b020404183eb07c203147a88f6b1eee3dc430885e3216e3d1407e919305ea0cec0e78127094e460a062d09b0bbe423c06290888bbf38ac36880db0c710316308805b0bc6478485b81cf11320bd406d8e2b2046464c7f24005800207fc00280c51ef2420484f87f10bbe42ba3f8c4571fd9177e0ff83eb217e056484f40c5800a07fc0628f6b1ede017c30885b505f21fd442381cf08b3178c7b883f707c23ddc85a8f72818b00140408001018a1164304860f22ce41ea22cc1ff20ee177c83c85e300b218dc44c91ef08b21fc483d445983fe41dc2ef90790bc618dc44d915711863c5444e883d01020fac22c907f216e3f8c36685a3090a106c2119083030608fc05e45df87ee056483f40c58bbe03140ff90970bc6184404086370782226485091ef0fee45a484c45df83fe0f840628f172131031602c88d30b69001600080051ea23dac7bc80c51ee60c742ef8f710bc64bbc0e745df83fe3dbc0628f7301020fdc7bb85df029203f431dc15f1e89177e30882f50e76233406d889908f616ca062c61101020fac1f08f771ee242dc8f08f45113603f48ab814911860bd477690ab2306129c9434005800200148179021018a3c5c81440c583fe02041f091690c7500160408001111e00142ef90af210242a41d7845700ba1fdc0d19027119a211442482f509f605240e680fb01fa3fc401a80c50f65177e0008efb20f641e422b805d0c1e481c8f788990bbd3bee813805b00023bec977873a9df71fd406d884711321fdc85185df8d9a2342002c88f000a000478e80010bbe41ec22b805d0263183c09892068bbf409c04080011df60bd42ef81489df7016c77d45df8106000400c926b25de177a78bc7f7026347bc09845df80b6073c39d85df0fea42c442387f6911f00140ff808101060fac1f0888f20ee48ac7f5488f8002223c85f815f24563fc2447c88f20fe057c88e488f80b6184444790a70bc642ac17a81490c6e006407e889b1e323fbc8ab803523d1223e02d815f1e2e178c44790aa9e2f3c5c7f482f523253fce2bc844288b311648b3862721093c6620d8423017608fc860488f911e0bd40a480fd23623fca78bc6111df71cec469c0db0263226483e400583fe02040008efb1e3a42cc8528f17000a41ec0989078800b068c4698005075a428a78bcf191e2a3c5c3fb85e323de226491b4005810e016c81388d3214600c400250a581020fdc852815f217a44769158fe2a17b234c91588baa16742644699076a14b42b4469907e9e3b42bc84088d388ae234a77dc1ff010200041f583e1216648ac78e8efb21493c760718f1c9df7057c7f18efb1fe2184446190bb8bc64532859d097214e057c9158fe8a157178c0e750a5a0ee3fae84f86111fd50016461883b01b6001439d80fb2571230e01888c2a13b17b445a509b81d241d2846c0e9211541f636685b2a063178c451502b84ba2d2a813c6110c3a42ba812d20724ca16ca7f6c2f911993fae84b8fe7213e42dc84e4f75895e38b278dc5530b6104c6307845700ba00c409888c28c7740bc8129027206240842f1805b111d18e644c85b38c7616cc31c4f018b3616c220ac415012d3b168a588d09c5f47ec4684e2d91a2178c01a889b22ae22d2715c05b25f1234e97788cc91a3178c31a48cd8de62326937873c918710948f448bd8eee1bdc3ba48bba15a057c7f548af915e1bca1e8c60f0da218e444c91ef240e0f4402e8f7709c23dfa459c31d1fca3d147f188b18fee187412a88af909213ec0e648ab80c64a42287c6250a1d229e1cd91d2914b0dfc88e48a38c22469a44bc611235d223e3088ec48c2b1854945488d80da45d2441c1a922e522061c0912c863f01cc18f487f876a496a43ec76b25c121ee03192d290f3018c95f4877834246b2438d1c9238d219623891da82ff05b40bf418d82de06320c9c16f03251e163bc8784836f06840db41b5834206d20c0c16d030105ee0b6817a82fb05b40be43bf875a0efa1e2c3ad078921861979124832305bc0c8418f82de063a1eac3af07a907360d181cc8397068c0e54839853e23221ebc3af07ad1f9e41c87e68fb720e43ed47c990721f22408c88f10212176447888c90a7223c42e482d911e214a3e7c88f0f9d1eb641687ac8f6b220c3da48479106211a044c8af0111214645788508f8f22bc3e3480f9186203a3e0c8c30f812136461884c90472334411481b919a206a421c8ab11a520f64598860800b22ec0024659914e1962415c8a50cb116f644b85bc8a9322042a4482990f61522413c87d0a91208e43b8548902321fc2a4480f90f215221b0c82b06c1203641483608f83209c1b042bb901e0aea3d6c811057502263e08088800b1eb400247b58f6a))) (q (q (ReplayFast.packedGroup 6 0x38fc1db8e7700c618741da8e6f006236541b6816b02e60d9c2f188dd107e211c45a91f31186481c1ea856b0842124c2c9880f10b211ac061825504fa2384053896691bb018c30e81770fea38ac36ec1cd251e37da0f1c55d02ea15440bb81a900460ed422586dd1ba2237471881e324d703ac6d848dd82e608a493746dd8aa215741da844b076e49ac11585eb12e223746e38dc9006e1b746e786c50c1e49c645988768dbb15442ae83b5089608ac4b888dd1b8e108c36e8dca91bb05cc11588dc8dbb1b743648980a4d70edc1da817324d608b4937c97111bb028c46e526b82ea05cc6e38dc91b7e17a40f081e303ca37146cb8dcf005a1b1430786351136455c45a84a702b6048c6dd526982ea05dc4b389650045499e1158dbea4cb04dc0c751df8b02477a931c0a7030119d633a86810bb5496e2388565014e060483c9208a4b317f42fd84d0a4a716243c5878d0e1647fa928c81f1065492e330855ea48b06ac0d4827ca46b15a4845523185d246ba907c3b50772110a904c565215947fe33f86730bb547f638987230bb547de2e585bf0e5d47d62b491dc91231f2444851e18162062a8eec37f014206028edc6d9258947662c191d58e2e1e2a8e9c56d0e121e148fb91cf8926145c25c51c99e8a157a83ac57120ea42c28dac5890f1946961b98289234946be30181c2883b150c20e84b6a35b0e748d3c747050b16743cc4281850a0d9414051a5842a08d28d0c5f9040d46562498822a3270744193518f8d564ad28c1c56b1e2d17e62fc81c2a2eb166c95a507d842641f28b9c8510fc5459638482d6a2c71284084514d87260dba8a5c59d238508c604c8230a0f7098c83d846aa28b1e2c3c68fe38bf63f8c34b512d8dfa12927f8c6ff1fe144968608262a23b1d243cc481d8f82207418150c18fb2201a85fc80104c542f630185ff0f1d42ce10a828d046942c633885710f0942be3298210a15b104421750a98e321e2a853c5fb258916f63da85bca14b1d443aa90a38d0619dc2ed50a18cb617ec349509f8f7611aa84ec5550891426e2bd878aa133207c3f050978af6423a84ac7db10d5424e0dc82eca1231044235508f8d0e1e32846d17708d5422e087817ea113451416b508586d20912841c53f085d2ca63388b28898313042af5081856e209283fd079085941f60e2827ea0f7202442f507990a21f5a83bc4190abd41d64638851085d40be2fe8243043a1a4a080c047020140a60e8827ca04f1eec2335025814a031c145819323b2408e3e387e29bc317c46f04189808204a40b981890abd408630e81cc9fe303fc1644fef83420dba194c06f0651040608081209fdb09bc06c46f388f612043794feb8b361e627f4c4b321393f963dd88269fc717443974f7f8b5e06627bec5cb25c91bce8f992790de53de61b78f738df60b227b8c86f09d13dbe36785b29edb17946f04f6b8c0a012c1e64f45811e186278ec22306dd06863318222826704042524053875e06840298027113622643f591ef10ee0f54099809b0f653c660208183250e1ccc25382cb116222d235cc5e31e31141630586b908aa1412045c08b00de035278cc8b523e615ac2498f17885e3bee42888268c2f185c93142cf859e3bea78ac5f123e53bb677681cc9df717bc0da4eed849a0362762c4130ccd38be15e83249c5b12bc28e48af849a22ba282c505240d3786017822923d500d601a82cd03693776433882891a700dc0da9189246d1136226889a9177152c28548b38fd6226c31a48b190821edc0da4875895e22d23f8c183033118ee13c80d28a3b17c48f59151116911363f581b4888f132c09340c58c2203121e8c4470a9e11321dfc61d00c6095c22a88ae865309e418fc62922e107c676288c28263183c44d889922ae47bc8f48475240d00160028069026207c48b28f7283e304c4002800103e207b40f48f791eda183c36885b31132227c8f7887506523ddc030831f1ea1018603090b4863f3dbc7bb80ef1dda0c7c7bf83d109c211e428e84a702be18ea194c131000a00040f88f7907ee3dc40f68f6f03d23db436885b3113a456c44d9157077e3d4403087f108f20ca21dfc0ef1dda1b441df847f0651225638585da877f178c1df91e9094e00d431dd2871e890c7e7b7831f0c7504c600281f1026120ae11c865f0c711fc6307920723de22643f886d10b651fc64159088826322543f8805d0002115c074813121211fc644a80010fe2423244bc2210bb522560f48004911f133c1e6482b8c1e178c93347f78b921a4a3f8c00500d245923c0c6630c73023411145e18a32360a2efc59f090647d22dac42323d112c61cd836e88b305e4229c59f0331113e5ce813519b90f062bd8786863b019c91542b98c4e459a129c05f0b6903ee17384d080b3208c3e840058102001420083ed04060814000805921363daa02cc00100b23dbc7bb80fb02b23d4207dcf7702be48ac7a2405980b2022484c90ad11760564915902880b3422c847908708ae1fc4466902305ea052407e815f11650016000800500b23de407490908113016c4584059800a0824000808901f601647b58f6d1ee6017c30886d10b6622648f78459066d016602c863920ea41ec36884570fed03ee1f583e104a63dac7b68f771ee2017c30888970bc647847bd83c1039e227c3138f7f05ea21d492180fb1ef9) (ReplayFast.packedGroup 6 0x1844307817502ee455c3f583d302c2365c6d48da11b3637840d48d9f008e0edc01140358cb64802017c02f02e60d9c1d58196805f00d40178e5102ea0cdc0a2814305ea0c4c18b8e331cb2043411481cf0bd2015444d8da322ae07c2086c55b0a26155c28383b71cb2184426e817502ee008c0d38e230bca073c086805b09f6379494781ca866f00d40ba81771c1e0f1445583b5066e008c0d48e329157144c45580fb82ea05cc2a8855b024603ec09043379c1e017c0178e51006a05d40bb91911c4617940ab8da307c20cdc72543c5806a383c1e2803b1157054c6ff43c5878a383a2f4c60d0c6d0f160ab8da283e300fc01d8e4907a637fa01ac0350106393c0f88dc28453178c2f28e490096388a0f8cda300c305cc0768f7f1c9900d6727803512ea393a01ac02f1ca2370c0d9836d02ea05dc72680350046069c0d485c70baa090c719861100c20fdc1e240619c9a370c2ae85511c9211140f886b30d2d00d6726802f1ca2370c1da83b71c92392c36688c322ae226c30788d0805f370c2ae81750aa205dc01a802f00460ed472480611c9a111421282291c9e10041e242298a2639342ab85510b62168c52040619b8605dc0ba8035005e008c1da8e4900620edc72585d30bae078c0d985f306da1b8c1fd8e4f00c2090c71186970be2106c8f9883b01b647bc1ff8da3259a058472c8e450ec607bc4558e3280c3393c0fd81fd1c8a05846d1402f805e393c1fd802f1c9e0db40d382430baa06cc2f9855d0aae0d9c2a883f5088a08a434b402f9b86069c711802f06da090c2ea81b30be6195434b841b00c239348f683f9078b03b46d14061834e388c1f883e51c92392c2f88061107647ca114c6d70f3501860d48e3300c618740ba80db23de01841ea8e0f09ba053417a873c83c705d40bb9276809b172434d403583c6392401281b30be60db40268e4f08421b5c32d82291b4600f401d82431c4637fc34b85f1095e106c1e288410f6e081401a8e448453013472785e902ba08a46ff45e99236370a114ce4f02ea155c2ad816102ae0f947228e0f028a45bc18b8506809b370c026803b1b460fec48d404d83c606cc2f984210dae196c1fd840123da01340dd869683c70fd42f441b383c608a46e181b31c9217a401f8da307de246e0768e4c8bd300fc6d18049133637fa0d9c2291b86394c0f185e9085206cc1178e23007a011c6d18dff1236266e0ae8e4e923700948f9883b01b6011c6ff803d1b4605d40a7815b1c1e3914924814503c20bd427c8e330e7a392a0d9c5510aba0ef422582291b86394c21481e306da091c0d9803d008e368c6ff891b02b6391248dc91b1bfe0b946ca8bd6923737fc1de85510ab6395c26c899a836708a46e18e5303c6009471184290bd206cc3b3c7ed107e47ca114c2291ba203848a48df68d8b25d473f45b581be37da116c15d1d0508a60f1836d048e15742a8855b1b8208a42da8e39007e00ec22584d3045a246c3b383ff07ce39b43628e64845b08b42148bf724ce03848a48dd4a4cf05cc0888ad68d8b17ac362860f116606ca71cc1e31b820db41238e38a27303bc6d545b586da091c0f18dc10b6a38e6114914912cf03846cc45b5845216d44b3897582e63dfa4b3c03f0ecf03bc73445b58aa2157401f844b007608b421485b507fa03bc70245b582e62b5c01d803d06d6043c5eb92e305d508a6012855d0aa2365c01f803d0076112c6e382291b7e36ec2da8dcf12ce0ffc4ba8e390ece2ffa71ccdbb1b8e15442ad8dcd09a612bc5fb49679b7636fc6e3855106d6156c6e982f109b2259a2dac8770fda20fc2da91391b960ff46e64e2b81d603c46e54dc181d645240728db88c7737ac31d8e389b2b05cc0878ad6933712cc5fb497382ee18ea4b3c4b305a22f6248dc91b009600fc6cf491b9b4e00f471348f5862649220f1c1e30843155c1efc3670f3508a611492671ba108a6114822d1c6103760bb80dc83c70db4123855d02ea15440bb81e31ca6370c2108e23045e23d422583b5004606a448b8e3307be06cc72587e90c3a018c06d81cd049a03744b980d11bc923d6711822f02ea05dc71584270852393472483b5004606a44b344219b86394c1b682470aba05d40b9855102ee069c8c88023089639242148971014223d20f1c42106da091c0f1817502ee246c115822d1b7e069c4cd8022937b1954203499b845a05dc0ba822b1b7e46442a8855d089637041b68367229209f46dc89bd04aa19c44cd49bd9b820db41b3855104fa36e412a878d1379246e1b6824703c610846ca85510aba112c8a4891a9c5705d40bb896f12e2008a4bac975084e108c6e349759b9610a4734491b86da05d41b3817704fa49a448d802312e6245c715896e923725d44b8891b1c5703446f484291b7136561b6824703c615740ba81730aa205dc1da9191004625cc46d8967089225bc23a80a31b95238635888dda29209f2210c36d048e078c0ba81771ba2108401181a71c6208a446e8e6f034e37441b682470aba1544470896f0892259e1f883f3041523860b980a311b50f7e1f083df041523761b68247034e38c46e8822902e6236c2ae8551077a112c36ec0a312dd10861b6824703c638fc6e8869f02ee0ed41db8e6f1cee00c430e8063084238c411485f123d61b743f4442188423a140fe926a8dbb036c94986dc8843)) (q (ReplayFast.packedGroup 6 0xc4e21e9214845b1b942f9869680bb1894358405380ba39fc1168db107ce39dc1ff8e8500a639bc1898e310be211548ab889b246d115602e8e7f045a36c41fe8e8300a639bc1898e310be200dc0ba8173116a21d42538e09078700ec091422d82e608b4741819900ba16bc73f422d9c5608b46fb806d229108b606f8dd100a639bc1898e310be200dc78c822c86270c4c01e8db1000e010c22a431380ba39fc1898e8507fe0fec6d88e8303f638fa189c05300ba39fc2a8855b078636c41fe84cf09a20c4c02e8e7f078636c41fe8e8300a639bc1f38e770c1e42dc70444cf80ba39fc1e18db107fa3a0c0fc8e5f099e057c70444cf82ea05cc17481208787069c02e8e7f02ea05dc1e18e77076e0f8c0118e8300ea38aa1e1c07b0c62014c1e786c50811014e02e8e7f1ca6017473f83f31b620fbc7418053045b0574704405380a638c4025805d1cfe0fcc6d883ef1d0605d40b9816102420b8c72f4053845a3824024805d1cfe0fcc6d88027045a38241f88e850bca0f6c73b860f02e6133c74493011136014c3f58e1f078606d2267c22d1c1205d40b984cf024508b602e8e7f07e636c41f7822c9ca716d46e84e3f82c2397a362c05d0d89374e01b88af9e2a21043db91ea8b6b011421d9214898f0db40b98177017202f4021824488ab37448a485b487c3131c397405d9ca622bc02e80811ba5017622a8df707c239dc22b805d1ca622bc1fc8e850c1e481c42484fb035224ec71f80c703990f8645783e11ca711547364e4f82ea05dc0d480770045372601c80b8915f11bc2a8855d088611546fb8dc91ba2485401c80e71b6111567b6914900de38fc7278e531fda39dc30e80631d0e115445780d89edb37246e8846f1c9e394c776817700e20a7c0694e4f9c9e37246e8846f06da0a1c1228eed8aba05cc2a88177017a02dc02284429c9f37246e8846f0aba05d42a881770086393c6e48dd11dda37dc7b680e91ca53db6021817302ee3db2776cdc91ba2010c0b981771dda394c7b6c23b016d3bb603280f11b6139b66d880e71bed393e8c88443242937266e480ed1b6137260718dc91bed38ae0ab8e1e81bb01c406e4dc980ca45226dec27f01b1365e7268e810c2e38ea4bac5310b6120d63fe883491c323844ba80df01c636aa4bacd9701ce372a470cd991b7203b46f7476b82e6065a1ebc76b0f1506ce0b981988347189c960410d8c52238207dc7470a0d0186030808701f603840728d9681f7021c030802f01f6365c6dc8e2b00da36f40b981571efe373207dc08700c200bc027817301de03ac6d58d9900e201bc0368da91b42367430e81990b5e36b427180fb109213ec77640fb9b4218741ea408780c200bc033806b00ca03ec0868975010e37240708dea821b04346dc80ef1bdd043607080e91b9503ee6de80e11bb1021e030802f00ca04340b9819706ce138c1d58061005e01940868173032e01a400380fb010e054c6fe4087805e001c0b981970aae03ec0308065021a019c2ad806b0a120d9c1b6806904fa021c0a98dd4821b37340708df281f705d40b983450241021e0ba817301c209545a78153026a36ec61d833902410186017804f06da05cc2ab83670ab6370c0308de501be038c6d18e4d00ce01a403589751c1e38cc13e8e4b1c9e14240d1861d09c6021c04ecb4f01962e72043c3af010e032406383d715da2114097809d0f650186032806d1b46383c03081571c9d00be017810d07fa06cc1f980830aba0db40b983670aa2156c0cb8199091a45841d581f901f60d2c1a2824309a6451434c4e6b819236e2459cf6d0bca22ca71cc11323a5378632d92bc9ba705d40bb83b5007e008a017cde1005e45246e980e91b71374e6e98de094830db41b38a409bc3372c01780e1229237ba6e9c0ef005d292e32b8a4a9b8f45248c54dc18e161c0a086cdc11b2e00bc08691389b8300bc0868e2a9b2b1c2c3c54a4184fe0372461c027005a371a086c10d0841072e6d2836707561afc1d08c4c821b00bc0d9865b0db2043446181cb1b2e03844b98d9892cf00ac0138dbe821b04340178dcf01d636ba48dc0472461238636c92c09187187c1b6836711c122ae1d08a2a8bd3106c95b44f79cd60f8c732410d839604321e9d1491bbd0cde2e8869a8397452401780e501d636e2086c3d3005e072c6d3810d1b5a365c1f183371b550f4e0e5810d1b5a18c44ba8406878b155c1b38798866f1b3c461915711362344304860d0c1e36dc6d484f722cd072e6cb802f02ea05dc19b410d805e05d40bb810d0396365c6d38337a322367c7b687eb113605dc0ba91911b3e17942d992370da236a41ed8daa839700bc0e580eb1b8d072e017817502e605dc8c880eb1b7e179401581cb11361fac0da82cb02ae05746de8dbb03e3012439941cb82ee05d48c88dbf0bca16cc91b86d11b920f6c6e5410d805e07c4086833722ae072a19bc02d0bc605dc1e988b524be129c19b8dc501be03546f3433781d605cc6dd92c91ba50c4e0ba8173008e048a0f8c10d1b2e36940f8860b0c1a18446d98db71b420c54194896683e300c42f1817502e618dc85b889b1b36455c3f588b524be37842538db51b3e0b9c0238128821b178c0ba8173021a18dc85b889b22ae1fac0b08d971b3600c46f088b524be367c2538db5008e0ba4094410d821a072e44d8f6e821b) (q (ReplayFast.packedGroup 6 0x5dc05b824108bd17b62ae85570aa2156c7208e811cf202248c5445f82d6078c02b87e901b6185c6cb80e91bc5078e73480e91bd105ae00080e91bbd015e01b85f123d501466d48dab1b660efc6d0402d82e605dc05b86890171009e31d802712e60182013c02703c600b40788e72805b018401692130bda078a016c1e300e217b2013c05100ae009c01688c312ce0fd40fd8dcd02c23712016c0530c76015c015802d08be05ac713445f80a618ec042c17302ee0f4a02bc63b00a60184189805700c2078c042808b0bd902161b6836704fe03642f6405780c2078c02980510be6196c36b845f0d261a5421e8241010a014c21e861f0dae196c358824d00ae09e42f6c0f11089015e029843d0836015c0788e3b1bee408489e8f14810b01ec078808488bf014c030863b02e605dc05c8691016d116e00b920a87ab014c0b98177017202dc20d82250482388c2f888ae83c70f54726863b0dca392c028845b0c4223d40f1445b80c2014445183f51c9200b41b6836708b6117c35c8de500de36f400a801700a617cc2a8865b0dae176c8dc86f70d261a5472b841b044a09042f688af1c45117e03083d508bd116e1ea8e4d0dca392c22d88f59cb2039c6f2806f00da38cc43d8e0e91470f54372807b080a0184029863b02d50f5602983d5087a01821eac63b07a91b9637280711bca1ae631d805301be370c07383131c9918ee31d86b91c96001c372c02f00a20f9422fc45f1c991ae6003802f008218ec6ff805300a217cc02b815b1c8a07bc3728e331caa290430a8de48c77014431d88a303de23d40ad8007005e010435c48f581ca379a451c0070f6f484c017463b8c76001c017805300a217cc3728007148203946f1463b800e014402981c511461edc31d8a41000e00bc02080e50d7205746f9463b8dc6001c01785f30cb618ea3dbc007005e01143db88a300f61012451c7b7000e00bc02980510be60fec45186e58cb61b5c31dc61f0c76196c006800f0dc9228e0e28007148203946f58def077e37e23dbc007005e01441f283e900821edc0788e048f6f05740788e7a878b003400785f30aa2196c36b83c50c771a4c059869489ef106c11280bc80a3014403084f71ca114161208043016d13de27b800701ca484c6fa44f780a603c41898e7c845301140b5c44124290146030807b00a605cc0bb8051076e08a427b8025005a00ac0148e4f1bee05ac05f83db0482021227bc22900a2018431d87b70a0a266c1db83cf1c9e01140208e691c06057427b450580c2014431d83b71146393c02280410086392473886bb0a09228e0308051045218ec3db817502ee23d48c883db00023a047268e3b0bca228a47ad1491c9203946f447b780a637dc00392148c7708a4028806100a618ec0038071062623d231dc7b70452014431d899b933636448a488449b23014c46ec36d06ce23724cdc05306da0d9c72688dd91ba1b1231dc7b70bc608a4030807b0c7639344b98043041525ce18980528c7745240728de30c76228e02a88a28f6f08a402883b700c2393c02187b700ee01ec1b6817306ce4524141841704220cfc0cb47b7876e393c021804100ee25cc35c87b711eb3934422c0e51bdd1ede0298173087a0f8c05e82250f6e03944cd47b79bbe38b46f946b99bfe03946ea463b8aba155c2a8855b1b8d14167138e030bca39c4305863511361fac8f1814f1cb623d470c445f81ce484c6f242298452001c078845b81ce45f2114c22900c20f54029817302ee03c405b850522a21ae21ead21500c108a6030805301e2117a0b5ce271c0617fc12081c305c6083a028c06108b605ac0288025005a03c4704805280a301ec029817302ee014407880b9062602dc1ea822504822104114808487ab106c8f48df687a7090405b405180a6001c02083d30f6e106c028915723d203c46fb43d380860104003822500a21fac43b80e507a501460288175108a039431d860f07aa13748a481451baa053c6ec463ba29237aa028c17700ae0154028863a8f6f05cc05e416b82d6392a35cc41b088247a4724450580a6089412088771c45117e0b981771ba105ae02b805302e605dc6e8805302e605dc0b580b9016e106c2208225048239248f48e23108208a63db887682d7183c6c9809902d605cc022804304523924711845f017a089443b87e90fda47bc41f920707aa47cc208859308ea1ae222fc0451c9208a43078053083610f48f98e4d107604c48f788d108f6481a22dc06100f6014c6c88e4b1caa015c22f802508b5117e0b9817701720c4c220840688b7183c6c9809900a605ac0b98045008608a47248e230a0a393421e80bd044a21dc3f487ed23de20fc90383d508be116c35c4d9180a615742ab85510ab603940788e1f1b22462c7408db1062538a643b91f1240d3646307805302e61aec6c88df7242a02f401280450086089471385e524e136463078057013205ac01692f50bc6226c44c915723de47cc90383d50836117c22d92150d72001c9098d909c3f014c0b98e791ce610f418985b5017a00940218e65044a38a497a918910ed382690a8df7887a11047344dd1804a00b40158e491c46110412080be9b63001c8a448758bfe082a372c551078b46e41e246c58cb6189c36c86b08c631b6c31844cf82e605dc26746318c5209b496044cf847e02da22ac1531cb9) (ReplayFast.packedGroup 6 0x19443774d9385820dba6c8c13d031929062e185bf0eb1220e03988829337266c62f80c916a1266e06380cb173d25ce88f83a292cf01141e648f5887a123a46ec40d080601ac8b348d38192165c0c942d9848a0b641b748d18f423622461c11f031522d635785da91631d442ed48af819611d407c48ab814a228e23a90ac8fff19c43ff48a18b2a064a44cc0b5048d223e063887b826a063243cc6ad1d89212641783a2908f04f42ca8190907714bc08f883a908b15d48ee483b878e135a416c7430e96176a3ffc0a504691fd641687fe8fd7098c400882e8f6f0e44812441d8a7210723d6c37f24b51dee2f888d2895b0a8c25646f586fa38e2372c47124111b462ca92648d770dec845405b80b64a4a15dc1a5057519663bd86588d7306943d645e9853e17a2348c37f0b690f4e1c183d28c7700dc78a462380c6408230ac3812161068e2ff81a2817f0b8405f40898c020222305c5890f15012e02586f48bdb0e5c8e191810f3117a61ce86af03aa450a2dac57324c5156e0eb8065041514762b68111070605fa288c1d12459052e2cd814a8a0b15e424585b089f30dcc14a83a289ef15bc8ee43098ae60c22264d0df02ae40fa256c1d50d52450a22fd1bf0321115e0c9902301f110fe2ca8137032110de14c88a487d70e6481443e9882215ac2a443e38e321e221ead08521250f4e2ba8180878b13847af43bf890203da1d0c0f70f861f143f2884d2106064a1aec69123750c4e2cf819c8613028c0c04307873a1aac3cb42f78b2e1e643ca83850d3e0b3e846819284531d1496741e586ba0e1c0e583a283c70e1c144821507460d840e5c2f704bd068e02182410385062621b843f0abd05ae2fd8034821b0c241ab830681bb0e7406c40c58b2e45e40c740bf81fe3dca044c049111d021e01b85f11169021609b813b16f101b636d81a2806717ec959402d8562065a013c3c7081900960138085004a36ac6d1806d01d23662012c06d005a009c0428dad00c2014c1b6817306ce10f4044827d006636a41db8e4f07b6009402080431b4e366c6cf80bd095e089428e4033804e02140438daf00a6368c030860f06260114019408780a601b41b6836701120a0c36c865b248a09f40438027010a018421e802d1b5a368c2ae81750aae156c0bb85f303ca0fc497686931b3e369c11280370a3a129c25684af1b6a366c0f78041031236941d580230e3222aa044c06d004e02140308053011202fc3718623018a0f1418940c583de36646d18db304b2072a05fc0890352021c013808500da36640168dad1b4601846d780bf1b66096435d860b018a36a41db8e4f07b601046d38f751b3503160ba8177079e118c4d08023008a102205fc089021a014a044c087004e02140368d99005a36b46d180531b42095402d80891b5240843fa88470c2a4a146d98db70db24bea044cda11b460f6c46e8da71b6640c41f28dae810f01840298007062501b603080530f6e001c1898027010a1edc0388da9005a36b40368d9d09c601bc6d0861d0aae156c284804f1b4615446d583bf216a21ec6d98849108e36dc27d88a10c4a1cf443c82f51b4a490c2d88db50b464c046d786571afd0216040802f2426020401783a100a6021490a8441059e05dc0b980b7044a106c18981e302d601462f88dd2805b01441f5802c80a300b41db802700a605cc0308da307c60fa41ee8dab1b5e369c36885e300a2393c01280410086366c6cf80bf1b6a17ec043889b25ea18d46d9860d0cb6480437b8db6810f455c3f591e909ee015a028c3dd1b4e0fa46d78da307c636ac3688da10c2203144688d99113201c406d80510c4e03748b3824d09f2073402f8d9c80a301c4520402d80a200b411483f707fa0e840438e511cea39f4044914901d237d2044c06900ca38f40448df48743001c01c802e810f0e84029817302ee0f4c04343a1810e014c1b681730aae0d9c2ad8177016e02e4112841b0cfa0b3c1d0804f00d20194033845f04fa017428880050bca374c7328e691c6e02246f443a182e605dc05c841b016e08941d085e31ba645240b543a1a292078a167ce231c9200dc1ea422980a2009c02980611b5236bc1678229080d0b3e307802700c2368c1f780338066369a05fcfe905a222c2019c5e300a610f40b98313017a010c1128d9f00ae1fac44d91a2805b01440138053006602fc0308da31b5236bc6d08063005a16d436c8da7206236ca016c0bf00a201840298407008a00b205fc087017e014a019c053006601a401780bf807200b2019c6b300a2009c029817300c236a46d7860f006616d421e802d1b4e02f402188d1044a367c44d87eb00ad00ce6d78da90c1e06a4029817502e605dc2038dab076a17f4022844100460f3405f804f00de132411282411b32366c6cf8457006638a2028c655004e10041fa8da71b52368c1fd80530be617b46d080510cb6187c16781fb1b3e00dc1d087e91076015c2f48f148743187403180db241a0732167c61f00a6196c013840107ea369c1fd8dab00c205cc0bb83a10a0a0b3a1d0c0610be6081c0d382410086070c34a91fd1b4a368c1b383ab0da60e8451242cf9b4a367c01b85f10aba05d42ab836b0ab60bb46da82cf0fda20fc45a8fe9094e06246cd45ed83de100401383fb1b56195c6d28da306ce0eac36983a11a4d117e2f6805302e6))))) (q (q (q (ReplayFast.packedGroup 6 0x722118cc09042e08541c08199072e0eac143911f0422266c73a87f902e6359c336877f0461085e6048199072e0eac1438211223e05cc63c8b5118ea0e04336899b042e0af42668d6718da1fe43f286d0842f266c6048c79223e31d4336819916a205bc1c0877904220e5c1d5828702e630f41c791810fbe1fec6b382b50f82085c63b8b51071e46043f087b9103e04d44d689a90332469c32b8c6d0eee1dbc2ca85130e6a4704278830b0926125c311806318ce1fcc46187b3013201fc8a84d6785da0dbc0d782130465303e2ca85171e31302673c911f03320e5c1d58287042205cc60d8bcf182e2cec06383912272303c15e8c0917ce0d4c892888e981f031c73c836f0426378a604ce79182e0b0415e82bf1ace306473c8bcf16760e445f3888f0fbe230409a80c7033205cc8d38c0f028e165471986570a5e03643b78c09094a3d943c8805d2313161c9254d679cf20af46b351398d4230026b3cb3b17ce04d43bf86c11832469c0a3865720e52fee08f91228423447c0cc839707560a1c5fd821118f22ef46c58215118f031c8978d668423066488f839707560a1c5fd87051cf20e041088215118e2ee46e3866d1336354c401826304c20e340e28b751ae739dc5dd4d538ff623044408785013215b44618ba8918f08541c0839707560a1c38280c71cea1fe445f82310cda44bc8598785013215b44618d5284630e5c1d58287042a031c73a8863072205bc1c088c50fbe1f8c11888050216047c1318d730d3e15b48e191cf0b3a35f2462c391111e228467a84cd1af908461c08199072e0eac143870516a231d43369189118a231c43387fd23160d641c79139046a30f46298099099a161c461818b18da0844633518ba31222fc3f28b51133646028c4c7050f0a15b4633871f18ed460621f818d18da04d42668c3c97f70e5c73c8c1b179e305c59d80c717f6378e8978c0097f70e44063870502e639e4109835306de0af41708be7111e1f7c3f188c10f8e46046f18bfaa30315c433587849bc7161c0c5809901ee11ec60043618fb20d82108c10b1bc501a6104821100d245c28bec69f224945465a88c5f1336234c81180f28743031c1d04e7f9c0608d22dec1c5064507261c8816f072e1de41c082151cea470c3fc869f1c46098c0d788031cfe0bb20e3c1c9038e16f2891c523224545163a48324a27b1c646b2513b8faa1f340b251398702185491c87fea25f1a846d451298cd246ea73ac3910fca20040c982630b1639d288fc2b121e5072e3ef87e30f8220140e548cb8fb6232a879c397075542fe2fd85f50dd13a6e0768e9aa16b11d4858c0cb01ed422e249845f8b2a117a842c219053e09123f8c56f0fe141269108007242d40c61c78456a05315bc1ba87f1822205fa16ec2ab068a0eac0dc834505561fc213bc5890c1646d417382dd04ee062a812c2e70315408608891ce9fd30e5415083aa9eff028c0be4f7587060c2273cce791edf0e5c0ce4f6d870644a217ecf8105fa3d4a54ec49f0e821c3c54e4f198926117a78ac59d25693bbe1a283aa9d8b0af41904e799cf23a3e1a2819c9d1312042174e87a0921dfc82248cb91961e1273cc19d1cf20eaa742ce991dde03b47c84e839d323a3c0718ec89d03019c0a14e7f856a1f0273ec4a50abd0b7e16f836e9cf7206c3e84e798556067273bc2bd0e920c8a73ac69f0f3507060e083d48fe30d8c1b282eb0fe244da739cf231d96037c7c94e7184220824737c069243939b6034831e9cd317c401b86f29b570e746d54e65815e090a72fc517225d397609a83049187160c46148d191a2363272dc8d31ac939661a983a29b571abc3568daa9caf1d2491f878a9cab1c643054e538cde352a6fcc71d1bf13946344824a9b8f2d446e38bb89c9f11ec4698e4d8192387a1d0c4810ad60e8241ac8352349392e34391b49c93032421b4e458cc60172720d133237138fe23d80f69c7b1f944694e3b8d0a46ea71cc375061138de1c588d29c67195c3bb4e31835a36ba716c42921e538ae2a5909c9c530d8c1754e27843a0dba17fc16f0fca200417f882491032ee44408b3a84631de43fd87c10ffe0ad41188d469c4719b410a82329b4b02d46d2423185d6161c0d782310315387e89d87e29ba337441d14e198ca60ab40dc82089c1f0e440c94e098926470208dc11b23c122860638391114138168d28e038ffa1f5a6ffc4890d121ba2429c853106d37e60df82f29bef061c05a91c89beb145c6ba4df38e520bba6d3c2151b4e21126f5c8010fa1379e08b811b0045378e2b691ce9b5b0e6c15e86511b6648f43a48dad099a1a943538323064a116c90080210289377e33484429ba7165c8e84dd1a23e0632455c5710ce222aa604c779181e2f9c5fd8b3b180204f42b8841102de06443c287df0e0a203c3bb84930a5e30226e6c65b0489371e3508b9e9b8b16fc92b4dc380824aa26b1c2151b52358a6dec1b905e50da61b4836d112d36de676813716e92a76160870295332a6454e85da9b6b19b45fd4db385821c3c8d94db188960fbc2244daf857e008a6d6c71d0edd36ae89591410582176a6d4c503072244926d3d0bf0fa10bfe12f82ff031936962c3818a91631d544584da391ba001c01f916708153686022840c912f450444b836e9b3f07140864d9d80e210226cdc6550dd5366632a86f09b2f) (ReplayFast.packedGroup 6 0x6740b882ab054a266c6c48c191776359404f8c76918b23145dd45bd8c061caa22dc33f068a0b22223d24508b6176a18fc5ff038507ae321877482e305c4918819c82e3067415582a5072e0d2c2de80d9234e051c223801303d61a7c4cd8c7502e2231c7ab89a90f223da417d831f1ea526a64cd819902e61e643a2805d2582198c8da8f6306de26a4083918883d7111c0cc817305560a941cb834b009e16f406c91a7028e1e5c3cd87350e8a152c5dc899b03d60dbc07f818b013205c44638e851b8f0cc47ab417196ea2f9c61e821502e1111e0cc82ab054a0e5c1a5804f0b7a371c3cc87970a96195c0b987750ede3dcc1b786630f02088c0c58009088d371e0cc8173054a0e5c02785bd234e1cd43a2927106de2ee472281eb84260aac1528397069616f406c91a7028e266c0f58dc71f523e247b282f902e22dd26e3c99b072e469c0a3834b0d6e371c7e581710cae3e1e7c382f91ec105c60b88c3c9f97195c7d241eb83d645c400882230cbe39947e686c11fa1399635b86b51f952ee665b8cf5177235f415b83311d0516f60cc83970696013c15282ab02e61d2491e8d630b7a0c9c19281eb03b218c416287750ede1ac48da85c10a5e1cc26b1c01905863fba2dec39706961d2402791a7055605140eb86570b7a1dba63acc1718ea358c5dc4df9869237e20ddc1bb1cc949fe2c184d2a4fb3a4c798815d1e0521861c38860a4f7002400380d4a4f3389c02e445b88b6007406952778d1a49d638a8788a4e702841c58e4ea4e31bfc164526f856e3a0e1c78e82a1df1b043bf90eea4d7228c91491d2a4d31604268512f826a44ba406c163101a063222bc0c708ad499e8bb91d2a4cb1d340a251e187264782729c2b71c45306e1b882d685a702d46d28243021606bc16949a99352394c60d51eb847e0aca2f7c5ef23d5498e022921ea11342246da525d8e0a1db292dc24f060549463f0881f1cb9483610a83790f81397615b83311cb936d61be87848a230d0c28846fb855617ec0b9839504324504928836f0df602fc2ed818b03aa068c8a1827d0c3e48326c5c33105ad16f60a28007010246bc106425f867e1f7c3f187c1100a0ad42de825e9a9726a46a58c1b0cde362a4d4c9a90cd636d24d4c9a9182d495e37d88b4816706ec05946598036005432c5251a40e0dba430c32f10c115fe2bf83c708954926121865b0bfe1a4a711c37b1c4605fa922c01b002a034a91cc67b0d1a22c206bc0190026035a8e4c7472391396e5dd8cf7071e396a91bc331060942061c69080902f205c35d40b38166090a918c397232142661bd817f102e4262916c70109420b22906c2430c46082a905c29f03a20e648a15209858e0dba903c5d700420b228f9c019001602e28f8c0190171009e32b852f004d0efe14983be85ab0adc19782d4a3db069c0d48208a3d31d343ba51e186820eaa8eac58123a9474e208847508d5388e08a8e22a39b0aac8b551c98a4649728dfc0df02c546ce09b8166a2731f9489c4e85809e2d8c7428cb6a31716148c54d998912366278cc2091e32083a8d2c5731145468e1ca82a523230d2c1d5518b8d16460638a8786912b16148dd878b0cf21a2c44a516b8726459619f83aaa2a7076419351518086081a89ec6a108d542ce38b87868b6b42cc70185b4a27320bc27c51358d3e19a4375512f871e206c3f28303031a0714061827ca24b0324368421184221f5288ec38709f1024613a80909e3300f48d7449b8a5e1dda134c2c50e1a126a060c2690181099633491cc84c309941ac826090c33c644305099822a459238dc71b0e1a22d2818c5750d753c6692883a29d9b1c6c3bb417f86f615bc08a817e9d1f00ec0904847871e211a742c547193d3a0e09e8595060a42640c84e7985521f7216ac3a3226a0b52711c81705ad383638d85da919715d41c188cb07a5378e00d800d017136de7938ed301be3e8245ac6ad116935ce76486cd1d99354e003812298f3004400380ba98cf0e548a94c09803a003c05b404f809e06725fdc26d247926a63388d46892f0e1c1d1404f892e0a940274497833a0d1424b494d8b2e032423d903091a336dc463c13b026a2ec2462c0c91ac922062e885c90eb120363e687e09007148424c87b3878e45aa3d7d2b50f2e16743168758892f125c0ce4707a1320c0a045c283011609fa32cc0d52489188e03292128a8f032423d8e1f1ba5125e3ee804e8617071418541a191a2348a048c091034108c67418e8501be039c790411b8b0e046a027ce8f009d085e3f082118f9a059a0e4c71f0b062fea0e3c39b223904e6175860305dd026e329876e809f06740cc804f0c161c645dd8199009e182c1cb899b1cf20eac88f82870e32026c60c8215027105c667a912f19bd04e638c8d89225e44f204fc215225d026e38c8c76809f447c1cb83ab050e302410b8215009e2ef44638d8a809f085c6048e79223e06641cb83ab050e08444cd81c91b8e013c15e82ed03be35ca027cbb90cda25344a883810ef208540b982cb16ea0e341318803100a20243fd8d531102388c6b380990136027c0d785ef056a230c17981b5101a2ea43f487ed0a8e05c438386590f6a071c3d7804f027218248b791711c19072688f82111812085c1cb83ab050e266c1c08779042a05bc1c881c90fbe1f0415a823083930e4446281930b16)) (q (ReplayFast.packedGroup 6 0x11ec3358fbb1e6a032405188d88953003c00e80b911f628dc33580a309023cd2230cdcf0b36174c2e685c5002e4ba41b391490f361ac42308a71090e1a4c51b866b00a511862e985c5002e003c00e84870d2602e4029802f08c2258c52780c91b72028c48a446192e219ac15092fe87d3373c00b800f003a2994559877912120e0c1f4848725d2291c05c9149014639ac4ab43e99b9e24240b6859b076e003c1da801d080a16c403d85770af229f452380b9014611d41848f2b1e623cb43eb87db09521f1c1f4846101e9373e0b9857d24bd2606150913e91d3373c1da83b7080616a42048981090e4ba403d8017001e05cc90a802f12120a1c4744dcf876a0edc20185ad0812260424385d30b8a005c00e81791b92373c974802f0f1a1a5c15581969b9f0ed41db840325d20ed41db8403090e2604204801d02f237246e785d30b8a1a4c00b836d005e014c4b881f504914bfe50687a1148d373e2e985c50d262acc52780a325d2014c3608dcea1d715ec7804981876e0ed4246840291d3243c46c88fb038e2534474497192e2291c338898092e319ac3368970a1b743ac86d52fd8b3214228fcc39523f14bee00b801d01a94bc6010800f076a0eec9788126a5f304d409d894aa5eb16742af52698e2e49a2978c4d10b06048207dc79f01f62a5a934c3b5077649a2977c79f14e103ee2ce80faa5d30ee41dd92e8a5db0ac48c8520f8af2483a975c42900a54ba62d685a90abd4b9e1559230a5cb0edc1da848d0caa100a07dc3b7077603ea83fc0a320fd4b8e428842aa5c31f5443384b6a5bb11d453252c38b56497e2cd91329b43166c282403980723682875d0eb09ce410292ac5bf0b921a5a31ac5e50c6945564b38089031542ee23c8d34919342ec92f4893a2aa16922f1c5e3258510ee21d925480b723240e640578c3a016c4498056a5b7004420c52d990aa1f6c34852d58c3e18a4105475b8eb648ba969c38b06e20adc1d1825b105d4b3e08882110fe1027e068809ea40b15ec854480b872e1e6230bc13523a20cc410b429d80c6095c30b880b053922e645c84f2839b1874902405580aa07320dbc037036d4b362ac854f09a134ee60586711a754b2694e83aa9aa7004c6a952c78aea10da770c36507551a8e770877f1dc5184e30986a2a57f158c2c692bda58e473a95dc57d0315461e92c91870d254abe7b692af03214ae635d92af087d4ade1ce8796a56703448464f7f8a4e066273bc33d1ced38662b98f7e9b5b0cf46d64d918692386241dc71f107521e61c78d908443088443c523586f648d2958c36d004a19a4123402b805600020f1c80703c548260ba9208838317d40e052a98a32304a952c37f03014a8e1c2836ea54318041e64e9f871610fa039c0732455383e0638e0e9d2708c407280e101d23a4a745c0f101de3a2a74ad2a121bd39ce7398e951d3e03ac77b49678882259a903d207254203c474f52a1a40e3eda74ac0e101ca3a5294ec36305d94a6e0528fcaa533006400580baa51f069c94752978b121e3a949c407076a0f242ed48a58ad22292948c37503014a3e0d58244a4c317ec930869aa51b03bc74a4ec79d223b1c0778ed2857f0afc94643378b860cda946c2c11cf94a2e71882ef05da069c6f344438b0e110a941c1a725054a260518aba92cb0a541478964a50f211c50c5285857a0e6c190404d8b7e0132084c147021113162b385690aca2c4a260c4c5098138b671690fca50706a410349678bfa259a940c36305e1462608e8190958702940508ac289630af425850b3a166462292bc28b189549463f291d09b5f05cc8a08daf06dd481e07280e91db14626599828b168d434628d8baca1670a541478b2c9ffb159c2b285631a7d37ce7f78ecb02b63ff209cc2ef0dee04e46f950a7a0823b2c0a78ffca0eb146428d8d709fdf4344763815d1ff113a62c684e89f9719c41c090749f53175c2e687589c1b05fc95788468253004c003812884b70e440b7825a8e1b1c347064f898bae17143974e858b0242ca2dac0a70cde16d272dc60b214e46d2722c5fb0d2d36262c091cb0f1531d609b8217087d096e3f2881b104a063412d8302977325cc469430d86de0c3413e499b8f76474a462c5f30bf61dba43ac57f2332112a37dcff106dd0b4e0b98e4482e3067443a8171050e06641cb83ab24620d1416985890c1646d44cd87970cb6362414c829318ee1bec60c42d382e20a1c1cb819907560d14196923110ea266c3cc87970b161a7c5dc8d89053232e44628cf718320adc10c8cb9177635946c68cf71cb630641be912f0fc6204c3dd82d323a635225dcc171050e48c46c4829318ed266e0b88287072e0eac1a29231177221d61cd8171050e45940ce4171833a266c0b8819902e60e5c1d5916b22820d1463a87970f3216740a388c510ea182c8da85fb11a23d5406c827506de231e903925690eb266c0cc916b072e0eac63a87990b3a051c3cb8345065a05c40b988c701b209d41b782b510ea362465c8bbb1aca363467b847b06fa04d4897903f10260b4c2474875872e31d43cc8171133645ac2ce88c70f2e0ca40a38d8918322eec6b28d8d19ee2534336813500f641148a385f310e9231e0a38f55118e33da5dcc735177139162c48e4098eb1cd44cd839707560d148b58171177332e45dd8cf71cb626a61c792509337) (q (ReplayFast.packedGroup 6 0x377a1ddc3bb154603ec55643bb8406299400b801d0b56035492f8957019216bc6f743b786fe16d2101c3b5076e0eec2018405045a2a8c2e985cd0d620e7407d896d0406229610283aa877708b4551846f01f6123c556822d154603ec0108017003a1e7c55c8a6b06ba03544ae898701920a64452890f1cd60eec2ce8145152204dc7af49cd9c3e064a4ccc66f0f59264e15091f89297174c2e283b9076a302422283d10fdf161434a43bb845a2a8c07d83b707761fbc2ce894b0a0d25b651587a51559252e1168aa301f60edc010801707761fbc2848757028524fe0ad8fda925b15a44e643fb8686464a136c26d07f5249e97c89f5026e24b21fdca250f462aca136c79f127d03ee07d896d11d24aac493859104ca008400b8a13072e469c0a28a5b04da14644f688470fca22142d2879f0ac629c48ea8a5481f7167c49380c9033a25b4132894b003a005c06a88e9124e00841cb91a7028a09b41fd813701f50fee4fa813501f716440c787e30fca1eec44283fb0a26146c28c80fb23aa29d21fdcf5f0b4a0fec29c8f610d6e11aa4b6c265003a005c06a88e92556249c2c88021144a29941cb80c9234e05145458519026e1b447af87e50a5e221453e85630b49252e00e801701aa23a4955892704ca00844a58a2514ca0e5c06491a7028a258c545494b924e007400b80d50b3e252c4b680c925dd25b647489270b3e008400b879f033a0e5c8d38145152e258e09b8f5c929706640ce8945a3460142474c265090623a2493c59f033a167c0cc8945072e099449389570f2e1d74305879f12c5251613285d30b9a468c358426d8ba617343a4923d06824784193826d0d61249e1cb91a7129614640108017028a09944ab8927027624b43a4914e924f0084007879f12c639549348927024e25140898fda927f1e945184933a2660d9c3cc875d0f150996955826492430d1c87948ef8d3e11aa46cc7bb11161692395c7e5108d0996132872b05620a9c1568a13133225b449980cb0b1e0a1c1dc83b50a061edc3ef87e3141a1f4c3e391f501ee23bc04c858724fd1cae1328313072e167c01085d7246243cc8b5845b03660dbc4c986ab13261a7c1a285c50bae167c4ee872b0ba6008400b801d0446066446c8143127226844908513127e4bc478149a18ace15945274993872e470c3cb859d1f5124fe1db83bb0a2641d42ce85089273163c2c8893e9243169444287e522be24848e889a10722264a490c93f12722484503c0cb23a527865388a0713c22a0c4b1858f1403044c30b49dd9e5606624e6c5a510b648d2484c11d0b491bd6158923084cb27744e68a01072e3e248d38e3b121211bc1db83b508f2296c32884030a5e295415882650de93e2623c8a6a9ef705cc2c391329c530e4495c49cd940211e44e68a6b068e447a708c3470755280623c8a1293bb11fc23c8a36936f0ce487943618a0610440688471211909de1ca81730042175c15283ab068a116c1b78213155a005c01081430b16261c4ae8a0113ba04d414c816f071e474415b83791c220d82028c27700a238a44db801d0ba60d7411181730b8a008400785d71ef538a613b835d00a200742e9822302e61714010800f0bae38a47bdce5503860b241b7834b074e3e22714c27706ba261c4ae8f2b04ee0d740288e29051a027c5354e29803a174c11181731c5239545564e298042175c1648461872e0dba028c60b1e5646d413b916b067e0e4c0b9858906ba01440078021003a174c111836f057a4754093818b087a11841db83b50cae101a230c3b70042005c1da81e90406100c3ae8529028a0c9a028c01d0ba6088c1b782bd050e014222bc39108ad01464db800f0b8a070c5568017003a034c4ae85cd08360ed453586a101a2027c9608f7b00a23eba13bcf2b236a182c2c481730ba6171401085d70d2e0aac230818b1056090413b8e2923c20b241b783a51f13173432b80689c53173400b83b507763e242698e2907560e4c8b880690802081a714c0210bae0e9443ec45b06dd09de8da8589031609040b984a9074a09da254ce290755118679591b50ba6171434b82ab0c160edc1da818308c221f424784a9080521f61db83b5091e10123f7c519152111862e280210bae132c43e87ef08c13cae158860b236a1a1c2c48f2b0316246c2e691db1cf20eac1c9865500d126860c988d3018e26828edc60b236a1a1c2c48f2b031638ec0b983a522d617142eb887d0ba60edc1da801d017e0dbc1118655080610248ed92fb03da0a0297fc68523694ba63438788a5cb05fc84a84b891b30ee41da868911b149fe22586e7088945261449145842a36a60688da895472a8c0ce50ad88e642b2551d14506962a8a8a2d11f02e13cb61cb91a69e57003c00e8e3b1c9602ea781c3b5077649fa770c585215139de15e839b228939ae0b98589226536f615e833905dd292e32886f0922b0d246de490988f229c247dd1d322be1f42474c47914c923662c380b508950fa61cd8e76845b4b9446c848707d223a42bd85d325d20d9c2ab84af0f1a08b43cc8421053e017246cd0eb07d112be00b800f242a00ba254c20503fa1186770824287d3003c6e7801d11d20fa4230859b0b6215e405c85d30b8a1a4c2bb8021076a12a45388915149e2a0c23d80a31e563cc425781231e0512a6007801d0172005c2548a4b01aa) (ReplayFast.packedGroup 6 0x5cc0c5810b14ca335444a8745152233bc53a869f0d5e452461f4a918a2a4af2545c79905ee0e740688c3e94cb33a420d8a650d2e196c32e87950abe1d1c0994a8393f21e8c67d8b7719f2475467491b50c1617ec33d8a4f06ba08a41ce8cd5187e10440688a6505ed00d610c827d227e00d41214a7d8b36202a0f8c4d503e2134253ac59d0f2929c636880c919c129ae2c491b50c16284c7224a6596ee29942cd8cf494cb3384238816f082215ac2c5859d19de124c28a85a5110a1f94411835b11a5085e1c582170321296e2bb859b0b6233845328cc71d3e1f9441787e30f761f1c1c584dd028e04dc2ca81970192296c67091d30d3e4ad461f80d9051e42d47af88af0132058446183a306e23212532c9f90ba6065467d8b030706032436887df0fa60c2452dc48719a9293e4fc835d19aa295467a8cf923aa49dc8d38ce9149e33bc33d84930a2a1e248da83e30e0a2c0c51b8c8494ab166c2bd8799141a1e6a527c9f9144a469c114870b19de1e643cb85950b361a7c45a8ce119ea0d8461f4a47a566140a51bc56f022a4b92518c137181d28ae43387e0944b1e2c2a585510f3245041144a139b2a49dc3c6867b0b692836312878d0cb617124fac749029527b632d86270b69278629889dd8ca21db24d0c4930b1a13aa4c5c0c9082211d406241858b3206124c3c591231216923c7c4b10eb101160228967079a18043c749718cba023c20c400f801e4a2a4b6c00f1c6125760078dae9297003c6c44945801e379a386c00f0e1924e60079238912b003c44a48b5801e22d238dc00f0e3524ce0078daa912f003c44b4369801e0da2458c00f116121c600790a48453003c114416b801e05aa427c00f214520b6007882c8bdb003c2f6477b801e494a379c00f23fd19d600786748d2b003c8fe4119801e0462287c00f0a1d18d600792108bb7003c90045d7801e472a2e9c00f10e1171600791b88b6b003c2ed4023801e008a2d3c59d0e8e1e52257c5e5231a478a098c61d00c61bcc0988634880b0b343bd43df87be10145eb866b17b91016338866d192d0f7e64d8be10cde32f21dacbc901922cb2116c11102f9080e34c85fd088900d600785ff006903ee0059246803b219c427400f803a003c551401d845a16ac2d380fa801f003c00e40fb84060f7c92f401d81f60072132c59b0f2901468ef8532803b09944b6401787361e6a007c4051546003c1da8203002e007406a91c500a20662010c3930041110e19c919a87730e54150914284ef0ac48b5400f880a003c0cc4021867238ba007c3b90b12101479582770886174c2e28021001e1e343058697087a062c093805105ce319a1dcc405154609942eb43b581f616d213bc5d3076a171413b869b080a2a8c221848f0b6a080c32884ae876b0ed413bd1d5126609da1dac9330b06101455185d30b8a0ee41da86950896060c781852f0b69249e158834b215d09de735840500a20a9413b45b584ca16d22e6c3970f2d110e2028aa3124e110c13285cc888710145518265124e003c00e80b707720ed422185d30b8a1a5449c83b9124e0ed422185d30b8a1a542028051054a0ee449383b50886174c2e286951ef6101413b8050927310144a24277a2d609da2e6c3b9076a11142e683d0926710141328aa28baf10142eb49278ba617144938697080a080c2eb878d0a96470a493c2b10caa080c377412b8d3604aa257c2b10dd510168e38203880a2a8c6e784051546080c1dc83b5095e122c2bc920f088a1a2460444af8406065c1588405154608b425792c2921f165c9338502883b124c088841d104523a693388d28fdf031c77a44cf8c1639542c48717024e062a22dc9731d3d1016132820284db031c1458f548407080c13688e9154509b6101846f04da003c1dc83b50af2483c92f84450cd2133c012426d840609b496e8a4684db11ec2408a3684071fbc1368203001e00742028dcf22b202dc49c440588b610123f7c20304da174c2e286950b9a1fbc07d89330b362a8a3f7c45b0fde373c4b68aa28fdf09b42e985c50d2e080c3f7890f15451fbe22d896c8b9b174c2e287ef0d2d116e22d826d0406174c2e2894b0b9a4564493869692af163c2d2494b9812175c49cc59b0b56174c2e2869507720ed4899844b00a625c4559898b0cde293a493c203121f16bc4a545d7954603ec2da45cd8332116e1cb826d0ba617346e78aa301f6116c7bd86b1054a459413b445b82e60e5c22d836f0bae00742e9826d044609ac6e78aa301f6080c28985330b3a39ac07d8397099a0eac1a2895713c1175e6e78aa3003a174c1368173072e116c1b78223127209ac101800f0176171434b85130b0614840c5810b22ca0eac8da832d1342169444487cd124e059a22dc45b0ba6173415286b088b70e5c22d45b592ae16d4559426d84da243c1cb85d30b9a1ac4150817304320dbc22dc0210bae116a4abc79f1559243e1368dcf08090eee2c885a484db174c2e686b10776243c4ab895d04da2a8a4aec95d2586080a4aec3bb0ba617344c386b092af174c2e686b1077625744ab8987853e12ba4aec5d30b9a1ac41dd890f0809255e2bd925e921f08641ce80210bae0a84257836f08b7116c1d54405954603ec4b643bb87760d742e985cd0d62080c0cb82a1080a2a8c07d85b58f3e2ae2202c3b9076a15e492f80250b5e)))) (q (q (ReplayFast.packedGroup 6 0x248c2cd89f5137e04d447281cd231e06da0e6c92307162634718828f1ba106de3d089d6824315dc29685b0817314c405c8e3d070a47648da860b02e606dc2bd800d002a007c09381950316026409082cd039a24bc510811306460a4c4ca83990286278c09a88e51faa1da43678fdc864702647278a0e839b1c141c28371039a254c089833505360e8c418881518360adc4fa8928839b1c142bd90eb066a044c1b880990cd20e142ea801b08de16a421e84190abe12441918c1b039a290c519829b1c9d0c8e40988150fca20c446983a3053629820e6c56b070a0d7c15b81cd13d229841cc829b074226720e6c16f0b2e0732166c941142a29e414d8e4f14a10486006801b212e38ec05d40b9836e003400f8121059a475419180b9021e06ac0d688e308c236ec46a44618142028c4bb835d147102e61bd81ab035a045405c8e0708c2065a05cc8e30af61fc428b87d10fca456447885990b62065c2ea85c70356069c243848d0d2e090c05c83a706424502478c1ab002a06b400d80d514ae03244698dd525450c8e00f800d024206dc2bd85d50b8e06ac00a81ad034e006c47191d511fa044c47885171202166406a83230b62065c6ea8487091a456434b836f074e090a478c1ab035a381c46ac19706de0e946fe42cd859a235246dc8db014a23c2166c01f001a04840db8935059a238c0d581a7032e245c1558242922f0cb42ea85c70352065c8ac909b0d2e194c1588f18859b24d40d388e306ba245c16681ab035a065c198914d1251245e0508916926b238c4b4810f1dfe0284051893506ba245a4e4c4870b61271624685b092d30d2c0cb48e3801a006c05b835d1bc513f689c88d2886715ec282848b0d0a4272166cdbb059a36fa1f8d28713c506de0db83f1032a23944fa89be87e306dc1968dfc839b104478b41b7a1d6248c0db89d1026e165400f8015028a05bc2bd800d0bb211bc84d85a90e2e273c09384a50926145c70e8fdb1c3604442af88e3081e46d40c58669086602648c189c4836f003400f909b036e1c5c09341b78af616642d88923001a006c0db8e3d236a06540c583851386026421e80bb212e275c14d8e4f139106de2bd81cd139e238c08881b707e20d7405cc00d0356069c00d819701720ea412143f191c60444006801b12d2065c05b80a1074a36ec8a041cd8e2e448a0dbd00903523fd40d38fe71c0215ec3c6800d07e2273c2ea85c70036145c4e885990b62123424383cd0d2e106480182250abe17c40db87e923de073480284fd07ca1dd21f8c57b0e2e14b426b877709aa0fc478d4dfd832e0c8422a4dfb8b3a4722472c3310666270a22ac1ab035a1182190c00d002a007c0b98e4502420c840a188e508aa248c47181351c2a37ec0af81111c3614bc4e74455803e005419081430352069c6fe8e351c4a3854700830105a2398c730875d08a937f60d481a71bfa0b3470582f91c4137f66fe82f91bf5239600f80150642050c00681731c8a048449488e5137e043c7008dfb02b204dc7038f7f13e10c861b381a9002a007c0d683209c8b003400f81ad034e0bb4175871f024538f60b991409c63248c063898c91ef166c8c7432391ee032446a4321864249941914e2f93be0cd45164def921602844c14de7944e377e3d18ab49b9f0adc91b4daf865e49ba333c6730cce1e6c2a5878c8ccf0d943c6854f0ccd36ae45891aa9b131d4c53a4283865e394a01ac39904320a0c0b9836f05860b1401a80a9015e008a67ac473212108c61188e931d163a740758ef482b733d475b905102b63f6267accf51d4e05548034cf582a2053c7694aa3890611e45d04a8b8022001c05c45598aee0f1c8b0852b0ab2134a538c7790ada203a47dc8fb061129960cb8a4f99c2293c0e48cf514e2331c3d18cf919f64754674856308f22992527c1c919ea29c4663809916ee0e2c5278ce11507234c23c8e4c949f2ddc0e48cf514e2331c3d18cfb051e0a5461f8be9073a293a52dc7450d5e4ada0e4cd8914e2331c4fc8b770716072467d90eb14aa46d4305839d0bf630fc14780c714b62a0c55187c2950711bc2cd89f901ee121c6708cd5082202945458be90cf6302252dc59b16ee33bc0a38a5b026e33a428b8a3120823d7c39a8fed0f2907260e48c8514e2331c5bb838b1b122a0c6778a5b19d215b4089870914552a0e5388cc70392321419a837716ee0e2c67c8a83234e1f941ce882f187e2ab614783a2839333e45bb8d89155a33a40e48a5b19dd2ab65388cc71b12166c1bb8b77071615f42d8846f15061f8c3f087e50f8e20143dc882f155a33bc0a384930b2a04dc28b8a3109d61cd41e787950f320e7461f828f018e436c7f68f5e955b0e2c3a391a70f2a0d941ce869f187e0a3c0638263074603dc10a832d01322fa4556912695070e2c5414d898a6233e2548c89101f129c6538819519e929c65bb859114e2182c2c48a9119f12a5e506879895230e5c38291a723aa42a46778ce9190a158c0898ce108f22a42538cb7719f6065467a85670b2233e41cb91a719de146453887e5110a2a5c2d24c0f8d3e471a604c7530e9e16d255cc5911c1d2ace0508e7f23e92ab6293874714ea37843ba4aa39c7a338254bc47919c12a0e4698ce09457473c515843e94cb2a0c5f489f90f4633ec5bb859119f24754674860b0e1646d42fd87050b12) (ReplayFast.packedGroup 6 0x1eba15fc36b057d236e36490ee90c30dc443047ff87021ffa0e0c5f3038123561c78e5c919b1674604879891871674419c3970fe5204e16287028fe72a5c8e147ef851619623dbc39d06dd1d364dc89950f4226ba288c5110e9a28b43cf8a2709b628723a6c2f10f421e941a480b9154914462ea85cf0b8e17645578a210f460bc426d8a9881a727e406989e2894f0cbc15b8c1a87c30f8406580c912390f864ce80c712750b3623c90b0805f00bc7b7802f1c7a0662115c2cd12a50726158819e817716443db402f805e072471d857b212e46d40b986dd0b3602ec373876921d507260178e3d073a007c00a802f1c7a0e6c0a1822b0dba14448da924507c20e7c2bd81c9053627f44ac89b3026a031c25341c9803e00540a18511248a0e7c0e48953135e04d4166828f094f3d5c7aa834d23d64092219c91d026a26421f0c60b005d08ae11586dd144d0c86173834c84570654017c8e325a208ac190802f144223ac25383e10e9a10cc790474d87c24b4401788eb094e08ac51088e30e9a0d7414f8a09132a120449792450fdd1d3601792d111c608ac51088eb094e0f8415981ab035a0e74507836f08f6372a219c47b141d0f8647183e10865129e05080a312d60d7450444338356069c121805a87c311bc968802f11d608ac47183210af617542e38487141e282420880a30ae61e343348697085e0a7c42a89950f9242d2017c22b11c600bc1f084870e990f860d581ad11c600bc1d3836f0aba155c115857b0b621d341528445248a0fdc470422b91c608ac158802e84574b4447588e3094e0f84504909712d61a443eb88510f8e15cc2198813141e123423a81a7000208ac79090b5054e2652253d09725a2238c2bd81ad034e477c3c68e3b0cd210cc25382eb0fe625ac4758a090ae61a443eb88511027228c50747f3875200ba253c00d003e048a219c4a711b50f8636e857b0b8e1764342848b08660f441f087868ed3175400f85d90036149429584a520ed1d362ea85c722b20aac34b47298db21b9c14046dda40a02e2190c1ab034e0a1c0178243064100be0d581a7048600ba32ccab9018e387a2d4c1ad034e0baa288c33313f9136e1a480b8894f028436e44618eca1d7417943f98e6a28c21f8c59123a10fb614483a284db166428f85b0839b097412c90c480b7016c01780bb069202e40ce40d38f42280a05dc05b065a0734069826d017505ee050817a84db042c4c189fd06e60a5488e8387105e20c441987e50fa61f34136818313fa005400f814312b204d478491bf031909b66f7817b121502ee069805b039a0cb401780bb130627f414a911d105e1f944fe8015003e06740a18959026a211c8208525151902ee01783ed01a609b41f8851301764aec0cb42f1956a1e8455440bb8b8e00342ec81ad034e006c05d82f10e5246ec21e90ea87e3171c00685d9035a069c00d819f009e0bc43948589031602ec3d28e3b155109b61f6802f035a069c136804f05e21c946f3426d87da15dc289802f001a006c1f8855304da272405d43f187da00bc006801b0f6602ec136c8c3032d034e1f681cd005e278c4b5800d0356005400f801b032e050c497813512ba0e744ca80d304d90fb60e6805b005e0d321f2cddf153d0e8623c8956839b00bc0cb8087873638f202dc1cd005e289c0e6928323da00bc0d481a707420ccc32a840107f20fb41ff8aa906420f9402d808721890f9686c808788f6299a02dc8cd0e7a016c23d87f30002437c86b91570a2e021a1d0c1cd250647b401781a9034e19541fc83ed07fe2aa419090cb219a421c8618e69219d0d7e2c4818a86430c84510829912d502de3cf8a20805f0e5c0d581ad06de003400a801b02e602dc0174323869638ca190c295053625f2166c0c7135d093e0648e3e840305e40cb40b9835606b405c820107520e9c190836e840302e41a581cd8cae47b20dbc48d1b2d02e60db85270b3202e42e38015003e17648cf81cd0e6216c44fa874702861db41f2850c839b06dc2cc919f0a4e065c2d8849902e616642ea801b090e41da0dbc1b7064628640cb892f026e05bc0e68a150a5a02e4166837d0ef2007c00a81450afa166c4fa85b113c60fc423788e5056e0e3c3ef87e30fc23a0c40a87c10f8e207c39a83030f320e749228995018e093c7ab8f5f01f23d54100815d0eda1c1416b43238172065c166837d0ef207343d089f50b360cd41918947150e27c48c7813506be269a191c59b0afa0c8c4a089530a5a2712191c335071610fc3f2882f07460a1c1478323073a1962191c28713ea166c2be89a3135e25944c8852d1b5e16c494787350db21e52166c01f002a05140d689df1c5e28b44af8a9306e20e2c74f87e5105e0e8c147829b13722abc2888a031b5e1cd418341cd839a003400f84a7024e171c2ec80b90e6200540db8323145a24bc38482cd07423f840a285270e9a0d0c32b8772874306a4096813714320d0c26d42cd925e005400f8143059a278a191c015003e006c191895f13ea050c501813514da03540648f4286bf0a3c96943238e120c8c0d48ff7002a007c4fa814312523f8409d8301128e1d1c80f43238e1215b42ea85cf071628ac19187a1150e469c3a38a75073a1ac2191c015003e166c4fa918f028649147f08f4f026a031c4c842cd826a3f820e6c113036f270c05c89df06ee)) (q (ReplayFast.packedGroup 6 0x2962473c77902de0ecc1d88595026e233447f85751046240453f87d1071e27d447348cd8b2a05bc1d983b10a2e29c4466490b8afa3c0245ac8330b3216c42be85610a9a09b442488b51216165c534490b8ef205bc1d983b1104615243e887e723a21334473c8e70a3a27ba45ac59910921de441983ad07663cb48d38747070a142c09689010b2e284447c8a53205204443ea88670f4212f445a8a62920305bc1d983b10a921f9c0c848499066212454a8599120216c413685790afa2a045268913022215841d683b1014638643eb8851085a11d4537490190922a541d78487149a29bc4c58135099a2812424c833075e0ec409b859b109216c4537846f01920312424c5950ac215dc54085170ffe212443748eb893a02ac058806b0045233643787fe9187296426689ea916b1c144f048b18ef205bc1d683b3076215c4411884b085619ac5118895832a2252457c5791391225644a85750ae223ca44ac77902de0ecc1d88549104e1f6c3dd8895146a3dd447c4895875e0ec4607846490ff409c413484f87660ebc09e84eb10e61f9c42348338a4a14c42898a8f109e20ca438c111096d213e2ca87ff10e61f9c2da8385087d20ce29885250a5620cc54785130b2a1ffc43987e71d3e21244278a81142e15d40ca88fe909f05bc1d983b114e215bc5178195122521262ca87ff10e61f9c0b7874306b610fa419c5250a6220cc2cb859514b120ce43785130ffe2a3a416c39b0b691ffe1d983af026e13aa25fc59701a20ebc1d8846f08ce217c3f38502897712ec29b84be8feb1c6472b47f38fe6032c0638ba08fe731840648b528ef711ac29c85a48ed3028c70780c70526387a3a6c6bb1cf6373a3a1c3b10766203a1f5c3310666323a091ccb91aea1c246c64041808247c409143d5853e0faa0e0c643037209140e083d5043a1c3c02f471b977e03246b442ff86ee1de41c5833305fe2122386c28b042a22ac3fa87fe8de70e5c2c2800c8dbb1394270904e812f087c04b4695a09e41642709052801b00343f94675801a20ca2f6c00d1185176600688cc8baf00346d545d5801a27b22e9c00d1811173e0068a0c8b8f003450945c5801a29aa2dac00d14a900d600680348b5300349494511801a252a287c00d12890b4e00682d289b700343864455801a24e2223c00d112910ce00688b487cb003438d43e1801a22c2178c00d10e10a9e0068e4084530034114426f801a213a124c00d105908ae00685ec835b00343bd41ab801a1bca0d4c00d0ce9069e00686948233003408c414d801a143a069c00d10fd02e600685d6816f00342e94087801a171202fc00d0b69008e006802280b7017c953402fa5961e2a00fc15302be40e200dc15302ba3aba006c00d00b617542e381a90356007c0d681a7003600bc36e80b909b6424c6c882450b5244dc38f8dc30d2500be017819c8037006c017c00d00b64a3c334802508a9006e01783e505e2289c2cd800d00b64b440b9857d049212343b485b0802b029c7028690801b021c153802f001a02dc006802f002a2abc2418087054226243a1891114da257c2b48e48802b0054006879f010e0a9451040158f4600360438171054a021c8ba826f073a00bc2e3800d0356005400f801b05e227d405c91a701a6257496888eb144228b45078a190aea11ec0a6892f019204f46ec8437126625aa043c087115e00bc21980d307c2021c457802f0baa173c2e380150bb206b40d382f10a2202e417685a90e0a1c7c085916f088e1d341c6822b145a24bc50a80c70ada06a409a8a2b1ea63d5c50c82fb0e8e3da2115c5d90b8e17542e7844712161e844a9822b1201242e4af80c712010f8621988af005e05c405bc3e10f4602da1f0ca2d0f4a2aba043c3e10556021c0cf89f5115e0f8401782ab05e30bc451348af855a0f823ecc13506663742124c0b50d1209221f0c3e1086711542ab91c30baa173c15886b087c300bc14382b307c206744dc895f14da22bc55a43e18baa173c2e38015003e17643ec89950f4626ac4d980b913ea111c1f08349132210cc0a183331ead1f66159802f050e1f64485891712b105262bb8148922f166c2e785c7001a194c05c8349091a14c42d8877524321d1c46e490b929e1e8c49747d98baa173c2e385d9018e111c3ec8015003e283c3d18a5d14ce02e44fa834913d2050c480c333026a3d5a3ecc19d0722234c3ef884d0fb2031c0b785cf0bb2166c4578983042a22ac6d4869f0f361e541cd875912022824282c5250a0924061c0877903c627f2457c59b0722234c3f187c7018e06a40d3865301720d24106807b115e03e423789010d3e36a410a896f0a621412480c0b90b3617542e381a70dd21e6c3ca869b253a1d74282474382e61152124c1ab034e09221f2cde707ca287218dc1bd210900f6107803d04110c6618d831906dd0b9617281a285870b0c8b143258e860b14192464d8c9a3b3247ec08f086a1862478c2a3227d052629589c4800f002c003814891cb40240a78ed485ab0dc416a48e38a2a2682116c56f04592386146809e84db15dc13641858a3e0612221c39308851d6e19e8e768beb17d43ad436986ca0da241bca4f160510e621c897083970e340e542ff871a0bfa0f1c83703c50c361cc830c86a305cc6fb41e586a20792463c1751ac51ebe0d688c685ab0e1c16a436b873a) (q (ReplayFast.packedGroup 6 0xeee4588a5e8007000c1dd882911ae000c45b88f3156e16242f6859d1452241c53f856312b616443d28aab109229248da86730cfe174c3ca8a690d3e13ea483c8d911ad23e621989b514d211dc4a948d98b0617b446c91b50c1619cc05c86a71b1123ce4148003151d22de54783bb12b616443bc856702de1d0c3ef84cd23a227fa1ddc4bf1541000e46b8829097e000c1dd873b116e2a147968a1e916f1de42b388b707660ec452c858f08f21694442882302de252245bc5670ef20ecc1d783b10b3a3cb43cf8a23231e169c50889970d3e24c42c780d102de3f94236473b952a3cb451743bb87762a54434873b156121a62ce84bf154e0ebc1d8918f0b4e29bc4dd89410d3e25842c780d108da45dc0c9473b897e1e9455347398f422a6a2ddc16f0b3a12fc1d783b1231e169c52f89ad0d3e165c068874310b211b22dbc58f09f711c442b43bb8f460ddc25f8a85009e16744ea8951071605c4266918f13ee26b452f832f051e2ee20c4c3af0762040e2c78464800713ec25f810300062a1451e8e3b0b6d000e30591b523aa1624854817300061674022896703120d7c25091988207475427d84bf0e7621a40818563123e2a1439c8a1e8207475439d860b0e0a12fc1d683b3096a218c8af81030b4e3cb42dd869f143e163c4b541038c161c141d983ad23aa1cec25a8103110e12fc5428483077521a627d886915124bfc51e4869a3aa182c8da858900063cb40228e3b14451cee51d8a73142e1ce62ce86f28b773cb450843bb8776252227dc589097e0eb41d983b1083623cc8da860b23aa19a43829155123e000c5428a7309f62a222dbc7a5151113ee25a847d25c621a2001c70b0bf616ec1d680030b6e0ebc3a385a70baa05ac884910721921ce41eb88b721e213ec17d873a91e7106c25f83ad07660ec48da91d90c1606b4334891f0e0a23e425a886910a210ac47988df150923e646f8a7291e711c452c88df8d4e169a46bc829097e241448188f912de23b43d187a51226241c2ce918f11be235c71d88f312e311c44a9496f9052240c796890c92d70ebc1d8847708c925a61d783b10b1e119a4b2c7a3126124be25f85670ae228fa48fc4bf123e29dc2b58a3e923f158c2b28a3a91b328a43d28aaa90af0ebc1d888d908c9212671d8aaa905320a448f8849026e215a424c91f1052212442bc943125e25842b3885690e712fc0ce41e583ca0c12424c3af0766163427588730fce05bc0c8884706b621242b085650ace259447f891323aa24324b2c18f12ca0324529496583220e440c780c914de182c3c687210e2227ac51a899f086619e42eb495f88ee284248fc4bf123e25424acc6ab2415247e25f85950ffe21cc3f386d10192297a022c589008a0d7c0248089079a17f494b48cda5fe05c2414c829119a20a446b48cd919a25842b684bf12a2215e3cf8955097e25442c683b3075e24f423c88570b4a247c442830710da1cd42744857875e0ec423c80cb0b4a215c23348cd919a158c2c683ad0766182c38284b50206221c2d2893d08ee11c44aa92ff126d233625f8950905312fc1d983b102de165409b87ff119a21cc3dc87e703220d6c41485630ad62a9c51f8e3b02e100761d683b30762007248bc3b3075e245a00ec56b085a007425b4957a2ee11924a9c39110c10efe06383be90ff0ecc1d783b1128e03242cb835b10fd22561d683b3076205b40518894929f19e40434945841a0ea410540599eda15d402c484987660ebc42448b5916a29cc47389449297165409b89009163032423a88b0928f03244584945916a240a4a0c3890716247a49dc0cb20f5245e3a18f708997245c46b44c18996130421c835e92732a5445a8960926b377425b48b58b2a1ffc8de8e9e90e30dd419a90b90d75218606888b0906704ec43044bf90e21234243846f106612fc49b893d12aa22d43d08960916b12fc41988b511ae0eb41d783b1236a16d4334839d123e032c350846910b22134215856b128624be8ea895a92530e7c10049238e0a28da48ec57b0b61245e4a188e7875a0ecc2b7811125c240a2438c8e70a6221c2473c8e7123a20cc25f8937122e22d248ec5791e01239e25f859b0b6215f446b4871897e256a424c74310de13aa419c4bf109224c425f88330b3612fc1d683b111ce15d443885b10af224dc0518f750fae2144216891788ea24f2438c4bf0706144c295894310e2244684a87f090e315d41d683b310e1239e05b84bf12c1212625f8931127a121c25f8937238e1a7c1cb846f097e0eb41d783b1109215cc051842d1096457c23285931292469c4ad4849897e20ce0ca88d6897f21244738833016e284425f890b132d20ce424883321d5239e424883321d611bc24388e70192031c4cf890b873a16d2473c38b075a0ec44588a35116a23e48da882d0cd227ac09a818d0fbe2134215856b14a6476453448b5875a0ec471c857320fd22c61d783b10b2e45e40c948959df610b2424c8b5091a121c2378849116228d452285970f42225450548b1916a1234243846f10920eb41d885711162165c2ca8a5914c6230c335838f026a10ac42587e5031a031c4cf839d234e29a2458c5710ef205bc1d983b1116215241c587e7087e474446988c2916b212441988b511ce15dc78048e78ef205bc1d983b11216239c53989030ada14743e888230b2e) (ReplayFast.packedGroup 6 0x111400180150ad205b41d983af0762288c7968a890b1a09a439a813b086213cc558886f23aa1f4c4078a7b06aa1fc2192c0150b1a0ecc1d788ec84d300542228a231e5a2a242c68203075e0ec42e689550d3e213c4238a630b46255a101c445000600542b4816d07660ec423687790efa0e0c39c8749038e133491e923f0aaa162c34f88230a921d0c3e887e710b221bc0c08099064a09a4511895514c6140c0c48471136211bc5228fe91c56080c8a34269838e162c2aa85530e9248fc91e84cd07361a9c3528268864b00541a08a1b126214643ff4269800600542b4838307620ecc3bc816d10461f440c0874310de22fc442886304d21fd438287851026017c387832510d729cc0bf89d2902719a43828099000600542b483ad0766191c30087750896144c2d284b5084e28ea192c3b3075e0c9409684eb0ca6144c3ba47f58ede191c409805e84d3136c3b7864704d2017a39cc003088a11b41c18779002a15a40b683b30762279479689f313d6163441187430fa221640c080990e721fd42d18969019224aa3fac003002a15a41d883b302da3cb44f9858d1046221448b85a50e6a11bc238880b13ce15548eb4739800600542b483b107661de40b6858d104622144f7851508f21692236c01508da279450289fb1e5a475426589f313de270428a84be88db0ebc1d88749038e48f491f858b0d3e1ce43fa8ab114de0c1c4dd850301a211b23fac749247e133400a800307661fd44348a8913b21e2c8ea870514f6145451b48698e92071c2a987b3247e48f435386a50356460402f47b3858a370239cc93112c225543c686db23c1111600a87a50f4611121ddd1a7073a1d1c00180150ad2132c71d8739097e05fc28987d510ce194492e83ba8e7300544e58925131e271c238886089f729cc25f89d2899742a41f187190a9a152c33f8673144a08a41b187030f2a1a9c0d544bf802a000c0bf81150faa219c27d4445888a12fc265801523aa2a5428c893889970054001817911b222d426544bf802a469c1ce84bf23aa29ec4a189a51c76294c4b88a3a897f21a45584445802a000c28d88e680b3000c0b683b30762016200ac4bf0e7229dc00a8a850a2e12fc02784bf088a27dc39c8a77002a2a1400189d51c1a2542222c4bf15421114553873914ee000c1d987f51cae248c4ea45358b021e2a239c3bb10d61f6c0bf40158a6a167425f8799072e0e7450f89ad0f6612fc4a88445154e1e2c2c28a3f0f12000c25f8445154e19a400a897b25d22a6c52f847312a51ece25f873914ee000c29a859d0f320e5c50f84cd13ee111455387050506275438c8aa08e7312fc2228aa723aa2a822e2c421054e157c2ddc65d0f1914d625f8747154112f63528666888b12fc4a88a5f097e111450f838b000615d43bc816d07660ec42cb880f12021f7c28189ad15420e7409684bf234e2a1409e89f70e920fea222c0030aea1df43bc816d097e0ecc1d783b115423cb454289510b2a208c413880f0fa21eec3ef8a5f07a6211c281809913ee26b40e38749068248f491f8fe9060e155434f897b08ca1a442378a3f088a489c2244431800615d43bc816d07660ebc1d888b88777000c1d683b3022a12f2001c4bf11ae2a8425f88d700060eec53b84310a2e2a12218c8d7097e10c45538951077629dc2b68779097e3cb42dd8739143d10c646b84bf120a233425f88d712a205bc1dd8a77120a0eb41d983af076228fc48f80450a6a2a142ca860b236a10c438587150fca208c73385d5247a211c4fb45358776247c46b84bf147e254453b8905236a10c48af91a70b8a169c1ce8a5f11be1a7c4d685971536034467a4431a36a19a43058705075a0ecc1d8884b10c610c425e809902160d7a1ddc4bf11ae254446b84bf14be235c25f88f3154e14d446b84bf077624142c188c30f66062a461c4bf128e254c46189ac8f670eec25f88d7120a000c289846f08f62a6c32883c70f661034475840289fb0cd41c584fc8777235c25f890503060eea29ac16f097e28fc497847510fd11b68bb846c8777235c25f8535143e25441dd8a5f11fe468c4d648ff8192165c1d783b10a06254c3f1846f0f7611b48eb869f0aaa470a1ddc4bf147e23fc4d68391077523fe25f8a3f0776230e25f838f13ee1d2418381708a6b12fc46b85350716254229ac4bf11ae254446b84bf11e62a9c39c84bf11ae241408f89d5066a23cc553837d11fe14d448189ad11861f944178aac91873a7c8e885031185240e25f918f0d560c1c2ce923d0e6a2a146d789f68437087410d907691ff1de425f8951097e16ec4a58a8491e712fc46b91d9120923b609e8847237a13ca46bc8d70006144c28d851911fe243448184991e5a37ec47688f30f46244a479c5810e2e42a40f848d98a36146453948d78006235c46c88f3120d25be2d391b50c4e17124b3ca590a2a294a2e2c5a7088e06b432d85c492cb174c2ec8a75073a189c35848f3897e259445888f3033925962c485ed10e5250605580b10045241e5408515120e2ada46cc8d7000623648ec8519120f2a5439d88690f4a2ac246cc00311ae146455b88d9151d23ce28d85191e5a29ca46bc00311ae14644ad89491e5a259246bc5670b4605bc25f887f033a29a428c8f2d14b122de281899691632a3c28a8a7e9053252428a894289f70eb41d98563096d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c84591816b09f22c320b5c59b038e2c048e3869f15922c542cb80c902d6374a2dcc2ad0de116de24689bc8b4712d40cb4549871e04d427dc111255d13e62bc848709d314c478044d5a2360f4a25ac1cb032a12d2269c0c70192317225ac1cb096a134c6d085311a3d134e25a81cb11ee340c2b884b50d662e0c0b781cb0afa05cc3bc8c4b018e123406c8d0f0a06165c386847508221f7c3f18bf1101e1eec156849123a6119c7c8869f053a0994376859b1f0619dc178855f25b6487225acb83039615f40b98d1d096a347c2cd839d256a27d46878feb0d3e051c6618597019211ec39f813523a21f8c3dd846b19ea103c681855f090e3c047ae852d236e129225fc4030c56237225acd1d170615f4625859b1a3e11cc681848712e911ce0688d0e88db031c07b87c30f8a1f9442690831c1d11961c38c3a88ab02d4728444581320ef421642639cb2098a218c28f071208543f584f881a70a84069442b908a3dd45fc43bb868a43ca1d9cd930f1d0ec615886f08397072c0ce43af852a495a0e5c1cb075e05c40278caf17620aa48c783070b161cd4081916b19d90ebe0e58171039631b406c82b103962ec46ad8503018e36040278caf06fa1de4879832d22d62ec41c8816f19da051c468843083970ebc0e583b1054a11121d8c2a50761072e1d783b30776111414383a905561e7c215816f0ef231bc6088ab9018e0e441c082150fc62014131869f0b9a48f492080d919de04d40e58f56888b48c4215c79f1b050eee3cf8bb287672edc6398d851b0e4b9c60a88e11ac10ebe1d783b3055243cc18387350b2248c48b5834519e2040c65943b385520eca1d7c3af07760ac4215816f0ef22ae40638391246243cc06c832d22d60d140a38cf1196604d41be8431856e080c7aa442ba46231c21ddc2b1076748c45da43af976e31cc06c8d6108f20ebc60a82af076348c46c343af95721f8c3e380c7051602ec3f780f91a8a026403d82b1091208c21d6c13519e101ce37391b480430084039844286ab46d40d686db064b1d1413242038fbe1f843e0881f24b503462cb86a101a2140c0b5d17719e9040e4d491d081a70d1c3ee405984320e7435582a3060e450c04586ff0c5a09bc478401d8b9e175428340158b021e32001c1030d3e21cc02c801d02d6000c00a8569072e034c55588490d4e1a9452485110bb229a445885b681a721cc1cb810300b200740b5801512b6164447c85cb0ba214442ec8a7f11622a3c069884f0f1627fc1f0923e82070074439816b02060e5c2e685d90bae1cd44ad8a8f064a27fa081c05910e605ac00a80030206470c2e6854b0b3a22043c684550cd219e41018a4914d226644c24203802a000c5228a630f5a25fa081c66700b3005421883bb0b1e21cc0b580030ad205b402c86a5238617342ce87350206080c3bc8a8f122e168c43f420382d62ada081c16b12b501661dd801508f200541dd858f003a21cc0b580030ad205b41d983af07620e5c2ec8ab70ef2209c2a48a8f0f761f9c232895b0d3e211c2eb89fe803b005400e85a30b8216fc0b580030ad20eb41d880590a2229fc06987890cd21a34345898508562922069c003002a15a438281a708e6276a02cc015003a168c2d085130b8216fc439816b000615a40b683b3075e0ec455b83bb0ef20164413810b0f76119434f91c30b9a154c2a5859d1162134c06984d4803b05ac00180150ad205b41d983b106aa00741dd858f156e1de494f401d803a0d542e085bf10e6000c00a85690cfe080c288878d0e0a069c2a581032386294c34f858f10ad040e00a8873000615a41d683b3075e0ec425a886322be12fc8e189cb0d3e040a00ec5c10b7e05ac218851114fe00743c481a7097e276a00ec5c1086216fc288816b14fe0d54001868d0d16261452480a702220072218c16b002a2adc3cf8aaa86ab0d541ddc16b14d10d5623c801484d3192437842038cfe1e2205cc58101721e1a0c4c71f1b7905ae222818902d63cb48d38269070a0e741dd899710c228420b5c01503121e7c222800310e60e5c0b5873b23aa29cc10184fb21520f8c1a387191b66152c2c2822b0bfe28f493b82f308fa25e408580a70039080e00a816b1292000c2b4816d0b4621fc52c416b888a062400a879f000615a40b6816b0b46080c8ea882910fe259a101c003002a15a40b6896110fe29ba0b5c01502d611f423b8a6f23aa28d45298585097e42a44e5416b90e6080c00180150ad20ecc1d783550b4a1cd444285cd1016457c436869f0aa6152c4b584eb08da29bc09689eb0f661e343c5834102d60c9a215d2d908550eee4af801486ab000c00a856907660ebc44984e88407080c00a42699e5a24c20c4c445002a0624101c58d0b2224c47968948831309a41018445086206241ad8779088a1374796873b23aa0eec50b4189888a080c13484310ef21ea446788a9002a11b41aa818912c247542658829128612fc492435580060d5454a87df23aa132c3e9886a831300542dc884f108e0c942d187e312a61eec309818888db005452c893d14de213c8ea89668863000c00a856902da0ecc1d885490fce11b4328843088db3cb48d3893114220e7445b4431800605b400a85690e8621641d883b30a921f9c41187d106aa211c49e8479112a47d40c4893712321a7c6ff43559292374c52c42698406) (ReplayFast.packedGroup 6 0xd7c608810b0b8e14c42538641066a33bc20483a30e960c741fd85b684c7034c0ce847308da0a6c4fa826319a20e1c3f74263833a034c239846d085615ec3f389f5240a1fac23289f50fd60a6c13183a3105e20c43f287d31c720d5a232c29b06b20e1c5808be51c72380c11a442b853627d423287ef13ea0a6c90284650fd6098c1d1882f10621f943e9842b1c722b22236c0d3033a242c069819d23b2182c3828473240a0a6c0f2c46d013a166c4fa826303ca0dc41d1882f10621f9440a842b174e2dcc08984a683cb098c6158b6103ca3202131c333066a32020f2c389026a0794131818c8fdf48146498b0d10e215bc69c8717213511a6236882d176a31c40638cf108d2168c0f282638fc61f9439a8805105e098c3ca4473833a034c4858c4b1a3a340c2398b828ccf1aac333918f0a960c1c3a2873f0fde06ac8c048138b1e104449d47ffa4ee08a23fac69f0bad1fbe11492b6815f02bc01147eb86ea0dc457b47dd8fce0e740b98e550fba182c8da870b0e2a49542198897247a02fc164929906bd1f76305918b088e1c2c3ee47e7a4ee171c6ca87dd88661d1495b47d991c2343a3dfc47b1ab51ed639f84328f67044c0b34235814a19bc11a47ad8d4248ca3c7c6fd020a12923a1c58f019616e63508cf4875f0ebc2dc473b8c9a08a2387c84d115516e65e6828f17e116de2db8c4b053631ba2dbc28f0526347229fca8b242500e601c9216895312a4659446587121192269cb9d1572317225acb9115723142254c7091ae1122e2c8858f1739112639a85cc813b134c04e435398e2304c5da80bb1a85093e3cf817082fb10dc3df824e81a7034c0be81cb09f2361a0bec0d3039605f4690835305360a3c6c288f718e50d4e069817d1a4235140e58bb707160d4c639859b256a358434f80c90b2e23a21a9c0d3176e05f46908d450396031c1c58353073633cc199813507eb07940c687350fc61f941328805105e098e34f826286a7166c063879b0d3e243c6b041e587160ccc09a818d0fc61f843f28805103e20bc0f2417d81a635140e58353176e112459280a30ae605f463991c711ee1a7c6c28d610d9203242cb926a82fb0a1c1c880c7051630548b58cf3026a06343ef87d302fa1aec0858cb5068a06e4254435381a635140e58bb706a631cc1ca83f4889306540e543f5a38e065434f83f516490d4e1cb819506a62c921fac0a306a631cc47b8d851ac203242db834f1c9d0d4e0518353216a35821a9c0c70f861f1473a87d306a60c2217fc0a309a90b3e19a8cb281a70bfc06981cb059e23dc22443579592234c58a42cf85fe034c0e5859b11ee1e8495a8d411aba2ecc34f80c90b2e104423a838b059d0bfe06981cb06ae0fd4245828f0b3613e45da8c131abe031c10a914505fe1a7c00b8cf087eb0d5c06981cb07ea12d2245c4f918e10fd6344848b073e36840cb80b507a20fd42dc44b586ae034c0e5844989f211221abc1cb01a612d41ab400380061ed225ac4b50a7e350c6388d5f0e1a304a376d173115514fe25a80d918e2350c1478bb51abe031c23a853e8b470ccc678453f855a12347c844b5873e467c1d8c48d09d10d5e06981cb08920ec41ab446d87160e245a744498f42360a1d8c7a106ee35046378e3907120a3c3e98831074627d41998cee86af1e841bb8bb318de0e44063828f13ea1f6441b416b814611b2069c1cb096a168c1ab88f701a6072c1ab816b0a7e13e4245859b238e29f435386a502922ed422487d10fca10ac3a883e1035219241d8453f89161a2415786f10c921bb427c8a7d1b421a941f083f5247602641e987d10fca10ac5da4449908a147460343578396034c2bc816b089213e42cd84870b6214ac5da83571aba35bc28e87d10fca374c67782a522d50d5e2ba8d5f1ae2032423d851d086e1f4460987e51fd20a846e988d3065a33c41ab89b7213232ca224c0d302d6072c27c8579238e29f4312805d258219842438449176a02641e987d10fca31c42818d5e88d331c429f8cf081a705ac0e580d311ee11a46288b910e1e0f4c3e887e50a0634ba387c57501422fe415790f31a5e140c3ef87d30d760d1464944699eea1f5c42887c70fa2457c3f280a30aea471c34f846904ee10aa2dbc59711f511a65a78b9d019611d420880f508d210b403d83cf077a16da29fc38f111d10ae26987390b2e317466e839110f5034e0b583830aea072c0698d43238e3dd4051869f0fae2144387866b1146357a069c42b02d615d40e5853f1a822e442cd8a7d038e1cd46688d2f071e04d423d80c90e9a10dc069453f9eea1f5c42887d10fca028c1c185750b36471c0e3869f0a7e1c3e3878bb28a7f19ac39d88a30a7e2e748e88cdc885705ac2158d430e86360a3b4c28722d51d0e7ba87d710a2028c2ba84810e7631c45da853f0ed110ae0b581cb0aea0e5c2cd8a7d038e1cd43a18c51172233441c880c7026a06343a687df19261f4c70882ab08551d0e2cd81c70aea3dd405187d10fae1f943e388510f1e2d3c5d982930e851e3e39c853f0b2e1cec6ae4743969e42d45ce473b8cd63a2239cce0f23a230ea069cbf901a6324a387cd5d0ba3165c06488fa82d7072c2e8816a8dff15b43848db48ba3174427c8b228ba32c342e88ac88cef085414582348c270abc87945d1a38e23dc34f8aed09a6243c58a416b8396)) (q (ReplayFast.packedGroup 6 0x5840af8ea28fbb16fc3fb47739ee649c43b947d9819231923dfc175230907ae1a581ea8f6f032c5cd474b8b22242455c47399e5a0c4a394c15d1ff603947a5472585560c4a0adc18302b5091e8078ed9029e4182121c2470bfe090a257d19d095d1bee916836e8dcf474461b46a98196031c5d14115985e31a408a8af08ca70ab46cd4643856e043c6c5447189b611c2320c6410f4a1e8c6c746419a4e1e7c69546358c8218d45bf46418192032c5a345bb8b3a463a291c5d314e911c6291874713b9119e2c7841108e2119a153c5bb054d18d60638c46882b010c90b40ad882a02b4011461d843a091a304c2190f6d17c63a785c10592389c2e945c18b7e170c2e082c923cd134e06380c918b5085e09a821687d7134c1f58cc886a70d4c5d645e985360a3c5a945df80ba1e6a2e3c7990f363fc493c45b785360a3c63d44d387d6134a2d1c7a31a9d15ae2c88b8c89fb31940648b5689a70cd464344c1991e34ac3848d1a896b153445d44af8d1e19f402f4415882a008a253c219053e090a239c48308f211fc699446d8eda0b9c3ba4469a33200ec20444158c6a10520ddc219053e06ea232c019094241da057c483192d02a605480ae887b1a1c47843bb8a36355a151c2190546090a1abc5630aca2e3a1a9c70916cd0b965e1879f177d098e31a836e81ff167c017c199001b00bc14380d3001a04c42c4878d0c16423c71d817322d603fc73c826325320b941dd42638262003406980ff072a00bc143916b0b12182c847817306be246c13140ff81a604c400680ff0b12423c71d819506a503fe00680d3005e0a1c0988e550b121e341ab835f034603fa1abc00d01a600bc14381310c161624847891b01ff468c07f4263817e0dbc10f8262805f034c098800d0c1616243c6802f06ae39e417282a91c76423c94c817322d60eee170808d04c704c40698e790b121e34339860b060e098c1b5c621010d0d5e09880d3001a38ec2c4908f005e4a643c6860b02e620ac158916b05c2447a1a9c3531afd0b861d283451ef109d61f08306805f034c1af8131001a182c01782a9072a1624847891b0f1a05cc8b580bf06de087c0988e790caa098e15483070d561ec43778729224225120dbc229013b1a9c2e6402f81a604c4006835f005e45ac0ca860b0b12423c48d80ff028e034c71d809d01b23d541a988d081ff45ac1a58653124e39c41048e6d0eea0ff4377402f82620ac4006c131032a06dc0698131032a098c13a85890f1a0eec8b5817101fe0d7c04c8397001a162c47a8357176a357c064836b005e0b846788dd30fc61f943dd88850b4a14e4235869f0d7e173465883c18e6a040a1b5c0c9028e1ce406c87e31e963d743e3814f01e900be30585fb0b1205cc33d85e9047200bc02f4357976a357c541838f19e10b862f08299255109d613192310261098e09882a501a603fc1af85890f1a08fc334819502e20e9c1d48287013206dc04e80d901ee1f0c3e287e5109a134c37284b508ca02c421e8f4b06ae3e843048e550c86098c7dc84af000103fe09883c1072a060c0ca80d30b121e2c3c685fb08560b3c48d80ff0cf20a9413a87110a2210cc2e685d706d6188413f820b0102087c08c427581a61624098878b21e60b9c16780ff123610ac8d4878d0bf60e540b981e523ee1cbc4a7802f256e09d41398e730076049c009820522ce357c5da80c91f263ddc77b8fc11f0a3ecc367861d116503fe069858902621e2c1ca878d0bf605cc34b86ad255a173417080ff1ee60c3e1878c66859f16241ca817304323fa41b7802f01fe0b3a215c5890fb90f060988397078210ac069835d06af0d5c6c144658f1a253c96087968857034c2c481730262475472a878d088e462c1ae860b0cf20ebc093800901f6088c1b78f73068209248a943c181b202740988195036e034c2c4848f0f160f040b891a91f6e17846a18bb518e203446af43c18c161c542c4878d1caa05cc97392550d2e4b0432f85cd247a1bea1d7c01901fe3c72167c17310f90a0e155919084c746bc0d1929683cb41d46bf41b78bbe1efc6be413181a6098c71d819701a60674131909711ee0ebc04e80d9105a166c0db8283236a19cc305817302620b3c1a68f8f0db61b9c3ca90eb05a613048fb413181a6067413188f7013a0364416859b036e0a0c8da86730c161c940d380450d4e1e54315862d0c4206742d1848d0dde101c0fa81ff000a3e7c7ce8f811f4a3e8401b85f1026106de14180d3033a098c84b81ad03ca0a1c1d786a9036d07960f280d28507034c0ce8263212e340c5f880a51a1e2e0c141890b075d0a0e064859708ea27341c285b484c70f04069819d04c60a0c5d98d5d1b0648141ae8cb109fa30421e0c3c10506098c0ce80d306ba13e4591829b1abe2ed49398c1287f7028472743c185060a6c0698263033a242c1ae81e506af357c5da8c1311c231c20f2c60b0e0a242c90291d903c90a0e0698d1d04c60674485835d1706312c3ec8bf084c7098c6c180d308e60a6c131819d0b36242c234426388e6034c0ce920504c635046ae8cb106ae2c840518e390ae61f5c42888a30cd20f0474287051ade0a0c4fa8cee86af481465883711a8211d4208857b0c1647648da87051ade01145d986690ad60e2c469859701921f7c3f187e5102a21343dd882f1146119c04c80a5079e) (ReplayFast.packedGroup 6 0x167c1b0802f0a32163447386f501b21acc2b2847f17462d542d28725019622148af881b140e119c34f85cd056209dc39a90f3028e2de41968f55053a0432473c59f06c200bc1cb92ed11cd1b9e28c858d0b4a22143f286e691cf14642c6856508fe169444287e511cd143e2cf8361005e0e5c97682770109132e287818a87c7136c1f140518996014220ec13b026e2daa1f1c52f0ed90cf6433816d0839026e38c83e3067a19fc3398249013523fe297832289371c7c24d4275897a09d433f878c85230a4457048f985322fd2479c05d0d6218a422148f182764182476c493189123ae725819891d3449463246e791424494373405980b21822473c8a111af1b440648c6291870d3c18447238c161c8c8da8173096226dc32f88c30db6175a45acd3b1af106de8da85890f1617ec0db81ac89b346a41af43b38c4a0eca222c5830316111426c48b18372129a454cb4311262d3244acb711127044c43f48659952475465d44c58a3246ca1b0c4c511520d848d688648ad7163c2b548658b3a463c4328d088d471a8c68544c59e5a22c44548b97116a22542c891d10fbe1f4c26288d71125131603084c5162247745ff48d78f3e22646a845818b02496400a48b18b760d823d9c3310f65127e24f8dc091530d842cf88a90b3a0e748d685bb1e2a1e6417286ad0d5e0b4c0cc48a980c20d842cf859d073a46b42dd8f150f321ab435788b103420b4c45448b186c216ec2cf859d073a1e6439a91ad099a235c45888d9868a319a46bc899033123361998b78918716248da9255034d22a646188a9177d230e3d28d1517ea266458348a98b22133445487d10fca474467c48a9964e1a4460e486f967e2e8c33786e49003164445446ed826a0e3c400436186260d847968c570dda204c18946ed86261334796836100c22d544378c7f18c61bb45e948bb948e34da1b0c31300c23cb42ce91c30d3e0d845ff828b042a34d46d48b96902717b42c4845286c30c4c2ce91c30d3e3cb4030881306c122e63378b2890270a2c05d821508fe16748e1869f099a3cb45bc838d10262e8a1b0cc0506c22cfa392c47f0b1e1c9245bcd51116b1e7c6a648b398421e7c60e48b18b2222c465f810319f922c62c8879f19f2040c65d43618b220d82454c51b140122662c485ec898b15842f684c49127224c2c48d4e912b133466b48938bda353a448c0a52511223e28d8c6890df164443747f787061fda332c3830cc907360e68f9104ae3e0a321c643083119961be8abe8c9719ac3378b4085870b0c28346438cca0dba2d1c7a50b450b3e167835e846b0a6411a41c186920702256c4ad0c950eee15683ba8c830dec321442b8cce10aa0dbc5c9036d0e4e1c99202834319040d0424f8d66093a07fc06101fd0f5610c83d491070cbc96941e386e6078a43fc519257d21f61bf8ab290e315a42d248658f4a3532427c38907162d52238c4710b4d200608792ae834f069c3c5447191be1a9423847398f4a31ea392c5a511221bee052828b21691a8e3cf8d068cfb1c8c3c4464b8c96313414c8bc48c970a4c1458bf28be30e1c1c48c42898f2a7438e805e895b0a6c147829517a1010e0e1804700860d7a046c127011a0d7a16cc6fb25e90a8e01284c72561098e938826280ef02a40c1916280c301dc2dd8060850b12b410c81e103a60a8c84280a9241209ba030c061062601dc15082190b3e20e40cc889904cf19f413340618b3e123c18980770542018416c8395043246dc1b78fe9068a0a848b5839524e20a1216cc2a100c245ac10c83951fd20d1437d91c5132607b4118859d05b20d448f945d38d4a099a2e3cf9301ce3b2a2d0c479090635a203bc59f03320c4c1cb80771b4a05cc18982ab077645ac1d583450b3a171a1ddc6891b310b663cc85f10f3501de18980772295076e3548c6301922d5203bc0d900ed061e325805e80ef1c94189916b00ee187c6f087250626167c0ed818685a30b641d541db872e1a9432585d8830f0184358839703b608741d5887f05b2061a03bc725062645ac03b4267872e176203bc59f00ee06620c3c061091e16741cb8799046247cc2f840778e4a0184189807703b616741cb90f30f321a9c35281f90e9e09bc12581870102119405441db872e0eac0ed81f910f901de189859f0e4a21fc725869f0e7216741cb90f30f321a9c35283450e9e174c13781bd0de2213c105824b048a11bc03b81c5110602641a881830426126427a8ffd08120ef41dd90a705a2163c2d28885110e1f94400884d10ca21c45a48b6d01960e3413342d18d3a16840728f771f8e3d341688ca28b431a8c7548ca5022635621ddc3bb0b424344064888f0a3634f2447d1d32452219243fc061091e16741cb82310756076c1a88345245a389a43ec21d1b9921ce1c9919c90e3164455c91d1186921be8e88c4083b7017414240b398fe1e7c63d40ad843202cc10c883903a610cc90480ac806b0a844c981db006910561508219082901860128061098f19a4263486b8a9649b230ed2c10c39218e7d080e11e4d21860728fbc90af438476d80e51f71187630e86b08587486c284413f827e0b0a427c20b25aa45c2424c1bd041510564c0841504891f6606387d890633b6479880eb21bd20a6201803f0815209e3cf8c58807f00fc95047f786fa2be23f7c06f00ca083a3f5cdf31fde))) (q (q (ReplayFast.packedGroup 6 0x16142f68199001a31a463188d70ac6047608e83a08e630d1488f47258ace158c635468b8d161ce46274297959e0a5c577468b811a38ec3458c4e8e471464638472195e247d45e9471b90b647d2146c28d0f591c663cf8cbe85931c0416440af88fe02ba389c0a301422f5a33ac4830ce91c1e149828b17b900f6104803d063d04ae09587f08df711e4065846a8dcf0e343724269891209a21c9c8f30cc60e4a372c28b042a163c0658479246641ec403853910ba0e82351c45d11c51a5e8d887748d2311e40658a9107411a2e3d18c7e85231e84593428985120a4233ec48308f2318233ac4791941176e3e386fa8bab085443e45bf8e3e047c48a42518e32182c229420382de04d4101818d04aa094440e45a3918a451a22dc38b08b50da61b4827e8b174b042df91468b0304f438388788ad7368c95045519efa3714398401ba14e006c7e981571d451086312805e853b15442ab829d0841001e00387328a6b37d40f2450f860e1aac043862d0501143685f85d6844312640f840b9817214d433c868b0e2210cc2eb40b9844214d405c87210d5e175a276d0c1246511f635686af0a210cae33c868b07c109ce1b782730655119e417854124a10a762e787988087162485e8042810f12f4183918f0a96021a0d3c4bd034e48fc3aa829c88c7143425a85d50f1910f61ce87e70a964ad43cc86ad0ffd107e24c8580802b005433d851087db164c8ca41eba2b2426c38581ab0c7a19cc33f920506960ac478c85db0c5a365c2d781ea830f0e6c0a5879b05e21d443aa86a5030e1bc21dac3e102950c9638981aa861b104406584750b2641ea170c6a706490abe10c82af1c96423c343843d25d239e42a8841523e60c3417043738ba6452a1a7c8530745029e2b9866f014e1a4483c90ac82d715cc0b5433d82e618220dbc74704c90276046821106c222dc1b981b7069e051c8d1809d026a0cf42cf848f08e603640638f5c836f08440468373116e02741b0923d0ad61a7c06984730a3204dc0db91a3067906de1c889870a72159c45d409d972a1e7c5cc408d862600be229821106c2167c01783b511d606dc04682750a320fb429b8563172e12f420f838f08be34f439a809d0a21107e25e8ccd199e032428891c10d4e11221f6c2750ad62e5c28c83ed071e42ec4c343ed8a323334892847912110236391808c876b08442cf8361005e09dc13a8519072e4bb485d8cd7172e0e3c4c385671aa10dce2d186a2869f33543cf8cd8821b0cc4086433d904e3152086c10d0d7509d609d813716d9069e25e81a7045b16fc11640c186721d248f0923d0182198c479408d8b1209d4046429d8ea20f840d5867c85070a0c57a811316150a0e0878111192108b635385d6825704ac3e842178666085a111c33506e20e8a108d2ab0069059e1b9838907d90146028822d084a107c49a412b90da397a028c7d1067a1f5201ac05108a604ac1898361001a1464239859f091e162433a858b236a182c2fd87050aca1694442888722be213401a821104461a5c32d85cd050639548ea8167085649043ae88a911e20a72141cb3f014a21ba111c00d0a3215942c486750b161694443884d110a457c1cb828304450a763a18b6e844746d43348ba30dca1d0c04c82cf16a9084600685190aca162433a858b0b4a221c42691b50cd2182c2cf8ba111460264052835f167a4b9c16791a90fe603647db403586c2003428c85650b1219d42c584730b4a22243e68887109a221443687e5236a182c2fd8669026e1b4401a86970cb6173439a84ed0a8610bc04c835f0216037c0b24035801a14642c486750b16169444287e50da2030c09b898707220e5c8da860b0bf600d414188d6806b05cc01a8609238a24cc3d7412b80a2114c189856506c20844172812b0b1a1464111847d0f3e1694443884d25ce192c5a08ba5014a1b92111c361042204ac1728bc108fe4b9c59e85190b1a15942d28887109a22ac5d042118aca0d842c8821108fa1e7c0068519026e16944c38885110e0d641a78391071e1f943fd86d104460a748d1823507690a7611a88b28447088c8928ce484471b44061803511d1084623f8361001a14642c885650b4a22143f286d10422468c3f942118e361b420b3c1c71cae48f42a58715258a1e32095cbb30f3e2eda086c10f042101462cf819d072e0d842cf8453021a392c25e85890c1606dc02886ab060e0aa404386210c5618b413f8281043e49ec90f80d506be019404491a9081101462298589097a392c2cf8361005e146406c812b02ce014439181a7028e088c353813b0b9a41ac7af862b0c5a417c81a84632055059e09584530c1646d472581730b3e0d8401785190b1a15940468223027611fc2d288890f9a0ac4879832d02ce042c1af929910560b82111c565168a2cc43928b6e8257114c725859f06c200bc2b282230e4604aa111c565011a04ae23f86e6811b46d433f84bd1c9605cc1cb85d70d4e231c28881ab10e6088c004808c821b114c0b9859f06c200bc28c858d072e143c086918f0d560c1c02c854b0e6a04ac9768e79065a0aa42b2847f0b4a2214444881b0f9a059c085818b18f2484c13b82811b3e2de2095c4531cf205cc02c859f06c200bc1cb92ed05520c1c35585190b1a15941b0847f0b4a22143f286d10186229c1408a41110207bc095410d8a1e) (ReplayFast.packedGroup 6 0x16441cb88b309ee158c22f80b30b42131c00681370a320a948b5812f071e040c1f889870e6a1f8c28385390b9a1eec06488ee898f03542c884cd0b3a131c097445f89ee158c55c80c707221f8c402851b0d3e17348a585a10e6a003409b851908be14dc4c344f78b2247d43e887e523a204bc26685a109ee034a283cd690f3e35b227bc5190069035618983a101a9131e1e087988973376c90640d581aa114a1b0c7750eee180c11440d586260e5c0b9850706c20c1c35585bb00b209dc16580d484e3131c08e40d59cf22904154802f097246dc93d927103860dbc10f827101aa019432a894489730a040f784890ddd0d861898277062612e48a583610ba609a615882688973142c18980d90a0e034c0678147056243cc1968535097231fc27b8c628973383c06387e10f9a00bc28c813702d23d5407884b88a6b036459f8ba3005e11e45aa850d81960a2c2448f908a170c4c1ddc3bb005d141e37a831289ef159c08e44c78a32064a25dc3e90a72047225cc4891eb9125e1b88496896b469c1b1835b0e8e169c23184b50e2a1e2a258c7191975127e59388e115c512565b4879f16c9111e19381d9088d043609d810c89170e6c25e879b0a1a175c2a5867f0f0d11a635386ee88cb3c5435685d888c30e3c1c58cc8888725b41754417871e1602209c58f0df50fa62cb8a46854f155415343af8ade4082134c68104d10e4e83a853483d7425c0f5422d8b9208b2157ce3b055d0d6e3a0849e8593041c16442118836084200ec01d0f1902b613c80ac863311a409342a78a9e0a9a185c17508c90b7e0ba83ae85bb17143ca42bb8e12354214bd1b50cf21442144c5031ad9094631592f6846f0a2414b41a586be069428741e59282062a0eacbfb07d107164488ac31669069693d921e832714dc8e0412f99f21e7c67e411b86fe39fc95240038596000c2cf88d90339033e2c6848a81831674285850725ea04b41e7840f018900d638d8870806319ac856402788de009a010d2070b8e3a52007c1d50c8a083a001c313004203041898021011a000c3988031072e384426e814704a202741a3859f0366066401a871f023e0bcc0fb876f01b2003a01ad2e7072e384408d8391087e1f8c4028137050e0d1c28c858d01b2003c2e6880b0d3e168c01a846f019e21ac8a780ab0f020fdc1ee895d00f207140638260806b0e444c38539148e0c62007c11b0b0e0e4421f87e10f72207c3e681371b6614642c687350e8a117c27884910a6e0f3c4c3846f0cae00d409780ab030637e411484130abe1e440078e6f03be1184205400f801e3d7c81a825d20d5003e3ae8461001e07d403c412f8b0e062c085816500f616a420584131b62197c1b782df056a0c2c1064035806a1e7c52740cf8b9a202c2d18e2a819b24fc75c403184a202742cf819910764b9c1ad803102760e3428c858d1546169406687350b9a1a7c258879f17421b9459e40cd8b1a22144368e5f019e2eba018cb770f3e2dea010c003062602340188391025e04dc28c84dd00421cd422f8537130e1cc42d04021936e0ce415e844300420332097c003011a0c4c0978731006204dc28c83910b3e16844c3856705ba155a097c00309ba051c04683130062167c8ef8533000604dc28c808d01b2031c7af4031832204bc0c98e3b006104be09781938e620b92097d1df025d06461088b96825f13742cf8533028e146406c80850d523d7a060cdad0181033e3cf8baa819b077c1754035890633ea018c3970b0a0a743c6839306561732001c00300620c4c1d080d2800703fc189800308360e7c01a4003811a00c406680d3000609446a14003a3be3b842c291bb0f1619a4382800d019e304c2b4859f03ca164409780031add04be4708d5e819f2c8456e88e1162903365d9800d01a62b2414980ff16720edc2ea9129172100c6263841680070dfc10a839102de044427b87d10fae1f543f287fd10ce064c0c891d1097612e406680cf025e151424a88250d720aec0d28841000618ec01882368ac72c9c3cf8b2a8aaf30846c788e11ad9131e189808d0e62131a28dc28b2465131e1b0859d0de63cb403083910b2222cc8a58e0f018e0854145917c896312c45a0441786263cb41898731082d12c65d286e716f5105e40982e48587105c1614477953a1d1c46f85a70d4a131c02f86470ed90d6e2b38563175d0c662b385631ab103063ad81c707d203042ab831883970e6c3588796811b072c5a1808d185e0d6c61885671e5a30ac613811d8a3204721adc477039630bc0468b4323aa30a471d8c2d1e5a30ac1ad8c2688ef02341cf81cb006a30921adc493026e146c2b1859102de11dc2d28987110a221c1ad87e510da203c35186d0874338ec017408d8396308c3d287a3185a30c471d808c823b047489241cb8626072c37a82510b3e0e842f685670f3e066479681730cfa12c4527467d98de04dc28c838f0cfa261a2f6c25107423cb42cf8c730a3204dc0cc8f2d18e631f41cb8e11068e05cc24185ed071e310c258c0c1096117b64c385370e4a117c38f811f0e6a1dbc0fb82f287432d4c3cf8b5683971a2c1d0802f1c762d542c88c7f18c6159c23c80c903961f7c3f287d3110a169428c888f0e46200c07f811f0e41072e0178e3b0b3e0fc43688c41099a072a1d0c39f074200d462b43a18166477c4478b550b3e)) (q (ReplayFast.packedGroup 6 0xd5c04680d916ba033c2478b6516be2d845ad80cb08221d0c2498ded1be23f9201ac0b301aa027406a8f2d01664754006802f004e02345b28b5f165e2d842418515006a2afc021808b16ba02e45ac40d5801a009c5b340b3801a00bc0138494801b003497380b2801b02cc8d180d508a6182c3828027011a2ae43f18805005e1c1c063839101664754796800d0cea196404c835f021621fc4328bd9051a3272059c0d5004e02cc1ae8211193102ce017802701f219d406a85910b3e02cc22988990c16003428c813718ce0cfc152814719760a6465180f72082026426c40f981aa009c04680f906ba03fc64c847f0aca14643a540f9804e023455c87e5110a1f8c40287df0fa6031c1c8802f01aa164405991f50a362bec34f8899001a173433a87350a3203e206ac02f004e12c4973802f004e12c406a91a301190356017802709623cb406980d50a32164455c80c70e0e1f9407d88850d3e173433a873501f3064c2d240d5804e2f743cf8be0805f000c1d086f5005e0eec059402f872e009c01792ed16cd00be1cb92ed004e0354064802f011a0c1c2dd873504e2034a017c0d508f200bc12680d90562143206ac027194502ce0138bde813f0cbc24b40358b1a00d204ec42b08a5009e0138312806b145401a40559f7e3d742738fb0804f015497380551e5a114c006839701aa009c0a380b323aa10ac30591b501b21c1404e848306964644143809f112a04ec19888931eae02ee3db8b4c813f167c04f8847027a1f843e68331098a414408580ba813f224c66d8c39013e2f8a04ec05508a610ac7968147001a05e406a883706960272059c055234601547968453004e051c006859f0166093c1a580f916ae2dec5a0821502760cc428c837920a6384c70b90810f961ecc2978bae81f30154229834b01663cb4013814701f2003207dcab9018e0e4427640f98b3e093c06c87d9026e3d5c1988bed1886238467240b3804e015406a84531e5a00340bc883706963cb40a3809d81b21fcc09d8dc6804f114c02a80d50596009c21580430115009e2cf805508a647840e385550a961d2491e83411e5a00341cb80d50596168c0138483049e468c143869f0b1a231c28c809d016621d40c540b3813a02644a081d7064e04b40598b57174a0b3406587c30f8e457c445877a81671f64059402780aa035422982cb2346009a07bc0c9016703dc811818e804f48f43a483410b46478414381c70aaa3cb4006858d072e231c3f98519004e154432b876e804f02742bf80991282075c193812d00ce009c07b87c30f8e1f94445818f0b4a159c5e040918d5a0f9439d8770811746d4796839723c20d0491e8749118e18c472d8de1088e083403ec0670289015618980b300aa0d741cb82cb08a6182c8da868d0122064403e82a104320cf416787af011501f605980d900aa0184048814701aa167c1ae848f08e603fc03e89628123473402a407d8192031c63140558166035422c807d012201545668b3f16f22a8c30588990e0a00340a38211066204ec44980f905322e5c5d682970d5e173431080fb0d6e0a9482340fba0aa0ea482140f981aa2efa02ac09100fa1164059859100aa114c07c8ce30206200439a812f1aad03e62418899001a164407c80fb0206200439a812f181903e607c821119ad03ee14c83790c161c1415b88470a8e1f7c04c881506be042c6c540f98192182c3828519112604746758537052e4704357844880ab1644126877d073e03543d48cf9164e35a446782b7113203246e980db001a1f8409e87cd18ce17841968103082e05a439b8054812301f422c80b301aa02445668b3f16f222640068519177e2e8c5aa80b98d421b9a048c07d08b202cc06a82cb02de02441f880431132036400681470172338c6318c05056e0e3c423813d018e12e43ef40b9890602e422f8bd2817303240b783790532238462082b7071e211c09e85470fbe376c7a882270f8102460b780d5183a31ec67c8b2715720e4415b88990fbe35a4006920d0a76047203ec4590166035416584cd00fa02445668aa30c160034382889301f202e45d6409180fa1334059839701aa0b2c07d848308a6182c006870501f202e404880c91126355a07cc60b236a17ec1cb829d01f10246266859f017241d404840fb80fa116406a8d69164e035426685e10166182c8da85fb05960e5c14e859f08f2032404880f99cb63f8c92a85cd0e220c3c44b40918c1646d42fd84cd053a02e433c832b0e5e14cc2eb82c5233a09cc04880fb244a3edc05dc8f506bd01f626682f508b202cc06a82cb01762b3459f8aa30c1646d4021800d06f219a42fd8211177e2e8c5aa8b970532032c10a86a10cf20cac2eb81cb1bc218a412f85390826216442f915f0ff61f2440488ad046603e413086d500fa06c40e7425f8a321a4403d89448177133406784590166035405d83f10c1646d42fd800d0906097c5e98c0508bf1a8425d425f890605bc1cb83790532117c6318211026e146455c80c70722085469a8987065614ec12f445f890623840648211023a449462b85390fc619e43dd88ef0bad0fc658c849f15e102ee6b48c1d18f62c9c10a80bb0516182c8da8d4d1b5217ec33c87f485cb211c671412f88fa1732059c0d505ca02cc2d080ff0a3202742c8892d0ac636940858617239a04ba059c0d505ca) (q (ReplayFast.packedGroup 6 0x2f42091c30f054a07c40609205183e0d1c6088137027a08dc2ca92af0246042c60581890e3e051c179877703fa0332152c30f054a06545f942a598220e2c21f87e30f76165418789f517d2073c5e8917518061a7c06491d304b713e45fe42378a620c3a0f8c13d06f607c428985270a5a304460581370ade4b3c95c8e29066a0e145f9811b232107c609e81f1181608dc6088e0d04b508de0bf87d106f608dc09a825b93ea2fa211bc7e513ea46b45f48bd1056e0cc48e8854104b507c61658237182212642cc85770e8e06dc8d38dfb030a189c1b381f12496136a11bc577027a27d47808be9071e4ae42b9848717f904f655d8ae3046e2b54796813d15b908de57182a515c20b342cd81c70a6a2b4c56e91ad159e08dc22e8ad1240a1e84572445d826a027c2338882854b065c15282cd0b320524279845c8a6b2b84166859b038e2b4c1c785951d3e1f9441787a115ca4814568810304461cd408e8236827b0b342cd81c715a616548e887e10f7204f440587351cbe040c56d8ad10a0b14b41a3871f1c650a960cb82cd054a166c0a442a595ba0a9456d445d959e2b6c16691c7054a1a7c56c8add0b2e140c22e87e315ae1eec50344f391ee0b3222ec2cd0b321412152c2cd14fa1cd447b8acf15760e44518417d85920dba08dc2b1011a02dc0be811b054a2d5a0bec2a5023602dc22e853905560a1c8e381950d3e14d45798c650fb211ec2cb817c88bb046c15582a5016e2f5208dc11b05560a940ca8acf0706471c34f8bd317922cb42e884f9178d06067838f2902be3ce208dc53905560ac41528287032a14ec2bb80d90cda1df43bc91c7072e3fac2cd858b0e6a0174029924b09221264069811b16962af45aa847b0b2605b42ba81c7168a211421b87d1027621b4411845d09e5046e2cd866d02362bac57880c9038e2ba4920813d1ec5046e1c0866d014215d40c0811b0fa20d643f28e4f108e318c0e38c368a770a9429c82870efa06548e382b1072e3fac02e86610cda0aac2c580530b360e0429d8b4b169a2af45aa80a1108a029c1a58f2d11961f5c5a487050e121ff42bc8b43057e359a29dc2a50a721df40ca91c705620e5c7f5805d0556162c7be859b01b214ec5758c63108a071c79687d1186e1cac069453ba38e198c33680530b360e5c23d80c91f7616b4925836f020e12948d392c715e114e615282b105562f440ca8aef016e31f463088450a721f4461f87e5099a034c8928b528a730a941588c610556065405b8c7d17a22bbc42287d10fca374c5a9453595e602845ea44ed8722031c27688a08a37406c8378151220514662d780cd8a3203340b0815f1d411466758905302ba3f5228acbbf178619ac5cb450d95ae19b4589450b8c962cd43368b988a0f2b8445c8b0e89fb04dc09d8b7689f7165c92844f786620adc384908889b30a44198823288af0a4c22b43538bee17f437840c181822d92091c595026e13ea060c1230182065a0bdc0c7072247746f5851a82470d4c06080b7197a1fdc8e3869f14fa2be465085d1192e048c3ef87d302f614741e9810b195202642ac41238b2e47448928c850eae32c2001c0030245131e00188d0898b000c6a544bb80062f3a25cc00316a112c60018d8c895f000c698449f8006352224bc0030f4d125600187aa890b000c61e44838006320a23fc00319a511f60018cc488f3000c67b447380062ea222fc00319cd11660018d1688a7000c565444780062e4a21ec00316e9105e0018b628827000c5c243f580062eea1f8c0031a490f560018d048777000c69143a180062f6a1bfc00319290d760018ca686af000c6454353800632da197c00319710cae0018be6864f000c59d431380063002187c003182d0b3e0018c18859b000c56f429780061212148c00319bd0a360018d1084e7000c62942718006317a130c00318ed097e0018d46849f000c5cf42338006327a113c0031ac908460018bbc82f73db470c8cbd192e0d745ee837f02f5075e1a187748183000c65b8195191a0304485882d185a32140e7c333026a0e2c14780c707e903060018cb7032a323465d89f5190a0ccc09a8cbd06ee0e2c0608cb1235a30b414780c71ba1030600180c1195232dc0ca8c8d197627d46428333197a0ddc1c5809d146230b439a811c8183000c65b8195191a32ec4fa8c85066632f41bb857d0a5a0304658845b013a0a546168bdd067a03fc1649259063503060018cb70b3615f429685b108de05cc8d68747093230b406380c1194106868ba81a0839714ac26b40d581aa323a032c0651b3906c62058193080d064614f819112b205c490541938a563daa0c8c191073208640b9919d053e482c1ea8433242606f418d85f30ab5064629f83d482f30a4459541718432492489f4051822215bc28b84930b2a05bc02841678be60772097c7a11a6d03fe07f811d873a3faa07fc7b522e902e605c88f91a4d03ee41a816681f30d4c5e140d5997e1e8465d40cf948248ba05cc29b052a3072059c5710fbe1f8c46087bb1b6a44d48e9404f8006013a057cd3b0cda19ac5fb409d851e0e244b988a0811b000c0b8408b8c060832030c0c919b5009e0138abc806b0a6c14a8c0a805f08641508981256212ba013c0cb1589003627e80cb018e2e92001c3130006009c017803501660d740578061001a167c06a91d5087a) (ReplayFast.packedGroup 6 0x3cb43a381f7069206241758de1038207f425687ea83ef0d240c481f705d50c160468d27068e10946c7849b164e15d4693808d06ee0ccc09a838f073a04746b487350b2e47443ef87e10fca1f4c40f882f25220c141d18099056a0a1c05c92b12255126e69384251b1e02341bb8333026a0e3c24d8c7b023a35a439a859723a21f843f2881f105e0c141d182b5067a02e224dc1cf01191096693808d12160d1e0e78c7a8683436c27184e12095088681e90db09ca437206fc22106821ad47328ee501be3cf21a0cee71f9a037c79f4221884a1adc3608fd101be3d020a1c6430abd019e03381430a621a5a0a1c53106821dda033c06701fa14c40a1922b068647a2003c0fd0cae001c1a581951d1e126c1e140078a62001c11083418812102c2438088844303f48d880750eea0d040a140078eee0d041a38195024a001c2bb8220819b033427941558fd605542548ec682ab055407880eb24f905560aa815f0a1d055675380ef1d1903360aa80cc8a1f4a3441840738e2601ca22ecdb708ba3a6c77845039e92054c7ab410185c60402279c0cd11ca054c0ab8ea4848f091c279815302ba3ada279d00f1fb2055c75344f18d9a1b4c7ff415582a205640aa8ea8884f109c71644ef89de1b3c29644efa08e1adc82144b9821e04445ec432f88f20cc419744a981e203ac793445d81ce038c748445390c603a40778ef0886701d415c4423859a3c942118f2687af18ac20343a789e214f427743a59e5a06720b0cf5702c23d7a1c4c2ab03724b221aac0a32349092641c843283d712648c341878b36061a0ebc4cd01a5072628b811122761fc20d6c54d1e3501ce1c88af480871df443480870af61e2c3be8869010e010c039875f04c901ce3be8869010e425c90281c903d646d430581ad00e61b8c2d781d70ee907ae37a819683af18b478c41c980861df443480871b2e07ac0cb877d10d20d54043419f82ae3f720c6cef31dd6138c77b40438efa0e9c04380430c7a1b7c0d6838880870e9c02183a481371bc48da81c880871df41d380870db6478434381d70136067c2c48043035a0f5c314818c83af1df41d3808708a619fc339824903ad114e1d383a5a36a0e940e486f087d315ac46e43a7a2b21a14298909b0e2e1c2c27981aa874b1b643be83a522b2021a1d2c6d9236a1b848f08196871347840cf437b88220fa2129d24f04a50de634d86ea861b09dc043428982fe1ef437f422380e20ae206ac0f901aa000c111830d0e120654595837b0fe21f443f2828907110c361118003061a065458e4301899a33f2111c4c101aa000c1118d7b060212a41bc88f718d1088e26080d500061c24111838991ee31fa111c38b051e088c41787e511a635b21bcc28f08ba1334675430d800603546bd85750d761f443f288f718d2355c28180f88603000c06a8d7b06fa23dc634830d0e5a0654180430d800623dc6348d7b0aea035471480f88603130407c83350139035606a830d0981035606a8cbf0006166c47b8301185e03e465581cf190e13340a583f909510c366518cbf0f0632ac1868afb0fe203e43e885970fca1524892837881ab32fc07c80d515f60e0c65587f10fa21f9465191251ba60de625484cd190d035606a830d832a000a180c389231e30ba173c0c11b1e1c246bb42d78a7212e4065824e855f0c9c14584b88553098414582ce842b0c047ab4211842a0c32043c0870339025604a836e831b19541044087831a08440278086843f205c3204087811a23ac0c68327087a063420b808d1c76021c0d2c0a5088d021e8b6818d06f20cc40468e3b08a605cc8da860b0cd219cc0d292991ee6021c25c8639042a0a2c33b836f0ff20e941d38e431c8e42020d2c4530c161c148da866906f20cc415b808d06be042c16b88190ffa19dc04384b8831b02340ce8535031a021e0cc91b50cfe182c73c82a9072a0abc71d86670b761aac183850f010e069437b87b10c42465c8d482e704fe1cbc10f8065023114e606380c904e1063615892311c7611e4130849f071e04d406382270332063472587e30bb60b3a29ac39725da12c2181c7df0fc2207c181907d0f81084e1c7816f104a084c8974369873a10cc1b4452d8d7e41c2152c13702762dba13ac2a504ea3342279c651091a189c312882913c1007e00f8fd302b23fe2233cf231dfa054c784442d8ae6028c70c87d710a210b421783bd0cd2181a212c6c10d6e3ba21c8c0a3014a04f21bac0d116310db63d08d50861f492c4b242f38dba43e2166d0f521fa109479442a584ea04d45c8425f8d261c9c2fe84d684b72efc3d08bc284370db410d423784be08dc6838195161e29f439a80b71a9e2e5412d80c120621f4440d88d519aa27d46a6425b846e341c12d88d918a9096e5ca825f046e341c0ca8b0f016e353c2ba859b23861a7c0bd8bfd25ce353211bcd4d04b6315412f89f5046e2e5212dc25b1a8224a4587817304be0e742da8d4f06ee04746a6873513ea33545ca83331d06116c15a829522560a9212dc25b18aa46b46a6425b84be2e542668237839e335210ece81081107c62cd8365043208742ef8fea83ab1264250812683130d243ba4123967a3044152813d02462fcc0ea818917d107564fa830e83130dd418788470fbe1f4c184825a82470c3c15281f101820d1c0918385071e0e441d58be903aa))))) (q (q (q (ReplayFast.packedGroup 6 0x128497e402382ee05d401141b7871e21ea0d4c37d035106ae10987d083530adc19881b6828709dc04640ef8352076401e4043833a0e5c158804f0166010c3be814307560d2c1c980030d3a14cc88890e901de03c40748f3b1dc6188c7e3409b89c60672021d2950136010c37a83f0813702cc04384b1073608b40a184bd091609a404d86850cfe06ac1f082c50f32154c381853307d109a636b91b50331050e0a184cd010d050e027877d0b3a0614001869d033a0e5c15891c3231e133413085d30f321cd413480d90166192416b8f9b1f7a1bc414580cf0d060c9c195917b020504ce2618132812b02540a143419e3e433c0718f8e84430d04110435d8af249321abc66b1a790c8e67e8cc90f4233e2189cd1b1af61e846bb4093a426024c22543078dde088c20343039ada1e8468a42e5a02e053c83342cd86e2116a146c7a118410a161728d5e812b02542af402b800200ac01b8ed684e70b34213842284e30ccc5f542558a0e04f4337850c849f0e943cc410f963e043c119ccad02222bf20d2c4b9027905be05986f082cb0ac404640cf846611d41bf40b3891a0674158916b091a1acc043877d0562059432a80b3091248c406785bb0d560c1c520888106f1033e1cf80ce82cb122415682a300b2123405984b5073e0ab432a86b3019f036416b8f95018b16cc24a8843113d02ce059848d0ed20672059c48d252a12342728087093e1224237828d02ca0314148847f082202cc242827125360caa059c48d018a0a4421e85970192013c241848908fe059404382871c1e195405940c5851a123402780870efa127c0b7823309c6452c06280cf0b9905be0b2828d091a021c3bc849f09120a1c237837d056e0cc4127825504e60e540b78447064e10440d28fca82df05bc09a8dd3071e0c0a139c779055e374c0db87df04e61c3c25d4255891a127c272828d02ca0a1c13880d905ae0e5c271914b050a0984263814704a90a1614390f322961e5c26381470f623d9a138c39507720a14633424f8912123419882b7010e0df40b2828d009e1de424f8287095e093c26c82710ae20e5410988bf1b6a1854334865306250596146848d009e021c1918165049e1364138839525da089a191c705091a021c241870908f223fc22f41658e0a0a3419180c5891a013c244837f010e139420b859723a21f7c42688ab07421f843e6816f082215c43bc880f08de04d406480c50efa127c0b2914b01a505962488489091a013c1bf849f08de124c26f835d088a042c32981650cd203ac21743238e0a0a3424680870efa127c384832301a6164c1ab83f511fe007a191c48d0e0a0a3424f832307ea165c1abc44902050c8e2948322851b12340278087051a11f41ab865507760f54382870908b214bc0278357030a04c4209876d0b260f021eac48d010e013c1ea8356877712341dd43d586fa122423e83d50ae21954146849f050e1bac3348785117e13ec20944e5891a066224fc48d096a138c244846f0d3e1aac24f83f489c70a1c918449f850e48c424f826089b31de4148823309b20adc1be81b6893f127c1bd8226896b12340ce44a9820a3a0224dc49b1f6d0f1625483c509ca139c7d943c5878a3d6a254cfb51f92138c7b4449b9f62138c7ae44779a2a03245c442f3811e0bca239c0f110c10c9619282f888e30ed4352801680af089402b446d88da0a541478bca88db2fbc1458c48886b16dc62782931a4d0ece173829b09810bce21a841884bb055c7844259a2ae178a12bd0630d8e41ba12ac25d04ae096412a903684af3d4c12b8f6484bb40cc823825d1ea9071e34a81c721ee139c88041c789c60bca086c13b054a032c5a240fb98822de41878bea813f0d2c19f8cfc803f2eb404f8b8108e60d2c2cd80b7032a29f40e3818525ce2ebc5638b71174e2cdc2ba924101f62d3408d88f711b22eac5af81250532007c08640fb813e2e042398195158e02dc5d792e7166e166c0e38b71238e1a7c126828b071a02ec6d3409f975a11cc04f84f9171d027e5d6809f1756010c5d7847307662cdc052867111ee27d45a68b71066603ea1d9c09f17560ab404f8bab175a11cc47b89f5030a2d3406c80bb16e2051c5d3828f02763d5204fc39f08da2e3c1d98197175a080c5af847309020a6c5cd841113ea06142158b71174e2d3405d809f0b26214c89e446d975a13e4239438187060e0409e44218dee1082212c4cd17d50ece3d08bae874b0ecc3cd43a38146032423a80f50f861f143f287d30713230c469435b9e223cbc2718f36868f1d7c132811d0aa103de2cb80f6815b0a7c0564187855a061a129c61104a50c3e14584ec805f0e5401742fd868a0e22018c57100610a9e2ae82a682cf1b5c0b342fb8a021e3a17cd09b009d0a761b3829c842b16d40274203a40a013a0dbc38d040502b61ce80ac831304c405b80d2830b0e9427c83a5042a15f48d38363235a06dc29389f50b3a06240c291d50c1646d425a896f06b61c5400e80451bc2128410e4189874a08542be83b0830b0e948d681b70a4e06243a386570eda06142a842159e5a065a0c2c3a5234e0d9c8d681b70b3a1d1c2388577030a12646e2830e8313062402741f7a19e435436190d283131d1c29381890cae11b20e0c1c103ee3da417c8fac83ef0bec10a41c185fa3e320c4d1a706c6149c23b91ad036e) (ReplayFast.packedGroup 6 0x4ba02dc60d0c6647ec02d41278692049a13fc4fd19de04d45d9427d8f422dea119c2570d824192087c10f046509ee80886cf1ff5043e1658113021d02ee26980ba82cb05940a980f4849f04fc1274277826e03e2136c3c9032109a6079855e805708a40e84001805617bc0004265a33e03d2131c23708ea35a20dfc1bf0c9e0832130c47b046d09761aa884b10aa1f943ed838884b7096c11b847b19fd096e24084751a2505de0b281768493096c5c4424783ee00ca0f5c5fb22b905de0a181ea805f05dc01742418a0a00ba113c35d005d088e238802e800f001c017406780ce00ba109cff3005d082e1a3802e840f0ed40174205915e00ba0c4c189005d061e0c3802e835b06b40174193832600ba090c121005d07f628c802e83e307c401741cf839e00ba0fbc91d005d03fe07f802e8397072c01741b1836200ba08ec11d005d07be170802e83db16d401741e589d200ba0eac3b1005d074e27c802e83a3099401741cd905a00ba0e3cf01005d05260a4802e837745d401741b791ee00ba0d9cda1005d06ae4fa802e835329f4017419da57600ba0a5c14b005d06668ac802e832b426c0174191a47600ba05bc0b7005d062e8e3802e82cb1664017415b8a3e00ba0aac52b005d054e292802e828715dc01741418a6200ba09fc59b005d03f6243802e81eb16c401740f38b5a00ba078c5ab005d03b62be802e815b15ec01740a98af200ba04dc26d005d01c67f5802e8077402c1398282803700bc47b802f003607440b98609059200ec95d9175005e166c1a8403b805e00ec0b98609073a166c485801b03a60a7c0e882190f7e3fc405481710f3900ee01781730c12166c00d81d1015a36947f8879c803701c403780ed069a006c01d809b0c9e03c4066804f028d03c6017807102e604747f8860881db00bc01d829f0cae212407f406580ca484a00dc02f0b5e00ec038806f053e03b4017834d07d614940988147010a3ac400d903881db00bc01d80ed0eca0472076c09b005e1d8408e403b805e00ec038806f03760a7c298852507fa14ac200834d04120234038814700de04c410c80ed024e0e743df40ed805e0d341f592bb04821bc4076903903ee13f2076c69d0766415c87f91050d9613f2067d00d20ba054c88540b58a2e416c83684b31fb500ee14f803a80ef01ac15c403b843200ec253862301d900ee0fe81f9019e06ec037803b026201c405a821902e6020415c807701db0e7413e4077843209ec8db836f04c61dcc03b40cf84320a0406e827e80ef0fac0e3403b805e01c405a857d0b3201dc01d81d50a120f9c2d84077853e00bc95d862300e202d410c827d06c6020403b40b5805e051c2548e81053e166407e91b725760d44140409b853e083a049c5af005d01c6038808d921600ba043c27f044609f201bc037119101c60b98219073246740c88249241501be0ca802e80b30e0c3bc8331056e06ac818404f873a1192021c63f08d100be04680b3033a0234158802f0d561954377402f80860fd4046819d0562478402c804f0086067420b8331011a00bc15880d905ae0d2c7c74059808610f2017c043005e0aba021c02f00860aa404d804380b2010c046405981b214e40178261059e067404682b1072e02cc0cc800307563a6410286ef0d3e4514113402f805e023413b819c8097114c1a040478166292a017c08d005e010e37a819c805f06740d9808d05620164879802f0332036422a80b5016607e4118402f811a06740d98059005e0a4415890f308fe11d4134819d04c2032c04682b1033203641fa800306f63a740f681cc805f0234043819d009e06cc02c826100860cbc3bc838d07ea04d429c8199036e000c2c187e3101a1f1c0858da50316026407980f50352033a010d18d10ed000e00181950285000e0ca80030042131c0a3807b008e0a1c07280eb01e2023405986551eba3c3401786f0808f0654001802102ca051c263807b011a02cc32a903f0de2039c0768f551e1200be183844124c500860ca8003009e008419f84c7028e00bc123808d055601ec32a820b008e03ac0788f0d04821bc2023d03f01da1bc40d18f08805f000c19f8147032a131c15581ef058a02cc017903f01ce1bbc1948f54805f03940788f5d06521bba010c2ab21e5006e03d80eb01e2056c786400f832a0592001c01b001e0654109804f004200bc29480030d3a05942398f9b01ce439a017c195048d0086290800e803703642dd82c4801f06540278165004201c403d8213067e003c017801b07b2081c10780470bf1006e19f816500f6006c3f5814101d6012c910921f03a24542025c1550166131434c8180805f01ec0388021032a0594027800f0426064406c400f867e012c05a80d9001e00ba025c587067e012c09f818b128202c403791a10fdd012e19f81e5008e012c2fc831f0fde024a0f2c33f07b2081a010c195011a0ac4059802080e306540b2807103c9006e0b2801b048f02cc04641e580f609a4010888d0036060c0f284c9106203ac0ab8f0c83cb03b4078825d1e45006e03d824701e2006a038c195011a0c348db8195009e01ec24486550b0e102c2068071078e46640f2430d832a05940108489058b0654046402180f608c401081830e52039c078815d1e8d09a6059848e84271df40ca830d011905be156816e83b340fc366904282ef)) (q (ReplayFast.packedGroup 6 0x3640ed80432166382423640439eaa09dc7cd403da33e059201dc005007a1b6c0e8813f002e00a40138149008e22040cb80430d3a0fac0db803a8087182c8fb82d2807b19540148027000a06dc02380b301b2010c104803d0346061c1f5804a808706dc09f80b30086054c26681ad0585010e32a80b300861bbc0148027027e05240db804703124bcc02680691cda06c471d80b0809b06dc32a80d901661bbc34f8029004e001409f8149008e1acc111814b05e21d44077867f0bf61cd401d81db009a13040628fce809b0cd408b8b668077036403a40298caa00a40a98005027e05240db804701661acc06c81890076106c34086890446051c02680d9005a076c6eb8f5d1ec2376c06285b3113a20f48ad8297092e164c1bb805b003e2de45aa8b3f092615b40f1843108a2204202dc09d08b60a545e9404d804e04fc0a481b7008e1acc02d807900be213c199869f16f233ac1fc81d0807700a4078803b000a02cc156804304de19a401281b90052054c013813f008e0134127913708724b5c8f29280809b04fc1b2821b0dfa01c201dc02902a606240db80d90caa144c002813f0292011c059807d00764984026808503a2052c03886db028e01a41c29281065a042c0c84085800a01f401d804d027e05240239261066e00a40a9875906760af4176403b8052054c0c481b701b219542898027000a04fc0a4804701661acc056812f042a069c17c81970d4e010c1b18385028e45540e887350c56101c0ff82eb0216060c01d8079066600b4675908b16f100ee0718c75021a00ea03ec6550052054c0028047016617fc0c9807d025e1a9c02181d103ea0f5a03ec13f04460cdc02692230eb2074201dcf571f4209d423a82a4805b02141d68bb4805302cc09f80f5233e009e39881b701b206a439a80050cd20ac4012806f016e04fc0a48047016600b408780290a26054c0788189004e00ec00f81370da247043ef87e1092214dc46087cd0abe10e4118807b02d20cb406a861307021e1201dc4930222044c8e08abe804f02ec0888113004e031c5734029827e0524037802d024a06dc00280470352062c36b86a7056202cc0d980f505060a0401483530d06100c05e81a5072246c4233828b022900b609f814900de04940db8005008e06a405b81eb056202cc06a80d920023d3c0749014800b19540024029816605941b9919e800b04fc0a481b7008e02cc37881ef02a60624014802d01b2036c22e83f703d20f441398005025a04dc13a8b49171a4a1406581cd0d3a02aa002c02d016607bc06d80290dd21bc40db80d908ba0fdc1e881e900f6054c0c485130d4a04fc0a4804701c6051c03e831d05ea088c0a5801902ea04142ee873508320ab40fa855f000a03b401d40e39e1641440718f5681b700b405986f103de054c0c4851305620a1c374869f027e05240db804701b6088c0a5873504da03ec08481370b2a045c31a91c1031e124c3f18d011336343208bc5951d3e0e2c0ed87e314621eec69e91d31aad04261568b3e81f7089407d86350212098c0cc8b8a8213470418788ec81f7213c07d830f146231a207dcb55174608445cb40db836e03640c482b1008e1acc0a382ad00b6017c03cc635083a03147b0405f866631041878b7880b709c45fa403b8c5e05a413987cb17fe21b41d3805b036a0b2c01d8283045e3bfa02dc7e90fda036c41f873d0c76431a016c0b30de200b405986f1056206dc0b786e91dda00a40f7815303121a9c352869f027e052402380ed236a036496b805b00f2017c2e18207028e02c4160813905d6077c0ed81c101f502c606c869d07d601d60ed80aa80bf02040db80d9027e052402380b300be16a42ee92f300ea08340df85bd03b61acc05580d51f9e3e2c1298f66815703547d54079816202ac8da82b9128201e402f85a9079207d430384430d3901e62e184a3058e081c084405b836e0364353813f0d663d1463c92990abe051489684a502964794380917105de0fac0ed8fa71f4a3e047ab8fab1f5a179c02d402980f202cc37882b10dd206dc02382ad1dda1e04014834d0622052a014c0b30de201e402381ef02a6062415892d7036e07fc0f980d90d660b2c19d814703b6045c01480851d2d045e0428f428053053c0148f631ea23d842f5826080f302cc37881ef02a6144c15886e90d4a04fc0a481b7008e0ab40f981e703fe09948da80d900f2045c111839b06761a74303819d05be466208bc0ed02e60cb40c4813f069a051c0ce810b022e0b6c0f2838500e244b404a41e581b2064663a81db010a07947ae407981da054c113819107ba0f24103834d028e01e42654265816600b437841ef81661bc415881d5827e0992023c0b30282194409f818503de07540908281008e0ac48cf42819b4613fc46e426396fe2df4599870d168d098622685b283cb2e8c23a8b96825f0c940cc405188de01440978261015a07946b44261890209820fbc14103ed0986097805108de02b40f28d3484b702dc0cb412f88ea0982028c0e7090204bc073847508de35ac5d08b170ef2096c06980511aaa050c0aa81c684b7039c23a81851ad104be097846f01da0794131412f8902039e11b812f04b611ec69a847b08de01bc58480e71a5a07260a181e481cf11ec69b8383171a1fc43e887e5030a034c368813701ce0722097c23708f6) (q (ReplayFast.packedGroup 6 0x4b9c09f8141000e033404086570eea45a41028777007e011c1cf80b70312000434c8041007a0312020c0cf06b610a428d403d800e050403786c107220602003c13f0282195c3ba8777040a06ac03781251aa6010417488d9243a39c4106811b05560f0c06b813f000e00f40a08205008e01bc0c280d322d2031c0758000818f01bc3f980c7021a036a075c391031903960d58089830a051a01ec06f23aa00f2033ceff1df20564782404985320fea01ac14101621dd2017c14101621dda007c3db011201240a0800f00ce00bc093400f80920f342fe809d01121e240238141001e410474380ee801f05040078eb901d60394787843b1ebd003e02483cd0bfa0274044878900023dac237810b008e145c6aa8411085a2c6c03781831a32003c01a40ef8a2e35e2074d0691d7a05747ef4027804e3aea058c34b0161039e2498517096d038e30f861c815300146894017827e005a050c40d00ee100a04fc179160d026e056836a810f24441d7408580e63d7c7d181511e9901ce281815f02b23d0a02bd05f20b6410481690351ebe015c256406d826e04ec5b5829b04fd019e0ca80d280bf03f4054816480b71654064912523821f8c2a1909e80730cb404f8d7b184231fc15b817f072a08643e8912f01f1003e817824a80030004036800f172e0aac036818b0d3e00e4000805b17fe017c08d400f8cae0004002823700da016c007814107521ddc04280730282021c36391172206057c0ac80672035021e0a090fb221a057c0ac901100cf019c12b408580da000402d800f02820ea400282370d821b3404290fd221e057c0ac901300ce08ca042c005001e0504036800107521ddc039d0a10315003e000806d055601b40008039000a08dc007805b0d3202f45ff80a100a23ccc3608f3480bf0c3c0bd80d30ac2059201cc06d0002003c588400180da000401c8397114900e6002823700da016c02f81a9072e0eac5cb808500e6062401c8137062e038a039c397075608dc04d834505060494278827a80bf01b4002823700b6017a01cc1470071017e0d481ab030a490401cc27501c50006002823700b6000401c805f1d921af43638ed102ce3b3a02fc6d30d921afc76e81671dbd00e60008005046e01b402d80030316059c02f86d30d9203ac0728f3500723eea02fc06d0002195c0c58167072e06a402d805f21c63544036805b0efe439c77785f480bf00140734039951602f420a92208003001411b806d00b601cc03f803901ce016c002823700be438436090e30d3242840ee822521ce17742fe85ff00021d9c86b403980e6000c36986c90d7e1b3c0759113222a215c799869903ba00e411c85fd072e41240a9840704f2021a039cd730da61b3c76d406d80e6001403640e383b21b4c3679062816305040ea40738282075402dc07300b6065a039c0750126016c059823708de062c0d481ab030a1cd40c480b1248209d4071859525ce0d2c03989211fda046c063816108ad01ce1c08185031216540d580e90aea04ac0398e290dda30d40488cce80e702f434c807307be3c4a074caff02062bd2071c1ab030a09d40d49241046e4b9c06dc699017a142c0e28f12816301d45cc81ab19b206140c481a90e6a16541c781031462326c1208d3e80eb3544059806d03521cd41cb805b162215d469a8b97016608dc23780c9086e2ffc15591cd0756335c1a2838f026a1d3464c405b816602140a080b300de02140c28189035609d40a382370cae02ac143805b0fba1a6411f819d0216036c3d08d37173233642c9821700ea145c64d85bf0161036e059823716fa33fc064829f2582036462286a11ec9016e059823700de02140c281ab028e09d432b80e30376036406d805b1ec5038e059823700de02140c281ab028e09d432b80ab03123fb407486c120ce038c7b040e9816608dc0378085030a06ac0a382750cae02ac7f681891ec641a4071c5170162035406dc6350f42003206ac65701fe1abc35684db0c9a0f2c0f98606816334043d08d3e815713bc04b809d813a1b24367906e813b41143609042812f04fc07680b30fba1a640ee865b258207c419e824305e6006c96b825f057d0216037806d846e0db46844069874603242cb8157031d00de09d808502823ae432b8ebb0d9e1adc3608eaf1d7e3af43188ead006e3b0c08e84e100da3ad201bc6110cb6050475c822900d217f42ff8ec11d6600dc7554085816604ec04283331d6202ac3af809703760272055c0b3023a02763f980d91d2d025e09d81411d72145c04283331d6202cc1c386570eda1cd404b8349018249bc00f40978282195c3b687351d823ac475d80b301fa0d242d980c1113a373c8ad8821092e1f3c3be877f02c63af408581dd0796072a042c657018a3aea03ec34901820d2c1a1814100fa04ec8208517207e021432b8735208608842d983e707b6226c75782592075021609d904b02760d240608763208620cc062407d998e2ddc03ac335059900862f2802080d317ec210405f80be1af436690ec80bf438435b90e480b71b0435a8fcc809b0a94227404b839e338a021c0fd07e60224066403d8406049201dc185026100a60cb92d7012e0462013c2e502ba067a002c029004e011c059803d00760d3432a822d000a04fc11185fd11ba144c0db80170db6052c18b87350bf619fc0c381890292) (ReplayFast.packedGroup 6 0x692004c0e5001a036432b81ab0282000c0798009002a03ac0b190670d6e41aa00ac00309ba3d7c7e08fc50d6e0692004c185001a03640e980070282000c3b58197002a04340a782f30c3208a40048019078a133c0024015801a001c3b581ab1cda05e406c83f30cae050400184dd094a041c00a803f078a07e40ff80eb00ad00560c282290f26198c1b7400d8cae074c0a08829005d001600686350f42058a001c003000e00ea001c01501a6027c0018115000601bc0c5869f0266042c1c180890ba20292001c0031746000c0378005044a017c0534005800601bc5668bc3000a000c0658b55167e0a8410c804f048602641e987d710a2017c0188000800b11ec05c8032800702e4001802508f603240378005027a3084019c2ff0149001605c802500de00140198b2b00920e3c180403388f601bc2cb80c922622bc40d484cd0e6a2c1408188d915f500960028d6d18c601bc0d484cd16321cd46718575071e04d43a688d91945001605c805f000203446b6866b00de0092001c003049a036435480b90556473403780050cd200943478266804b0144000816b06e900166f28f970d6a1b043638f991f2a3e4407180fd01e623f41cb818101660b62001c0b9017a0bd406d82ab026a016406480031f2e2234822400381b60aac01280bd01722534001805f0002033c12e8033000a0bf457d40db83521d3c3a98181072e19a415583ab048a0d142de81bd03c207ec1b488db18fd02f605e86690352062c266874f18820c6c0a640b98d920a4c14c80b9084a036c05ec06f0352062c266874f160a338c620814d04ba02f205cc29305321b2405c8b3f01b72d5446c806f16ce2b345e18ba306fa013c07380bd9072000205cc293050e02e402ccd6d18c60e5446c806f1946016458c40b98d7e374c06485970fc61eec67a80a580be000204fc01501a61334100809f00be00760d3819b031a0c0c09a80510002007407b80a501720a345fa40b9800201440c6813501721e840e78d6d18fe03dc0bf829f013205c205ccd1501ee034404c80f1189d00760cd81a7031a0a6c05c81931a56006c458809901e9005605b8131002a04540c684cd0271005602f80ad003a066433d868d002a148c0b28175011a05e46f08195099a036c05e825a81b7054c10e80da803b133402f80ad017206b48da860b02f60564046816703a200740ed80d9021213d417d81a31f323e4c7aa86b702ae3e541ff8e98835b02e488c80a708c2393c69a8c0516320edc0468c62814f2e8c5cb8b3f014e2b320b6c08502190446003819681cf0c2483c8354808b15d43bc816d02220fb420780e7077a084a01cd1d9008900160028038827f04fc73e409f800a027a03ec00500f9038e00280e280af001402b41a7800a0922036c00500d90696002827e819f001406741a3800a04fc1234051800a01420d0c13f03ed067e0028312833700141914193800a10d20c8c0051169063e00290a0812b04fc04a418d800a0c1206bc00501ad062609f8204830f001428a4185800a37120c0c00503e102e600280b882e300140b8417f800a06820bec0050aa105ee0028e5a82f300147be4177800a17020bac13f061505be00285e882cf04fc16e4165800a25920b1c0050fe5058600291ea82bb0014532415b800a293a0acc00524a900ce002803282a304fc17b405d800a01720a7c13f2495052600292c0828b00140cd4139800a33e2099c0051b1d04be09f879a824f001434c4125800a20da091c005187d04860028cfa823700146634119800a35da08bc005170d04560028bbe82270014626410f800a349a060c0050181043609f855e821700145934109800a0aca082c005046d03ee0028d2881eb001468a8d27171200c48b98dd281670e5c15182d0803b04fc24c81430ed6065c2af91b50cba144200ac13f0932056c05680150166172c00e8d8881e322c400d40ef828245fa075c1370219036e057846281af082c34e40cf82b605da066c1410ee5031e0a08360817b03b48aa404387de010a059c15b083d011e0238122815f02b42e7409187ca06ea047c00519c102260028d68810b1be4099406982861342029c1410ed900fe0a08774807b05043bb4039800e00f4595803f059600f408780070d3a04940bf87d70f8e014c15d82e701f2001c165810f014604941df811b007202f461082991df900e600382cb023631fc11280391fd1014e0038d8f02fe1f443f28001090240540499019178601a46b6403f807a001c6bd403d800e00f401f857500a602bc04280010cd6087c8e68ce8810b0b2c1ab82e680a715d435d87d710a2001c00083551aad00fe01e8007163900f601e87090226001c165869d024a00fc80e91cd0d3100fe01f803d239a095201fc03d0e120df404381d6807b001c01e8b05051200043358cf8807b15b4384811306fa001c27b8331056e0004711866b164d001e1a581ab0112061409f8141040a00f400380d9024202cc8ea8143035601bc0d4864d03160e5c39f82290456195c120869f0cc61ddc000803f009a1fcc006866b00a605f4925404d827e050c0428dd90986492a01fc0d30276013409b8ac10b2604345bd866511f500f600381410122062a003c1410cae1dd49208185027e050410286570eee001c066803f010622f43ba806f097e00f48f992151b9212940478268807b)))) (q (q (ReplayFast.packedGroup 6 0x1c07e8d08800f000c0028d150b26043c06891d3189e1a7c0dd40058282000c26e8657000a03fc52d81bb0d5a002430280c7001a0b8c00380ed0286003c094917e800f195c00281bb0d5a0024063800d05c6074c07f85ff24ea0cb400184dd028218140508603023a1cd40d58051000e1dac00581bd03e607e4080840900320054055815b0182011c03e926f052a045a006c00501fe00243028603000e072c00680110ed6002a008c0050376000c26e8657028203fc004860501e60282007c0050012195c0dd86ad03f2031a005c0050376000c26e865701fe002430286ad018e296c0e9810d0c320044005400d8cae00140dd86ad0012031c07f8605023a296c00184dd225a004c005c1f901dd002600281bb023a0e7452d80ff0012195c0d581d3000e050400184dd022203b40b9842b038e000400680e50016003c30085fb0e3a490c00d802103fa01dc012810d225a4a6401140258006137400281bb0282044407681c7023a296c0d5800f2486001c0e9842b001a03941ce802103fa01dc07f85fb0c020024000865711fa008e0118040804305cc076800309ba021405f8094801f074c00281bb0222050400580e5000e06ac215800d01da071c1ce80ff0cae00f4010860707b60fcc013800f04d60d2401240278282044407681c70cae001407f803d0042181c1f9832d000600240e985170376002c00f80e5000e06ac215800d023a1cd407480270d82056c0c88e83056a0cf2010c14101da071c002842b02e606ec1ce81d3000e000c26e8097024e09ac00d823f25be0672005c42b02e60e7407f86570356050404883cb00d2135c303849d023e05dc093400581ca195c005803d000e000c01780290212079c0f981ff044a0654015813b006e01fc06c80051ec23d447a98611004100ae01581d30016001c014819500020a1c32b803d06920cb40d58003006232246728ccb1886164c1b885f101960d3c2dc40318056074c0058007032a00040d587a1198230cc0688b6a8057074c0058029032a000414381ab00a200ac09281210246023c05180cb09a900ae32b800b007a0d240608029050e000c0298735065a001c9378833022d00a60058657007a0d2402987450356001c0158195005203040188033006a031407d80a9022641cc065877f1ec203748378149025d00d6005865700a61cd40018daf02dd00ce091828f023500c60d5800700061374036402980060a6c1498029027630ca015c1d30016195c0298745007a0144001807d002a00a604e814909dd00560d58007032a0032005c0e50cae06ac003800309ba00540568203053a1c5c38a870b0052074401587450ebe0664153867b027e042400581c31ce100a600a8717034200240a0800300521d7c038819901ba1b1428b80bb078900a632b80af007d008e011904d02be3f5a011c02302be42dc307904e8047019c2148fde802b005400486570356001c0a0800309ba03640028029004602c43af834901ae01c41e2814306ce0f6c313800d07c63da47b08f591ea6053c30d90b7010a3d0a011c007000a036400a80090cae06ac0a0803f0f26017433180310102020c0118073001a12ac026817c8063005432b803f00ba198c3c9874501b2001c002802903a6063c00081ab00061374107820d021208ec0dc817d0392010c0778013019a0dbc6dc92eb1bd100a632b81ab03a601440a0800309ba4bcc7368629078a126c20492430085005632b81ab03a601440038141000613740e8875f01b2001400a92f31cde126c0218408802b001c00280d903a21d7c3a286570356050400184dd002a02040ea9167001a010c7b08f591eb63d4c7b28f5700c61adc03c833321550056003800501b207443af87050cae06ac107820d050e042411d81af047a06e406f815d01820b540628f871f49002632b80070006137400492f3005245a40358033037600543af820f041a042411e8199000a00c200ac0330376000c26e80090052094400c86570356001c0a08195000a0052019c00900061374014916900d6004c008825125e6195c0e98007028200cc07f86ad083200d401e802f0692065c0a2876b0036043463c8e730c16049c06a912c806b1d7c045403380521e4c004862b000e052401881ed000900c6004800309ba00a412880190cae06ac0a08f5f1f823f0c36081a48053002400c86570356001c0a0803503a2047406c86c5033200140068f5e8033000c26e843323620742004c111001206ec07f86570356074c003814100061374076842b038e0394000800d00520fcc00c905b00ca3fb47878097085241a2014d05f20ce183c2ee84090bfa180431b906920da22743bf86c122b6125a00cc0e50282001c0d580090856074c0068f5f0032000407681c702e606ec1ce865707e6416c01481831e1e0384214904120d209ac0c7802525be00f2014c14101da071c1f9807b01ca001c0d58009085600347af8019023a000c014832d0ebe05a405a87cb003e1f9442380608053195c0a0800903761ab40638028801b000c26e800c8053419c82f905b20a63f6c202902c804b1efc18c4019828203fc32b800701220f2c0e592cd0812020401440098356001c0a0800309ba002406c811123b2039400c400981b2050432b8009081206ac0e98007000613740728197007200660028f5f001b107409b813b04fa) (ReplayFast.packedGroup 4 0x1406491250fc61f843dd87b9001a474c00081890016144c0d487351cbe016c23d8118801b002434f818a801705540c44009832e001e037800500122e8c08a847b000e000c26e800b034e02340e680d9028e00b40064009800e00140378009021e06341c58139000a000c0a587351462055408c40098006002426e800f224a1f843dc8137000e11ec289806f019216540028155033e124c72f84eb0e6a0f3c08e814b01b2051c00e80fd00a9003e003800908f6000c06484dd011a073406c8147026e00360498f5c80130014044806f001a3452003c0ed000a01bc0e38007001202245d1800d860602340e6804b18c5002603780ed038e001c002800309ba002c00481a7022a182c8da81ed053602340e680dd005a051c4668f551eae0584190835e8013002420d841100de002c001859301da071c003846f000a137471b81370fc61eec235869f001a1adc00b81510376051c00e888101b2026c7b0400d8d3e01bc002818d002e04e2004c0ed038e002407e81048013002403780ed038e001c14d800b0006164c2378173000a13740068e3707161f8c4e687bb013203f42358075081e182c0b6835e801b03b40e3800501fa2e5a005c00503b6032404681a6801303b40e3869f0d4203f400281bb18ad001e002800308ee2e2436887e30f76)) (q (ReplayFast.packedGroup 2 0x61c1c180e6801f00340028ba2801b000c26e8009000e00142ca8137001a02246b68b19070606a439a812b1aae003c3e887d70fca1ff421f88a10da20a141ac8c630186002c0008235180a3fa418a8992801f00140018009000e2c641c181370b2a06a439a812b1aae3dd40058d34801b000c00481370b2a) (q (ReplayFast.packedGroup 1 0x3c2c9800b01fa007c28e808702561f443ea80f9025a00b44338339136e3b143188044800f0034003800515990006000800f001a001c0028bc3159a) (ReplayFast.packedGroup 0 0x480b7000e00140068bc30706000c26e800903521cd40c583970002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33107 : (runProg 6 (evenMask 217) (s33107,get4 s33107 0) p33107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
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
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h8 h12 h60 h64 h72 h76 h79 h80 h84 h94 h100 h103 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33107 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,Z7235,(R u1 Z3 1)⟩,⟨(R u84 Z1033 84),(R Z4504 u60 60),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u100 Z1864 100),(R Z5483 u103 103),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2556 113),Z6190,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3741,Z7495,(R u100 (R u84 Z177 84) 100)⟩,⟨Z1197,Z4667,Z1197,Z1197⟩,⟨(R u8 Z2046 8),Z5592,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2772,Z6614,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z441 65),Z4166,Z7716,(R u65 Z441 65)⟩,⟨Z1380,Z5132,Z1380,Z1380⟩,⟨Z2231,Z5718,Z2231,Z2231⟩,⟨(R u113 Z2939 113),Z6907,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z695 u16 16),Z4356,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5261 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2361 109),Z5855,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3170 64),Z7096,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,Z7307,(R u65 Z32 65)⟩,⟨(R u93 Z1083 93),Z4538,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1931,(R Z5506 u60 60),Z1931,Z1931⟩,⟨(R u113 Z2603 113),Z6350,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3799,Z7520,(R u8 Z261 8)⟩,⟨Z1229,(R Z4699 u60 60),Z1229,Z1229⟩,⟨(R u109 Z2122 109),(R Z5628 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2797,Z6748,Z2797,Z2797⟩⟩,⟨⟨(R Z506 u76 76),(R Z4200 u79 79),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1407,Z5179,Z1407,Z1407⟩,⟨(R u100 Z2270 100),Z5741,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z2989,Z6974,Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4392 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1624 64),(R (R Z5288 u79 79) u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u64 Z2441 64),Z5978,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨(R u64 Z3279 64),Z7120,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,Z7336,(R u65 Z66 65)⟩,⟨Z1140,Z4604,Z1140,Z1140⟩,⟨Z1969,(R Z5529 u60 60),Z1969,Z1969⟩,⟨(R u100 Z2662 100),Z6434,(R u100 Z2662 100),(R u100 Z2662 100)⟩⟩,⟨⟨(R Z299 u72 72),Z3874,Z7547,(R Z299 u72 72)⟩,⟨(R u93 Z1287 93),(R Z5061 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2165,(R Z5655 u103 103),Z2165,Z2165⟩,⟨(R u64 Z2851 64),Z6776,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z558,(R Z4226 u79 79),Z558,Z558⟩,⟨Z1446,(R Z5220 u79 79),Z1446,Z1446⟩,⟨(R u45 Z2304 45),Z5803,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3028,Z7027,Z3028,Z3028⟩⟩,⟨⟨Z927,Z4423,Z927,Z927⟩,⟨(R Z1735 u36 36),(R Z5308 u79 79),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2507 113),Z6050,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3366,Z7152,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3691,Z7370,(R u1 Z103 1)⟩,⟨Z1171,(R Z4634 u103 103),Z1171,Z1171⟩,⟨Z1995,(R Z5562 u103 103),Z1995,Z1995⟩,⟨(R u113 Z2719 113),Z6522,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4136,Z7661,(R u8 Z356 8)⟩,⟨Z1343,Z5098,Z1343,Z1343⟩,⟨Z2197,(R Z5683 u103 103),Z2197,Z2197⟩,⟨Z2876,Z6864,Z2876,Z2876⟩⟩,⟨⟨(R u12 Z585 12),(R Z4247 u79 79),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1483 29),(R Z5241 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,(R Z5826 u103 103),Z2329,Z2329⟩,⟨Z3086,Z7062,Z3086,Z3086⟩⟩,⟨⟨(R u84 Z1017 84),Z4464,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u100 Z1848 100),Z5441,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2524 49),Z6115,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3463,Z7185,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3543,Z7241,(R u65 Z20 65)⟩,⟨(R u84 Z1037 84),Z4518,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u100 Z1868 100),Z5489,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2575,Z6214,Z2575,Z2575⟩⟩,⟨⟨Z218,Z3760,Z7502,Z218⟩,⟨Z1203,Z4679,Z1203,Z1203⟩,⟨(R u100 Z2068 100),Z5596,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2776,Z6678,Z2776,Z2776⟩⟩,⟨⟨Z455,Z4176,Z7739,Z455⟩,⟨Z1385,(R Z5157 u103 103),Z1385,Z1385⟩,⟨Z2237,(R Z5722 u60 60),Z2237,Z2237⟩,⟨Z2965,Z6920,Z2965,Z2965⟩⟩,⟨⟨Z715,Z4362,Z715,Z715⟩,⟨(R u29 Z1555 29),(R (R Z5265 u60 60) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2365 109),(R Z5863 u60 60),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R (R (R Z3206 u94 94) u125 125) u128 128),Z7103,(R (R (R Z3206 u94 94) u125 125) u128 128),(R (R (R Z3206 u94 94) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3594,Z7311,(R u1 Z37 1)⟩,⟨Z1107,(R Z4543 u60 60),Z1107,Z1107⟩,⟨Z1943,Z5514,Z1943,Z1943⟩,⟨(R u113 Z2614 113),Z6366,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z281,Z3818,Z7525,Z281⟩,⟨Z1236,(R Z4710 u60 60),Z1236,Z1236⟩,⟨Z2138,Z5634,Z2138,Z2138⟩,⟨Z2820,Z6757,Z2820,Z2820⟩⟩,⟨⟨Z510,(R Z4206 u79 79),Z510,Z510⟩,⟨Z1411,Z5188,Z1411,Z1411⟩,⟨(R u100 Z2276 100),Z5748,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z2993,Z6987,Z2993,Z2993⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4401,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1649 80),(R Z5293 u79 79),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2470 80),Z5994,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 (R (R Z3286 u60 60) u63 63) 64),Z7124,(R u64 (R (R Z3286 u60 60) u63 63) 64),(R u64 (R (R Z3286 u60 60) u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,Z7340,(R u65 Z70 65)⟩,⟨(R Z1146 u94 94),(R Z4611 u60 60),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1974,Z5535,Z1974,Z1974⟩,⟨(R u100 Z2666 100),Z6454,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R u8 Z309 8),Z3878,Z7588,(R u8 Z309 8)⟩,⟨Z1304,(R Z5067 u79 79),Z1304,Z1304⟩,⟨Z2177,(R Z5660 u60 60),Z2177,Z2177⟩,⟨(R u64 Z2855 64),Z6821,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4231 u79 79),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u84 Z1454 84),(R Z5226 u79 79),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2312 45),(R Z5808 u60 60),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u127 Z3032 127),Z7042,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z954,(R Z4438 u103 103),Z954,Z954⟩,⟨(R u100 Z1750 100),(R Z5423 u103 103),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2511 113),Z6066,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3399,Z7156,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3712,Z7378,(R u65 Z117 65)⟩,⟨Z1175,(R (R Z4639 u60 60) u103 103),Z1175,Z1175⟩,⟨Z2000,(R Z5569 u60 60),Z2000,Z2000⟩,⟨Z2734,Z6538,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z363 8),Z4144,Z7670,(R u8 Z363 8)⟩,⟨Z1353,Z5103,Z1353,Z1353⟩,⟨Z2210,Z5689,Z2210,Z2210⟩,⟨(R Z2887 u128 128),Z6874,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4318,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1493 93),(R Z5245 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),(R (R Z5832 u60 60) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3093,Z7066,Z3093,Z3093⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4482 u103 103),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u100 Z1852 100),Z5450,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2528 49),Z6130,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3488,Z7205,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3561,Z7266,(R u65 Z24 65)⟩,⟨(R u84 Z1041 84),(R Z4523 u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u45 Z1873 45),Z5495,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2579 49),Z6247,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,Z7506,(R u65 Z232 65)⟩,⟨Z1210,(R Z4684 u60 60),Z1210,Z1210⟩,⟨Z2083,Z5618,Z2083,Z2083⟩,⟨Z2780,Z6720,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z472 12),Z4182,Z7800,(R u12 Z472 12)⟩,⟨Z1393,(R Z5162 u60 60),Z1393,Z1393⟩,⟨Z2241,(R Z5727 u103 103),Z2241,Z2241⟩,⟨Z2978,Z6926,Z2978,Z2978⟩⟩,⟨⟨(R Z747 u16 16),Z4374,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5279 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2386 45),Z5883,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u127 Z3254 127),Z7110,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,Z7318,(R u1 Z42 1)⟩,⟨Z1116,Z4548,Z1116,Z1116⟩,⟨Z1949,Z5519,Z1949,Z1949⟩,⟨Z2628,Z6382,Z2628,Z2628⟩⟩,⟨⟨Z291,Z3850,Z7534,Z291⟩,⟨(R u84 Z1245 84),Z4715,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2154,Z5639,Z2154,Z2154⟩,⟨(R Z2836 u103 103),Z6768,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z515 12),(R Z4211 u79 79),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u12 Z1416 12),(R Z5210 u79 79),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u100 Z2285 100),(R Z5791 u103 103),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z2997,Z7009,Z2997,Z2997⟩⟩,⟨⟨Z901,Z4407,Z901,Z901⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5298 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2482 u128 128),Z6010,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3319,Z7137,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,Z7345,(R u1 Z89 1)⟩,⟨Z1151,(R Z4622 u103 103),Z1151,Z1151⟩,⟨Z1980,Z5553,Z1980,Z1980⟩,⟨(R u100 Z2671 100),Z6470,(R u100 Z2671 100),(R u100 Z2671 100)⟩⟩,⟨⟨Z320,Z3889,Z7636,Z320⟩,⟨Z1327,Z5089,Z1327,Z1327⟩,⟨Z2183,Z5674,Z2183,Z2183⟩,⟨Z2859,Z6825,Z2859,Z2859⟩⟩,⟨⟨(R u12 Z568 12),(R Z4235 u79 79),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1469 29),(R Z5230 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),(R Z5814 u60 60),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u127 Z3038 127),Z7054,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u84 Z967 84),Z4446,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1786 u36 36),Z5427,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2515 113),Z6082,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3451,Z7163,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,Z7384,(R u65 Z127 65)⟩,⟨Z1186,(R Z4644 u103 103),Z1186,Z1186⟩,⟨Z2032,(R Z5574 u60 60),Z2032,Z2032⟩,⟨Z2754,Z6554,Z2754,Z2754⟩⟩,⟨⟨(R u8 Z372 8),Z4154,Z7688,(R u8 Z372 8)⟩,⟨(R Z1358 u94 94),(R Z5112 u60 60),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2214,(R Z5695 u60 60),Z2214,Z2214⟩,⟨(R Z2892 u128 128),Z6890,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4336,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1501 29),(R Z5251 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),(R Z5840 u60 60),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3101 u128 128),Z7085,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u84 Z1025 84),Z4490,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u100 Z1856 100),Z5458,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u49 Z2532 49),Z6139,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3498,Z7209,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3568,Z7275,(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),Z4530,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1920 u103 103),(R Z5500 u60 60),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2589 49),Z6254,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,Z3793,Z7513,Z247⟩,⟨(R u8 Z1217 8),Z4694,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u109 Z2110 109),(R Z5622 u60 60),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2784,Z6736,Z2784,Z2784⟩⟩,⟨⟨Z492,(R Z4195 u79 79),Z492,Z492⟩,⟨Z1400,(R (R Z5169 u60 60) u103 103),Z1400,Z1400⟩,⟨(R u12 Z2249 12),Z5734,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2985,Z6950,Z2985,Z2985⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4380,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1590 93),(R Z5283 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),Z5958,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7114,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,Z7332,(R u65 Z62 65)⟩,⟨Z1131,Z4594,Z1131,Z1131⟩,⟨Z1960,Z5525,Z1960,Z1960⟩,⟨(R (R (R Z2653 u20 20) u36 36) u60 60),Z6414,(R (R (R Z2653 u20 20) u36 36) u60 60),(R (R (R Z2653 u20 20) u36 36) u60 60)⟩⟩,⟨⟨(R Z295 u72 72),Z3861,Z7542,(R Z295 u72 72)⟩,⟨(R u29 Z1267 29),(R Z4724 u60 60),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2159,(R Z5644 u60 60),Z2159,Z2159⟩,⟨Z2846,Z6772,Z2846,Z2846⟩⟩,⟨⟨(R u12 Z520 12),(R Z4220 u79 79),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1440,(R Z5216 u79 79),Z1440,Z1440⟩,⟨(R u45 Z2299 45),Z5796,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3020 u60 60) u63 63),Z7017,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨(R u84 Z920 84),Z4414,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5303 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2500 49),Z6030,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3333,Z7146,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3682,Z7351,(R u1 Z99 1)⟩,⟨Z1158,(R Z4627 u103 103),Z1158,Z1158⟩,⟨Z1987,Z5557,Z1987,Z1987⟩,⟨Z2705,Z6486,Z2705,Z2705⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z4124 u79 79),Z7652,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1335,(R Z5094 u103 103),Z1335,Z1335⟩,⟨Z2187,Z5678,Z2187,Z2187⟩,⟨Z2869,Z6856,Z2869,Z2869⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4242 u60 60) u79 79),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1474 29),(R Z5235 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),(R Z5821 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3049,Z7058,Z3049,Z3049⟩⟩,⟨⟨(R u84 Z971 84),Z4455,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1817 u103 103),Z5436,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2519 113),Z6106,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3456,Z7180,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z139,Z3735,Z7491,Z139⟩,⟨Z1193,Z4658,Z1193,Z1193⟩,⟨(R u8 Z2039 8),Z5579,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2768,Z6586,Z2768,Z2768⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4159 u103 103),Z7703,(R (R u8 Z378 8) u16 16)⟩,⟨Z1368,Z5123,Z1368,Z1368⟩,⟨Z2224,(R Z5702 u60 60),Z2224,Z2224⟩,⟨(R u113 Z2927 113),Z6901,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z671,Z4347,Z671,Z671⟩,⟨(R u29 Z1505 29),(R (R Z5255 u60 60) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),Z5848,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7089,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z1029 84),Z4498,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u100 Z1860 100),Z5475,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2552 113),Z6154,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3527,Z7227,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3538,Z7238,(R u1 Z11 1)⟩,⟨(R u84 Z1034 84),Z4506,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u100 Z1865 100),(R Z5484 u103 103),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u113 Z2557 113),Z6194,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3756,Z7496,(R u100 (R u84 Z183 84) 100)⟩,⟨Z1198,Z4668,Z1198,Z1198⟩,⟨(R u8 Z2050 8),Z5593,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2773,Z6634,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z446 65),Z4167,Z7718,(R u65 Z446 65)⟩,⟨Z1381,Z5134,Z1381,Z1381⟩,⟨Z2233,Z5719,Z2233,Z2233⟩,⟨(R Z2942 u125 125),Z6909,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4358 u60 60),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1510 29),(R Z5262 u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2362 109),(R Z5857 u60 60),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3171 64),Z7099,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,Z7308,(R u65 Z34 65)⟩,⟨Z1091,Z4539,Z1091,Z1091⟩,⟨Z1936,Z5510,Z1936,Z1936⟩,⟨(R u113 Z2605 113),Z6354,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3800,Z7522,(R u8 Z262 8)⟩,⟨Z1231,(R Z4700 u60 60),Z1231,Z1231⟩,⟨(R u109 Z2128 109),(R (R Z5629 u60 60) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2809 u63 63),Z6752,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4202 u79 79),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1408,(R Z5180 u60 60),Z1408,Z1408⟩,⟨Z2271,(R Z5744 u60 60),Z2271,Z2271⟩,⟨Z2990,Z6975,Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4394,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1627 u16 16),(R (R (R Z5289 u60 60) u79 79) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u64 Z2452 64),Z5982,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 Z3280 64),Z7121,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,Z7337,(R u65 Z67 65)⟩,⟨(R Z1142 u94 94),Z4606,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1971,Z5530,Z1971,Z1971⟩,⟨(R u84 Z2663 84),Z6449,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z300,Z3875,Z7567,Z300⟩,⟨(R u93 Z1292 93),(R Z5064 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2172,Z5657,Z2172,Z2172⟩,⟨Z2852,Z6777,Z2852,Z2852⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4227 u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u84 Z1448 84),(R Z5222 u79 79),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2306 45),(R Z5804 u60 60),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3029,Z7037,Z3029,Z3029⟩⟩,⟨⟨Z934,Z4426,Z934,Z934⟩,⟨(R Z1736 u36 36),(R (R Z5310 u60 60) u79 79),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2508 113),Z6054,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3392,Z7153,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,Z7371,(R u1 Z104 1)⟩,⟨Z1172,(R Z4635 u103 103),Z1172,Z1172⟩,⟨Z1996,(R (R Z5563 u60 60) u103 103),Z1996,Z1996⟩,⟨(R u113 Z2720 113),Z6526,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4138,Z7662,(R u8 Z357 8)⟩,⟨Z1347,(R Z5099 u60 60),Z1347,Z1347⟩,⟨Z2198,(R (R Z5684 u60 60) u103 103),Z2198,Z2198⟩,⟨Z2878,Z6866,Z2878,Z2878⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4248 u79 79),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1489 93),(R Z5242 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),(R Z5828 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3087,Z7063,Z3087,Z3087⟩⟩,⟨⟨(R u84 Z1018 84),Z4470,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u100 Z1849 100),Z5447,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2525 49),Z6118,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3464,Z7202,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,Z7243,(R u65 Z21 65)⟩,⟨(R u84 Z1038 84),Z4519,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u100 Z1869 100),Z5490,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u49 Z2576 49),Z6238,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3761,Z7503,(R u65 Z221 65)⟩,⟨(R u8 Z1204 8),Z4680,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2070,Z5603,Z2070,Z2070⟩,⟨Z2777,Z6713,Z2777,Z2777⟩⟩,⟨⟨Z459,(R Z4178 u60 60),Z7748,Z459⟩,⟨Z1386,Z5158,Z1386,Z1386⟩,⟨Z2238,Z5723,Z2238,Z2238⟩,⟨Z2973,Z6921,Z2973,Z2973⟩⟩,⟨⟨(R Z722 u94 94),Z4364,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u29 Z1556 29),(R Z5266 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2382,Z5864,Z2382,Z2382⟩,⟨(R (R (R Z3207 u94 94) u125 125) u128 128),Z7104,(R (R (R Z3207 u94 94) u125 125) u128 128),(R (R (R Z3207 u94 94) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,Z7312,(R u1 Z38 1)⟩,⟨Z1108,(R Z4544 u60 60),Z1108,Z1108⟩,⟨Z1945,Z5515,Z1945,Z1945⟩,⟨(R u113 Z2615 113),Z6369,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z282,Z3823,Z7531,Z282⟩,⟨(R u84 Z1238 84),(R Z4711 u60 60),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2145,(R Z5635 u60 60),Z2145,Z2145⟩,⟨(R u127 Z2822 127),Z6765,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4207 u79 79),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1412,(R Z5190 u60 60),Z1412,Z1412⟩,⟨(R u100 Z2279 100),(R Z5750 u60 60),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z2994,Z6993,Z2994,Z2994⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4402,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5294 u79 79),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u80 Z2474 80),Z5998,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u64 (R (R Z3289 u60 60) u63 63) 64),Z7125,(R u64 (R (R Z3289 u60 60) u63 63) 64),(R u64 (R (R Z3289 u60 60) u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,Z7341,(R u65 Z71 65)⟩,⟨(R Z1147 u94 94),(R Z4612 u60 60),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1975,Z5536,Z1975,Z1975⟩,⟨(R u84 Z2667 84),Z6458,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u8 Z310 8),Z3879,Z7633,(R u8 Z310 8)⟩,⟨Z1307,(R Z5068 u79 79),Z1307,Z1307⟩,⟨Z2178,Z5661,Z2178,Z2178⟩,⟨Z2856,Z6822,Z2856,Z2856⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4232 u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u84 Z1457 84),(R (R Z5227 u79 79) u103 103),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2313 109),Z5809,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3034,Z7045,Z3034,Z3034⟩⟩,⟨⟨(R Z958 u20 20),(R Z4439 u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u100 Z1752 100),Z5424,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2512 113),Z6070,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3432,Z7158,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3715,Z7379,(R u65 Z118 65)⟩,⟨Z1178,(R (R Z4640 u60 60) u103 103),Z1178,Z1178⟩,⟨Z2001,Z5570,Z2001,Z2001⟩,⟨Z2748,Z6542,Z2748,Z2748⟩⟩,⟨⟨(R u8 Z365 8),Z4146,Z7671,(R u8 Z365 8)⟩,⟨(R Z1354 u94 94),(R Z5107 u103 103),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2211,(R Z5690 u60 60),Z2211,Z2211⟩,⟨(R Z2888 u128 128),Z6885,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z618,Z4326,Z618,Z618⟩,⟨(R u93 Z1494 93),(R Z5247 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),(R Z5833 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3094,Z7082,Z3094,Z3094⟩⟩,⟨⟨(R u84 Z1022 84),(R Z4483 u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u100 Z1853 100),(R Z5451 u60 60),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2529 49),Z6134,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3489,Z7206,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,Z7267,(R u65 Z25 65)⟩,⟨Z1042,(R Z4524 u103 103),Z1042,Z1042⟩,⟨(R u109 Z1905 109),(R Z5496 u60 60),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2586 49),Z6249,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,Z7509,(R u65 Z233 65)⟩,⟨(R u8 Z1211 8),Z4686,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u45 Z2084 45),Z5619,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2781,Z6723,Z2781,Z2781⟩⟩,⟨⟨(R u12 Z475 12),Z4183,Z7803,(R u12 Z475 12)⟩,⟨Z1394,Z5163,Z1394,Z1394⟩,⟨Z2242,(R Z5728 u103 103),Z2242,Z2242⟩,⟨Z2979,Z6927,Z2979,Z2979⟩⟩,⟨⟨(R Z748 u16 16),Z4376,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1580 93),(R Z5280 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2393 45),Z5907,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u127 Z3255 127),Z7111,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,Z7320,(R u1 Z43 1)⟩,⟨Z1117,(R Z4590 u103 103),Z1117,Z1117⟩,⟨Z1953,Z5521,Z1953,Z1953⟩,⟨(R (R Z2650 u20 20) u60 60),Z6402,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z292,Z3854,Z7539,Z292⟩,⟨(R Z1251 u72 72),Z4716,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2156,(R Z5640 u60 60),Z2156,Z2156⟩,⟨Z2840,Z6769,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z516 12),(R Z4212 u79 79),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u12 Z1419 12),(R Z5211 u79 79),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2291 u76 76),(R Z5792 u103 103),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2998,Z7010,Z2998,Z2998⟩⟩,⟨⟨(R Z906 u20 20),(R Z4410 u60 60),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5299 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),Z6014,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3320,Z7138,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3677,Z7346,(R u1 Z90 1)⟩,⟨Z1153,(R Z4623 u103 103),Z1153,Z1153⟩,⟨Z1982,Z5554,Z1982,Z1982⟩,⟨(R u84 Z2672 84),Z6474,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3890,Z7637,(R (R Z347 u72 72) u79 79)⟩,⟨Z1328,Z5090,Z1328,Z1328⟩,⟨Z2184,Z5675,Z2184,Z2184⟩,⟨(R u64 Z2860 64),Z6831,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4238 u79 79),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1470 29),(R Z5231 u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),(R Z5818 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u127 Z3042 127),Z7055,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u84 Z968 84),Z4447,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1788 u36 36),(R Z5428 u60 60),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2516 113),Z6090,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3452,Z7176,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3724,Z7385,(R u65 Z128 65)⟩,⟨Z1187,Z4651,Z1187,Z1187⟩,⟨Z2033,Z5575,Z2033,Z2033⟩,⟨Z2762,Z6570,Z2762,Z2762⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4155,Z7689,(R (R u8 Z374 8) u16 16)⟩,⟨(R Z1359 u94 94),Z5113,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2215,Z5696,Z2215,Z2215⟩,⟨Z2893,Z6892,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4338 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),(R Z5252 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2338 45),Z5843,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3102,Z7086,Z3102,Z3102⟩⟩,⟨⟨(R u84 Z1026 84),Z4491,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u100 Z1857 100),Z5460,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2549 113),Z6142,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3500,Z7213,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3572,Z7278,(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),Z4531,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,Z5501,Z1924,Z1924⟩,⟨(R u49 Z2590 49),Z6266,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3794,Z7514,(R u8 Z250 8)⟩,⟨(R u8 Z1221 8),Z4695,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u109 Z2115 109),Z5623,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2785,Z6737,Z2785,Z2785⟩⟩,⟨⟨Z502,(R Z4196 u79 79),Z502,Z502⟩,⟨Z1403,Z5174,Z1403,Z1403⟩,⟨(R u12 Z2255 12),(R Z5735 u60 60),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2986,Z6951,Z2986,Z2986⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),Z4388,(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5285 u79 79) u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z5962,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7115,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,Z7333,(R u65 Z63 65)⟩,⟨Z1133,Z4595,Z1133,Z1133⟩,⟨Z1963,Z5526,Z1963,Z1963⟩,⟨(R (R (R Z2654 u20 20) u36 36) u60 60),Z6418,(R (R (R Z2654 u20 20) u36 36) u60 60),(R (R (R Z2654 u20 20) u36 36) u60 60)⟩⟩,⟨⟨(R Z296 u72 72),Z3866,Z7543,(R Z296 u72 72)⟩,⟨Z1278,(R Z5058 u79 79),Z1278,Z1278⟩,⟨Z2160,(R Z5647 u60 60),Z2160,Z2160⟩,⟨Z2847,Z6773,Z2847,Z2847⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4222 u79 79) u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u84 Z1441 84),(R Z5217 u79 79),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2300 45),Z5798,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3021 u60 60) u63 63),Z7019,(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨(R u84 Z921 84),Z4415,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5304 u60 60) u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2502 49),Z6034,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3335,Z7147,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,Z7355,(R u1 Z100 1)⟩,⟨Z1160,(R Z4628 u103 103),Z1160,Z1160⟩,⟨Z1989,(R Z5559 u103 103),Z1989,Z1989⟩,⟨(R u113 Z2708 113),Z6494,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4130,Z7653,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1336,Z5095,Z1336,Z1336⟩,⟨Z2188,(R Z5680 u103 103),Z2188,Z2188⟩,⟨Z2870,Z6857,Z2870,Z2870⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4243 u60 60) u79 79),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1476 29),(R Z5238 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2324 109),(R Z5823 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3080,Z7059,Z3080,Z3080⟩⟩,⟨⟨Z979,(R Z4459 u60 60),Z979,Z979⟩,⟨(R u100 Z1845 100),Z5438,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2521 113),Z6107,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3458,Z7181,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3737,Z7492,Z141⟩,⟨Z1194,Z4659,Z1194,Z1194⟩,⟨(R u8 Z2040 8),(R Z5581 u60 60),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2769,Z6602,Z2769,Z2769⟩⟩,⟨⟨Z406,(R Z4160 u103 103),Z7706,Z406⟩,⟨Z1369,(R Z5124 u60 60),Z1369,Z1369⟩,⟨Z2225,Z5703,Z2225,Z2225⟩,⟨(R u113 Z2928 113),Z6903,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z692 u16 16),Z4351,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5256 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2358 109),(R Z5850 u60 60),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7091,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u84 Z1030 84),Z4499,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u100 Z1861 100),Z5476,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u113 Z2553 113),Z6170,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3528,Z7230,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3540,Z7239,(R u1 Z18 1)⟩,⟨(R u84 Z1035 84),Z4507,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u100 Z1866 100),(R (R Z5485 u60 60) u103 103),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u113 Z2558 113),Z6202,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z194,Z3758,Z7497,Z194⟩,⟨Z1199,Z4675,Z1199,Z1199⟩,⟨(R Z2051 u36 36),Z5594,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2774,Z6654,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z447 65),Z4171,Z7724,(R u65 Z447 65)⟩,⟨Z1383,(R Z5135 u60 60),Z1383,Z1383⟩,⟨Z2235,Z5720,Z2235,Z2235⟩,⟨Z2946,Z6910,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z710 80),(R Z4359 u60 60),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1553,(R Z5263 u79 79),Z1553,Z1553⟩,⟨(R u109 Z2363 109),Z5858,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3183,Z7100,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z35,Z3589,Z7309,Z35⟩,⟨Z1095,Z4540,Z1095,Z1095⟩,⟨Z1937,Z5512,Z1937,Z1937⟩,⟨(R u113 Z2612 113),Z6358,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3808,Z7523,(R u8 Z263 8)⟩,⟨(R u84 Z1232 84),Z4702,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2133,(R Z5630 u103 103),Z2133,Z2133⟩,⟨(R u127 Z2815 127),Z6753,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4203 u79 79),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1409,Z5181,Z1409,Z1409⟩,⟨(R u100 Z2273 100),Z5745,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z2991,Z6982,Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4395,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1638 80),(R (R Z5290 u79 79) u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2457 u16 16),Z5986,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 Z3284 64),Z7122,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,Z7338,(R u65 Z68 65)⟩,⟨(R Z1143 u94 94),Z4607,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1972,Z5533,Z1972,Z1972⟩,⟨(R u100 (R u84 Z2664 84) 100),Z6450,(R u100 (R u84 Z2664 84) 100),(R u100 (R u84 Z2664 84) 100)⟩⟩,⟨⟨(R u8 Z303 8),Z3876,Z7570,(R u8 Z303 8)⟩,⟨(R u93 Z1293 93),(R (R Z5065 u79 79) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2174,Z5658,Z2174,Z2174⟩,⟨Z2853,Z6798,Z2853,Z2853⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4228 u79 79),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u84 Z1450 84),(R Z5223 u79 79),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2307 45),Z5805,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u127 Z3030 127),Z7039,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨Z936,Z4434,Z936,Z936⟩,⟨Z1737,Z5420,Z1737,Z1737⟩,⟨(R u113 Z2509 113),Z6058,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3393,Z7154,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,Z7372,(R u65 Z115 65)⟩,⟨Z1173,(R Z4636 u103 103),Z1173,Z1173⟩,⟨Z1998,(R Z5564 u103 103),Z1998,Z1998⟩,⟨(R u113 Z2726 113),Z6534,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4142,Z7663,(R u8 Z359 8)⟩,⟨Z1348,Z5100,Z1348,Z1348⟩,⟨Z2199,(R Z5685 u103 103),Z2199,Z2199⟩,⟨Z2879,Z6869,Z2879,Z2879⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4314,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1490 93),(R Z5243 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R (R Z5829 u60 60) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3088,Z7064,Z3088,Z3088⟩⟩,⟨⟨(R u84 Z1019 84),Z4471,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u100 Z1850 100),Z5448,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2526 49),Z6122,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3465,Z7203,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,Z7251,(R u65 Z22 65)⟩,⟨(R u84 Z1039 84),Z4520,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u100 Z1870 100),(R Z5491 u60 60),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u49 Z2577 49),Z6241,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,Z7504,(R u65 Z226 65)⟩,⟨Z1205,(R Z4682 u60 60),Z1205,Z1205⟩,⟨(R u100 Z2073 100),Z5604,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2778,Z6714,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z463 12),(R Z4179 u60 60),Z7797,(R u12 Z463 12)⟩,⟨Z1388,Z5159,Z1388,Z1388⟩,⟨Z2239,(R Z5725 u103 103),Z2239,Z2239⟩,⟨Z2975,Z6924,Z2975,Z2975⟩⟩,⟨⟨(R Z745 u16 16),Z4370,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5277 u79 79) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),(R Z5866 u60 60),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R (R Z3208 u94 94) u125 125) u128 128),Z7105,(R (R (R Z3208 u94 94) u125 125) u128 128),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,Z7313,(R u1 Z39 1)⟩,⟨Z1111,Z4546,Z1111,Z1111⟩,⟨Z1946,Z5517,Z1946,Z1946⟩,⟨(R u113 Z2616 113),Z6370,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z283,Z3826,Z7532,Z283⟩,⟨(R u84 Z1240 84),(R Z4712 u60 60),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2150,Z5636,Z2150,Z2150⟩,⟨(R u127 Z2828 127),Z6766,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z512,(R Z4208 u79 79),Z512,Z512⟩,⟨Z1413,(R Z5208 u79 79),Z1413,Z1413⟩,⟨Z2280,(R Z5789 u103 103),Z2280,Z2280⟩,⟨Z2995,Z7001,Z2995,Z2995⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4403,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5295 u60 60) u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2476 80),Z6002,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3317,Z7126,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z87,Z3672,Z7343,Z87⟩,⟨Z1148,Z4615,Z1148,Z1148⟩,⟨Z1976,Z5538,Z1976,Z1976⟩,⟨(R u84 Z2669 84),Z6462,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z314,Z3881,Z7634,Z314⟩,⟨Z1321,(R (R Z5070 u60 60) u79 79),Z1321,Z1321⟩,⟨Z2181,(R Z5672 u103 103),Z2181,Z2181⟩,⟨(R u64 Z2857 64),Z6823,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4233 u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R Z1462 u76 76),(R Z5228 u79 79),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2314 109),(R Z5811 u60 60),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3035,Z7046,Z3035,Z3035⟩⟩,⟨⟨(R Z959 u20 20),(R Z4440 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1763,Z5425,Z1763,Z1763⟩,⟨(R u113 Z2513 113),Z6074,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3434,Z7159,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,Z7380,(R u65 Z125 65)⟩,⟨Z1181,(R Z4642 u103 103),Z1181,Z1181⟩,⟨Z2003,Z5572,Z2003,Z2003⟩,⟨Z2749,Z6546,Z2749,Z2749⟩⟩,⟨⟨(R u8 Z366 8),Z4147,Z7674,(R u8 Z366 8)⟩,⟨(R Z1355 u94 94),Z5109,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2212,Z5693,Z2212,Z2212⟩,⟨(R Z2890 u128 128),Z6887,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4328,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),(R Z5249 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2335 45),(R (R Z5835 u60 60) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3099 u128 128),Z7083,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4484 u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u100 Z1854 100),Z5452,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2530 49),Z6137,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3495,Z7207,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,Z7269,(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),Z4526,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),Z5497,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2587 49),Z6250,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3767,Z7510,(R u65 Z239 65)⟩,⟨(R u8 Z1215 8),Z4687,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u45 Z2089 45),Z5620,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2782,Z6724,Z2782,Z2782⟩⟩,⟨⟨Z478,Z4184,Z7804,Z478⟩,⟨Z1395,(R Z5166 u103 103),Z1395,Z1395⟩,⟨Z2243,(R (R Z5729 u60 60) u103 103),Z2243,Z2243⟩,⟨Z2983,Z6946,Z2983,Z2983⟩⟩,⟨⟨(R u80 Z819 80),Z4378,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1581 93),(R Z5281 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),Z5935,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7112,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,Z7325,(R u1 Z44 1)⟩,⟨Z1119,(R Z4591 u103 103),Z1119,Z1119⟩,⟨Z1954,Z5523,Z1954,Z1954⟩,⟨(R (R Z2651 u20 20) u36 36),Z6406,(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨Z293,Z3856,Z7540,Z293⟩,⟨Z1254,(R Z4722 u60 60),Z1254,Z1254⟩,⟨Z2157,Z5641,Z2157,Z2157⟩,⟨(R u64 Z2842 64),Z6770,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4218 u79 79),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u12 Z1425 12),(R Z5213 u79 79),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2297 45),(R (R Z5793 u60 60) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2999,Z7011,Z2999,Z2999⟩⟩,⟨⟨(R Z907 u20 20),(R Z4411 u60 60),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5300 u60 60) u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2492 49),Z6018,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3325,Z7143,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3679,Z7347,(R u1 Z91 1)⟩,⟨Z1154,(R Z4624 u103 103),Z1154,Z1154⟩,⟨Z1983,Z5555,Z1983,Z1983⟩,⟨(R u100 (R u84 Z2673 84) 100),Z6478,(R u100 (R u84 Z2673 84) 100),(R u100 (R u84 Z2673 84) 100)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4122 u79 79),Z7638,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1329,Z5091,Z1329,Z1329⟩,⟨Z2185,Z5676,Z2185,Z2185⟩,⟨Z2863,Z6832,Z2863,Z2863⟩⟩,⟨⟨(R u12 Z573 12),(R Z4239 u79 79),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1472 29),(R (R Z5232 u60 60) u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2319 109),(R Z5819 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u127 Z3043 127),Z7056,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u84 Z969 84),Z4451,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1789 u36 36),Z5429,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2517 113),Z6102,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3454,Z7177,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3729,Z7489,(R u65 Z129 65)⟩,⟨Z1190,Z4652,Z1190,Z1190⟩,⟨(R u8 Z2034 8),Z5577,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2763,Z6578,Z2763,Z2763⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4156,Z7692,(R (R u8 Z375 8) u16 16)⟩,⟨Z1360,Z5118,Z1360,Z1360⟩,⟨Z2218,Z5698,Z2218,Z2218⟩,⟨(R u49 Z2895 49),Z6893,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4340 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1503 29),(R Z5253 u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2339 45),(R Z5844 u60 60),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3103 u128 128),Z7087,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u84 Z1027 84),Z4492,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u100 Z1858 100),(R Z5461 u60 60),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2550 113),Z6146,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3505,Z7216,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3574,Z7284,(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),Z4534,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1925,(R Z5503 u60 60),Z1925,Z1925⟩,⟨(R u49 Z2591 49),Z6267,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z258 8),Z3795,Z7515,(R u8 Z258 8)⟩,⟨(R Z1223 u20 20),Z4696,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u109 Z2116 109),(R Z5625 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2786,Z6740,Z2786,Z2786⟩⟩,⟨⟨Z503,(R Z4198 u79 79),Z503,Z503⟩,⟨Z1405,(R Z5175 u60 60),Z1405,Z1405⟩,⟨(R (R Z2263 u36 36) u60 60),Z5739,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨Z2987,Z6952,Z2987,Z2987⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z4390 u103 103),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5286 u79 79) u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z5966,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7118,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,Z7334,(R u65 Z64 65)⟩,⟨Z1134,Z4599,Z1134,Z1134⟩,⟨Z1966,Z5527,Z1966,Z1966⟩,⟨Z2659,Z6426,Z2659,Z2659⟩⟩,⟨⟨(R Z297 u72 72),Z3868,Z7544,(R Z297 u72 72)⟩,⟨(R u93 Z1281 93),(R Z5059 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2161,Z5648,Z2161,Z2161⟩,⟨(R u64 Z2848 64),Z6774,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z531,(R (R Z4223 u79 79) u103 103),Z531,Z531⟩,⟨Z1443,(R Z5218 u79 79),Z1443,Z1443⟩,⟨(R u45 Z2302 45),(R Z5799 u60 60),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3023 u60 60),Z7022,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u84 Z922 84),Z4416,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1712,(R Z5305 u79 79),Z1712,Z1712⟩,⟨(R u49 Z2505 49),Z6038,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3337,Z7149,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3686,Z7356,(R u1 Z101 1)⟩,⟨Z1167,(R Z4630 u103 103),Z1167,Z1167⟩,⟨Z1990,(R Z5560 u103 103),Z1990,Z1990⟩,⟨(R u113 Z2713 113),Z6506,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4132,Z7658,(R (R Z352 u79 79) u103 103)⟩,⟨Z1337,Z5096,Z1337,Z1337⟩,⟨Z2189,(R Z5681 u103 103),Z2189,Z2189⟩,⟨Z2872,Z6858,Z2872,Z2872⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4244 u60 60) u79 79),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1477 29),(R (R Z5239 u79 79) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),(R Z5824 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3081,Z7060,Z3081,Z3081⟩⟩,⟨⟨Z988,(R Z4460 u60 60),Z988,Z988⟩,⟨(R u100 Z1846 100),Z5439,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2522,Z6113,Z2522,Z2522⟩,⟨Z3460,Z7182,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3738,Z7493,(R u12 (R u8 Z146 8) 12)⟩,⟨Z1195,Z4660,Z1195,Z1195⟩,⟨Z2044,Z5582,Z2044,Z2044⟩,⟨Z2770,Z6606,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z434 65),Z4162,Z7707,(R u65 Z434 65)⟩,⟨Z1370,Z5125,Z1370,Z1370⟩,⟨Z2229,(R Z5705 u60 60),Z2229,Z2229⟩,⟨(R u113 Z2933 113),Z6905,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z693 u16 16),Z4354,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1507 29),(R Z5259 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2359 109),Z5853,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3158,Z7092,Z3158,Z3158⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4502 u60 60),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u100 Z1862 100),Z5477,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2554 113),Z6182,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3531,Z7231,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3542,Z7240,(R u65 Z19 65)⟩,⟨(R u84 Z1036 84),Z4508,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u100 Z1867 100),Z5488,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2574,Z6206,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z195 1),Z3759,Z7501,(R u1 Z195 1)⟩,⟨Z1201,Z4678,Z1201,Z1201⟩,⟨(R u100 Z2067 100),(R Z5595 u60 60),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2775,Z6674,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z452 65),Z4175,Z7734,(R u65 Z452 65)⟩,⟨Z1384,(R Z5145 u60 60),Z1384,Z1384⟩,⟨Z2236,Z5721,Z2236,Z2236⟩,⟨Z2952,Z6912,Z2952,Z2952⟩⟩,⟨⟨(R u80 Z712 80),(R Z4360 u60 60),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1554 29),(R Z5264 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2364 109),(R Z5860 u60 60),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7101,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,Z7310,(R u1 Z36 1)⟩,⟨Z1101,(R Z4542 u60 60),Z1101,Z1101⟩,⟨Z1940,(R Z5513 u103 103),Z1940,Z1940⟩,⟨(R u113 Z2613 113),Z6362,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z267,Z3809,Z7524,Z267⟩,⟨(R u84 Z1234 84),Z4703,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2136,Z5633,Z2136,Z2136⟩,⟨(R u127 Z2818 127),Z6756,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4204 u79 79),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1410,(R Z5187 u60 60),Z1410,Z1410⟩,⟨Z2274,(R Z5747 u60 60),Z2274,Z2274⟩,⟨Z2992,Z6984,Z2992,Z2992⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4398,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1640 80),(R Z5292 u79 79),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2468 80),Z5990,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u64 (R (R Z3285 u60 60) u63 63) 64),Z7123,(R u64 (R (R Z3285 u60 60) u63 63) 64),(R u64 (R (R Z3285 u60 60) u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,Z7339,(R u65 Z69 65)⟩,⟨(R Z1145 u94 94),Z4608,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1973,(R Z5534 u103 103),Z1973,Z1973⟩,⟨Z2665,Z6451,Z2665,Z2665⟩⟩,⟨⟨(R u8 Z308 8),Z3877,Z7578,(R u8 Z308 8)⟩,⟨(R u93 Z1299 93),(R Z5066 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2176,Z5659,Z2176,Z2176⟩,⟨(R u64 Z2854 64),Z6818,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4230 u79 79),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1452,(R Z5224 u79 79),Z1452,Z1452⟩,⟨(R u45 Z2310 45),Z5807,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u127 Z3031 127),Z7041,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z953,Z4435,Z953,Z953⟩,⟨(R u100 Z1749 100),Z5422,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2510 113),Z6062,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3395,Z7155,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,Z7377,(R u65 Z116 65)⟩,⟨Z1174,(R (R Z4638 u60 60) u103 103),Z1174,Z1174⟩,⟨Z1999,Z5567,Z1999,Z1999⟩,⟨(R Z2731 u125 125),Z6535,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u8 Z360 8),Z4143,Z7664,(R u8 Z360 8)⟩,⟨Z1349,Z5102,Z1349,Z1349⟩,⟨Z2209,Z5688,Z2209,Z2209⟩,⟨Z2882,Z6870,Z2882,Z2882⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4316,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5244 u60 60) u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),(R Z5830 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3092,Z7065,Z3092,Z3092⟩⟩,⟨⟨(R u84 Z1020 84),Z4479,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u100 Z1851 100),Z5449,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2527 49),Z6126,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3467,Z7204,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3560,Z7265,(R u65 Z23 65)⟩,⟨(R u84 Z1040 84),(R Z4522 u103 103),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1871,Z5494,Z1871,Z1871⟩,⟨(R u49 Z2578 49),Z6246,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,Z7505,(R u65 Z227 65)⟩,⟨(R u8 Z1209 8),(R Z4683 u60 60),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5605 u60 60),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2779,Z6719,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z471 12),(R Z4180 u60 60),Z7798,(R u12 Z471 12)⟩,⟨Z1390,Z5161,Z1390,Z1390⟩,⟨Z2240,(R Z5726 u103 103),Z2240,Z2240⟩,⟨Z2976,Z6925,Z2976,Z2976⟩⟩,⟨⟨(R Z746 u16 16),Z4371,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5278 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2384 45),(R Z5869 u60 60),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R (R Z3209 u94 94) u125 125),Z7107,(R (R Z3209 u94 94) u125 125),(R (R Z3209 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,Z7314,(R u1 Z41 1)⟩,⟨Z1114,Z4547,Z1114,Z1114⟩,⟨Z1948,(R Z5518 u60 60),Z1948,Z1948⟩,⟨(R u113 Z2617 113),Z6371,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z290,Z3830,Z7533,Z290⟩,⟨Z1242,Z4714,Z1242,Z1242⟩,⟨Z2151,Z5638,Z2151,Z2151⟩,⟨(R u127 Z2831 127),Z6767,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4210 u79 79),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1414,(R Z5209 u79 79),Z1414,Z1414⟩,⟨(R u100 Z2282 100),(R Z5790 u103 103),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z2996,Z7003,Z2996,Z2996⟩⟩,⟨⟨Z883,Z4406,Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5296 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2479 80),Z6006,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3318,Z7133,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3674,Z7344,Z88⟩,⟨Z1149,Z4616,Z1149,Z1149⟩,⟨Z1978,(R Z5539 u60 60),Z1978,Z1978⟩,⟨(R u100 (R u84 Z2670 84) 100),Z6466,(R u100 (R u84 Z2670 84) 100),(R u100 (R u84 Z2670 84) 100)⟩⟩,⟨⟨Z317,Z3887,Z7635,Z317⟩,⟨Z1322,Z5088,Z1322,Z1322⟩,⟨Z2182,Z5673,Z2182,Z2182⟩,⟨(R u64 Z2858 64),Z6824,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4234 u79 79),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1468 29),(R Z5229 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),Z5812,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u127 Z3037 127),Z7050,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R Z960 u20 20),Z4442,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1765,Z5426,Z1765,Z1765⟩,⟨(R u113 Z2514 113),Z6078,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3437,Z7160,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,Z7383,(R u65 Z126 65)⟩,⟨Z1184,(R Z4643 u103 103),Z1184,Z1184⟩,⟨Z2030,Z5573,Z2030,Z2030⟩,⟨Z2750,Z6550,Z2750,Z2750⟩⟩,⟨⟨(R u8 Z369 8),Z4148,Z7675,(R u8 Z369 8)⟩,⟨(R Z1356 u94 94),Z5111,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2213,Z5694,Z2213,Z2213⟩,⟨(R Z2891 u128 128),Z6889,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4334,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R Z5250 u79 79) u103 103),(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u45 Z2336 45),Z5839,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3100 u128 128),Z7084,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u84 Z1024 84),Z4487,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u100 Z1855 100),Z5457,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u49 Z2531 49),Z6138,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3496,Z7208,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,Z7272,(R u65 Z27 65)⟩,⟨(R u29 Z1050 29),Z4527,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z1917 109),Z5499,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2588 49),Z6251,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,Z3773,Z7512,Z244⟩,⟨Z1216,Z4688,Z1216,Z1216⟩,⟨(R u45 Z2096 45),Z5621,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2783,Z6732,Z2783,Z2783⟩⟩,⟨⟨Z491,(R Z4194 u79 79),Z7818,Z491⟩,⟨Z1396,(R Z5168 u103 103),Z1396,Z1396⟩,⟨(R u12 Z2246 12),Z5733,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2984,Z6949,Z2984,Z2984⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4379,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5282 u60 60) u79 79),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2397 45),Z5954,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7113,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,Z7328,(R u1 Z45 1)⟩,⟨Z1120,(R Z4592 u103 103),Z1120,Z1120⟩,⟨Z1956,(R Z5524 u103 103),Z1956,Z1956⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z6410,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨(R Z294 u72 72),Z3857,Z7541,(R Z294 u72 72)⟩,⟨(R u29 Z1255 29),(R Z4723 u60 60),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2158,Z5643,Z2158,Z2158⟩,⟨(R u64 Z2845 64),Z6771,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4219 u79 79),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5215 u79 79),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2298 45),(R Z5794 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3019,Z7016,Z3019,Z3019⟩⟩,⟨⟨Z908,(R Z4412 u60 60),Z908,Z908⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5301 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2497 49),Z6022,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3328,Z7145,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,Z7350,(R u1 Z92 1)⟩,⟨Z1155,(R Z4626 u103 103),Z1155,Z1155⟩,⟨Z1984,(R Z5556 u60 60),Z1984,Z1984⟩,⟨(R u100 (R u84 Z2674 84) 100),Z6482,(R u100 (R u84 Z2674 84) 100),(R u100 (R u84 Z2674 84) 100)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4123 u79 79),Z7644,(R (R Z349 u72 72) u103 103)⟩,⟨Z1330,Z5093,Z1330,Z1330⟩,⟨Z2186,(R Z5677 u60 60),Z2186,Z2186⟩,⟨Z2867,Z6840,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z574 12),(R Z4240 u79 79),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1473 29),(R Z5233 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),(R (R Z5820 u60 60) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u127 Z3044 127),Z7057,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u84 Z970 84),Z4454,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1791,Z5434,Z1791,Z1791⟩,⟨(R u113 Z2518 113),Z6105,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3455,Z7178,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,Z7490,(R u65 Z130 65)⟩,⟨Z1191,Z4655,Z1191,Z1191⟩,⟨Z2038,(R Z5578 u60 60),Z2038,Z2038⟩,⟨Z2764,Z6582,Z2764,Z2764⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4158 u103 103),Z7698,(R (R u8 Z377 8) u16 16)⟩,⟨Z1362,Z5121,Z1362,Z1362⟩,⟨Z2223,(R Z5699 u60 60),Z2223,Z2223⟩,⟨(R u113 Z2921 113),Z6894,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4342,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1504 29),(R Z5254 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2356 109),(R Z5847 u60 60),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3104 u128 128),Z7088,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u84 Z1028 84),Z4495,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u100 Z1859 100),Z5474,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2551 113),Z6150,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3506,Z7224,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3575,Z7290,(R u65 Z31 65)⟩,⟨(R u93 Z1082 93),Z4535,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1928,Z5504,Z1928,Z1928⟩,⟨(R u113 Z2602 113),Z6274,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z259 8),Z3797,Z7516,(R u8 Z259 8)⟩,⟨(R u84 Z1228 84),(R Z4698 u60 60),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2121 109),(R Z5627 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2787,Z6741,Z2787,Z2787⟩⟩,⟨⟨Z504,(R Z4199 u79 79),Z504,Z504⟩,⟨Z1406,Z5176,Z1406,Z1406⟩,⟨Z2269,(R Z5740 u60 60),Z2269,Z2269⟩,⟨Z2988,Z6971,Z2988,Z2988⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4391 u103 103),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1606,(R (R Z5287 u79 79) u103 103),Z1606,Z1606⟩,⟨Z2435,Z5974,Z2435,Z2435⟩,⟨(R u64 Z3278 64),Z7119,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,Z7335,(R u65 Z65 65)⟩,⟨Z1137,Z4603,Z1137,Z1137⟩,⟨Z1967,Z5528,Z1967,Z1967⟩,⟨(R u84 Z2661 84),Z6430,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z298,Z3873,Z7546,Z298⟩,⟨(R u93 Z1286 93),(R Z5060 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2162,(R Z5650 u60 60),Z2162,Z2162⟩,⟨(R u64 Z2849 64),Z6775,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z554,(R (R Z4224 u79 79) u103 103),Z554,Z554⟩,⟨(R u84 Z1444 84),(R (R Z5219 u60 60) u79 79),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2303 45),Z5800,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u127 Z3026 127),Z7023,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R u84 Z924 84),Z4422,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1733 u36 36),(R (R Z5307 u60 60) u79 79),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2506 113),Z6046,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3339,Z7150,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3688,Z7363,(R u1 Z102 1)⟩,⟨Z1169,(R Z4631 u103 103),Z1169,Z1169⟩,⟨Z1994,(R Z5561 u103 103),Z1994,Z1994⟩,⟨(R u113 Z2714 113),Z6514,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4135,Z7660,(R u8 Z354 8)⟩,⟨Z1341,Z5097,Z1341,Z1341⟩,⟨Z2191,(R Z5682 u103 103),Z2191,Z2191⟩,⟨Z2873,Z6859,Z2873,Z2873⟩⟩,⟨⟨(R u12 Z581 12),(R Z4246 u79 79),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1479 29),(R Z5240 u79 79),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z5825 u60 60) u103 103),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3082,Z7061,Z3082,Z3082⟩⟩,⟨⟨(R u84 Z1016 84),Z4462,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u100 Z1847 100),(R Z5440 u60 60),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2523 49),Z6114,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3462,Z7183,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3739,Z7494,(R u12 (R u8 Z152 8) 12)⟩,⟨Z1196,(R Z4663 u60 60),Z1196,Z1196⟩,⟨(R u8 Z2045 8),(R Z5584 u60 60),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2771,Z6610,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z440 65),Z4163,Z7709,(R u65 Z440 65)⟩,⟨Z1374,Z5129,Z1374,Z1374⟩,⟨Z2230,(R Z5717 u103 103),Z2230,Z2230⟩,⟨(R u113 Z2934 113),Z6906,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4355,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5260 u79 79) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),(R Z5854 u60 60),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3169 64),Z7093,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u84 Z1032 84),(R Z4503 u60 60),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u100 Z1863 100),(R Z5478 u60 60),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2555 113),Z6186,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3533,Z7232,Z3533,Z3533⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33107 ok33107)
