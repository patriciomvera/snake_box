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
private def s28028 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 864790088797028382) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082829) (lf 675618011243266062) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127639757) (lf 8560081965106489327636) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9597722763) (lf 13086867486) (lf 9597722763) (lf 9597722763)) (node (lf 16174686383) (lf 7896125292435443646508) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726248130400518164) (lf 1071964473856475204) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16309182643) (lf 9002803831672416895012) (lf 16309182643) (lf 16309182643))) (node (node (lf 5704687637) (lf 1135007172595253302) (lf 5704687637) (lf 5704687637)) (node (lf 4362543159) (lf 918833285265195060) (lf 4362543159) (lf 4362543159)) (node (lf 1827019) (lf 9002983960264349253640) (lf 1827019) (lf 1827019)) (lf 15973728446)) (node (node (lf 86441664369572064459407374) (lf 918820090991067164) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1613893) (lf 1008918473160114252) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 7969669057857863204878) (lf 1876069) (lf 1876069)) (lf 3326259))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 963875879145439262) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028331806791) (lf 1062934733740933134) (lf 61028331806791) (lf 61028331806791)) (node (lf 9298240007368015970476) (lf 6493992586751244533782) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112710479093893) (lf 864785697394393132) (lf 112710479093893) (lf 112710479093893)) (node (lf 8929043885775664726162) (lf 9298239971626505338924) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254343) (lf 5239505895649074839560) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513849524) (lf 8560181053094384680996) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 2080563219) (lf 1080971125838446656) (lf 2080563219) (lf 2080563219)) (node (lf 1007679) (lf 9298167918430513791028) (lf 1007679) (lf 1007679)) (node (lf 8389369885) (lf 7674512144379207122956) (lf 8389369885) (lf 8389369885)) (lf 3350935)) (node (node (lf 10773348927598900822020) (lf 6641611578635998052380) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027736550504384708614) (lf 1135024762163740750) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676901) (lf 6789149494732342476814) (lf 15906676901) (lf 15906676901)) (lf 3506491))) (node (node (node (lf 13221601413) (lf 878297595318222876) (lf 13221601413) (lf 13221601413)) (node (lf 91276186993368266130636814) (lf 1008922871206674462) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6510223439) (lf 882795697320525860) (lf 6510223439) (lf 6510223439)) (node (lf 62129856913489) (lf 8781442895090918227990) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 43433863667727) (lf 864786796906020910) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322458773) (lf 7896071250339426730030) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571222) (lf 9002650693891923230728) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913337) (lf 7674674293757002055728) (lf 7986913337) (lf 7986913337))) (node (node (lf 3825393673) (lf 117653516173379) (lf 3825393673) (lf 3825393673)) (node (lf 8389107765) (lf 1008906378532208694) (lf 8389107765) (lf 8389107765)) (node (lf 6376054815) (lf 7231952416195958210572) (lf 6376054815) (lf 6376054815)) (lf 3375389)) (node (node (lf 11879637157) (lf 7822338307344378200092) (lf 11879637157) (lf 11879637157)) (node (lf 15638077637) (lf 129752774959212) (lf 15638077637) (lf 15638077637)) (node (lf 15638257831) (lf 8781478919489890746382) (lf 15638257831) (lf 15638257831)) (lf 3342663))) (node (node (node (lf 9597689991) (lf 1134992876326379548) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959783715618958) (lf 8264952087519248678956) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916691) (lf 936845489918836784) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107185) (lf 9003056025554968707094) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5436219401) (lf 1008905279020490804) (lf 5436219401) (lf 5436219401)) (node (lf 135802102669491) (lf 8265105211006091182126) (lf 135802102669491) (lf 135802102669491)) (node (lf 778333) (lf 7969786148149640167432) (lf 778333) (lf 778333)) (node (lf 7047159865) (lf 7969930289725995352120) (lf 7047159865) (lf 7047159865))) (node (node (lf 1269907) (lf 1008923977362178134) (lf 1269907) (lf 1269907)) (node (lf 1564847) (lf 9298077853035035983936) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 9003056020057410568204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162407)) (node (node (lf 12416589961) (lf 918828887084204062) (lf 12416589961) (lf 12416589961)) (node (lf 15772262603) (lf 1098963530357309448) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 9003056021156922195982) (lf 15906726091) (lf 15906726091)) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 1080962874132037662) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 738675560569667598) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823949) (lf 8707691946493453205524) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13624270987) (lf 117660831105054) (lf 13624270987) (lf 13624270987)) (node (lf 132504104607917) (lf 1008900880974069804) (lf 132504104607917) (lf 132504104607917)) (node (lf 134704738771141) (lf 1062958374113345606) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566517) (lf 7969822192339821985828) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136283283) (lf 918839882200670272) (lf 117110136283283) (lf 117110136283283)) (node (lf 466997) (lf 8855355988668131672116) (lf 466997) (lf 466997)) (node (lf 1663131) (lf 6493893502061884063756) (lf 1663131) (lf 1663131)) (lf 1024065)) (node (node (lf 1835200) (lf 1008892084880654364) (lf 1835200) (lf 1835200)) (node (lf 11953940565910645915652) (lf 8855392030659290234956) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258149) (lf 9076473702282449567758) (lf 7047258149) (lf 7047258149)) (lf 3473717))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 792728653582860428) (lf 112155421147166) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232104501263) (lf 792718756500865044) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129856929839) (lf 7674584207470803320854) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 918820095354028164) (lf 94568939372588) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64324987297813) (lf 8855247898978539700270) (lf 64324987297813) (lf 64324987297813)) (node (lf 103366625961301253300994070) (lf 6789032397843495747592) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023543) (lf 8781587017975575740452) (lf 2023543) (lf 2023543))) (node (node (lf 47832447049751) (lf 112155421147203) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 7822284278442500816950) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 6789077436038792790028) (lf 15101304989) (lf 15101304989)) (lf 3547567)) (node (node (lf 15369412773) (lf 9297942725255005323292) (lf 15369412773) (lf 15369412773)) (node (lf 1035945575395639430) (lf 8265105231896812109908) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9003074085041038983332) (lf 7674638246268285353998) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440961))) (node (node (node (lf 7231862348606289805445) (lf 878307490923020316) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131403519221931) (lf 1080981565829988382) (lf 131403519221931) (lf 131403519221931)) (node (lf 7583965261) (lf 792724804284579878) (lf 7583965261) (lf 7583965261)) (node (lf 7584194665) (lf 7674674279463350894614) (lf 7584194665) (lf 7584194665))) (node (node (lf 11678113930) (lf 95662746656814) (lf 11678113930) (lf 11678113930)) (node (lf 1098977826827436180) (lf 7896125293534955274286) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973401685) (lf 6789068426640514777096) (lf 5973401685) (lf 5973401685)) (node (lf 7986815065) (lf 9002893910262034235440) (lf 7986815065) (lf 7986815065))) (node (node (lf 5972860937) (lf 131954482479182) (lf 5972860937) (lf 5972860937)) (node (lf 1564735) (lf 9298113876334496874550) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 8707691942095406694412) (lf 1827031) (lf 1827031)) (lf 3490077)) (node (node (lf 12416589991) (lf 9298077833243826683932) (lf 12416589991) (lf 12416589991)) (node (lf 15637979273) (lf 698140414741495816) (lf 15637979273) (lf 15637979273)) (node (lf 16577781959) (lf 7969885230639977381902) (lf 16577781959) (lf 16577781959)) (lf 3490125))) (node (node (node (lf 10134610055) (lf 95662008287262) (lf 10134610055) (lf 10134610055)) (node (lf 3288719405) (lf 7527091331768779194412) (lf 3288719405) (lf 3288719405)) (node (lf 8929188018558074372242) (lf 1071953478740197424) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057660081) (lf 7305658340891777351716) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1225023082331226120) (lf 1135014320561684532) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 135802102669463) (lf 9298167915131978907694) (lf 135802102669463) (lf 135802102669463)) (node (lf 778323) (lf 9002803816279254106120) (lf 778323) (lf 778323)) (node (lf 8389566573) (lf 8707908152260916215888) (lf 8389566573) (lf 8389566573))) (node (node (lf 10478164980977407000588) (lf 1080987066810892384) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575609) (lf 1080969471202017344) (lf 12953575609) (lf 12953575609)) (node (lf 1876163) (lf 6493920524759159963662) (lf 1876163) (lf 1876163)) (lf 3375405)) (node (node (lf 828759099600830600) (lf 1080958476085461022) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1679437) (lf 698140415009931276) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 7674521155976508391444) (lf 15772246187) (lf 15772246187)) (lf 3490135)))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 100060793061406) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 792718756098211854) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 7969930269934786052116) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1946263557) (lf 131948912074782) (lf 1946263557) (lf 1946263557)) (node (lf 3691421747) (lf 8265096202707324796972) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 1062963871671484496) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664576181) (lf 9002839860469435924516) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136283269) (lf 107215269249088) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526455) (lf 1135006070466002996) (lf 12953526455) (lf 12953526455)) (node (lf 6510321741) (lf 7969633027961332547596) (lf 6510321741) (lf 6510321741)) (lf 925793)) (node (node (lf 417827) (lf 7084324429206577840156) (lf 417827) (lf 417827)) (node (lf 13758931077) (lf 8855446073854818779212) (lf 13758931077) (lf 13758931077)) (node (lf 7852564517) (lf 7231862345302922264590) (lf 7852564517) (lf 7852564517)) (lf 3408183))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693858444) (lf 1080976068271767582) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100949364581849158054887438) (lf 1062934734143586324) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507192058031) (lf 9076536757075279380502) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918828892453707908) (lf 1008900880973979692) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93091568025198314593222676) (lf 819750794927980590) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038389123694614) (lf 9002641686692668473352) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135805995245751) (lf 8707836070477622345764) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 117657878806662) (lf 1008918477656555596) (lf 117657878806662) (lf 117657878806662)) (node (lf 1400987) (lf 9298023804341949300790) (lf 1400987) (lf 1400987)) (node (lf 16980353229) (lf 7674584201973245181964) (lf 16980353229) (lf 16980353229)) (lf 3440913)) (node (node (lf 10847144912192639614982) (lf 9297969746852769595420) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13356277897) (lf 9298167936022699835476) (lf 13356277897) (lf 13356277897)) (node (lf 7047274567) (lf 8781442890692871716878) (lf 7047274567) (lf 7047274567)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 85767142006812) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971431) (lf 1135039055815114782) (lf 131403384971431) (lf 131403384971431)) (node (lf 132506252353741) (lf 1044926383417786406) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584194609) (lf 7969876227838769135638) (lf 7584194609) (lf 7584194609))) (node (node (lf 3288457229) (lf 1008913530592428078) (lf 3288457229) (lf 3288457229)) (node (lf 31339772698647) (lf 954858784151945262) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288981) (lf 6493929528659879837704) (lf 6510288981) (lf 6510288981)) (node (lf 958553) (lf 8707800048277673082928) (lf 958553) (lf 958553))) (node (node (lf 1261056275651919880) (lf 963886874261880899) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4228309039) (lf 8855446061760190873654) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600517712) (lf 7969930265536739541004) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440927)) (node (node (lf 15637880999) (lf 8855392004271011168284) (lf 15637880999) (lf 15637880999)) (node (lf 15638143113) (lf 828747552714588168) (lf 15638143113) (lf 15638143113)) (node (lf 1621357445551800420) (lf 8781587005880947834894) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3440975))) (node (node (node (lf 13355901063) (lf 107214597963806) (lf 13355901063) (lf 13355901063)) (node (lf 4362477613) (lf 9297978762848117375020) (lf 4362477613) (lf 4362477613)) (node (lf 48933972254741) (lf 891813889544077368) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367650955440) (lf 9002758795676143108132) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013707411) (lf 954863182198366262) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 8855256909476329340980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 679963) (lf 7674728314962298044424) (lf 679963) (lf 679963)) (node (lf 16980541660) (lf 9076843038133824847960) (lf 16980541660) (lf 16980541660))) (node (node (lf 10537312397) (lf 1135030259721961539) (lf 10537312397) (lf 10537312397)) (node (lf 565315) (lf 9298113881832055013440) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 8559955861018387841038) (lf 1892547) (lf 1892547)) (lf 3359023)) (node (node (lf 1044936280432230536) (lf 918829986595848222) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 59928820162629) (lf 828747552983023628) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930605) (lf 6493992585651732906004) (lf 68727060930605) (lf 68727060930605)) (lf 3440987)))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 1135007169977434142) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707800064226900869260) (lf 891797947900542990) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127393965) (lf 9002983966861419020308) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 42334217805837) (lf 138551552344094) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308936883) (lf 8855401020266358947884) (lf 16308936883) (lf 16308936883)) (node (lf 9003002017000365523092) (lf 1062977065811017832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664330421) (lf 7969876235535350530084) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087049461892) (lf 1008911876090257472) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 499763) (lf 8265105214304626065460) (lf 499763) (lf 499763)) (node (lf 8389369941) (lf 5534689831825006821388) (lf 8389369941) (lf 8389369941)) (lf 1729450434148171840)) (node (node (lf 1466531) (lf 7895981168451274506268) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 1080980466318344270) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 8560027918612425900046) (lf 15638241477) (lf 15638241477)) (lf 3359035))) (node (node (node (lf 11074084997) (lf 107212852936732) (lf 11074084997) (lf 11074084997)) (node (lf 26941189316623) (lf 123151745400862) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 1044920335768289302) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080995317913796782) (lf 8781397859094644441110) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5301854223) (lf 1080971124496269356) (lf 5301854223) (lf 5301854223)) (node (lf 134702322573461) (lf 9297978763947629002798) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804250415255) (lf 7674485120582419595272) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805189939383) (lf 9002803832771928522790) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 963870385950048390) (lf 1080976073842098252) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575901) (lf 8265060179407863906358) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 7969786150348663422988) (lf 6510338135) (lf 6510338135)) (lf 3408153)) (node (node (lf 12282290311) (lf 864776895597117468) (lf 12282290311) (lf 12282290311)) (node (lf 15638143175) (lf 9298239994716249522262) (lf 15638143175) (lf 15638143175)) (node (lf 7986798663) (lf 7305739393590442262542) (lf 7986798663) (lf 7986798663)) (lf 3342661))) (node (node (node (lf 4764852231) (lf 1008892084880957468) (lf 4764852231) (lf 4764852231)) (node (lf 7010555477762724118670) (lf 8264925065921484406828) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 828759098861748272) (lf 5839167571) (lf 5839167571)) (node (lf 7583965233) (lf 9002947939163911618582) (lf 7583965233) (lf 7583965233))) (node (node (lf 5436219407) (lf 1135002774548742190) (lf 5436219407) (lf 5436219407)) (node (lf 93696104730989123407855638) (lf 1135002771931119662) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384981) (lf 8707538817509052563464) (lf 14564384981) (lf 14564384981)) (node (lf 7852466233) (lf 8781695110963702595632) (lf 7852466233) (lf 7852466233))) (node (node (lf 1269787) (lf 1080980471888609364) (lf 1269787) (lf 1269787)) (node (lf 12953575599) (lf 7822338327135587500096) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 8560262104693537964044) (lf 15101305041) (lf 15101305041)) (lf 3178789)) (node (node (lf 15637815461) (lf 9298239962830412316700) (lf 15637815461) (lf 15637815461)) (node (lf 1044953874094915720) (lf 972862740790706184) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16175145189) (lf 8781623034677966864398) (lf 16175145189) (lf 16175145189)) (lf 3391829))) (node (node (node (lf 73733) (lf 112155286855710) (lf 73733) (lf 73733)) (node (lf 11879702701) (lf 7896071249239915102252) (lf 11879702701) (lf 11879702701)) (node (lf 102762089264516544363790356) (lf 936856485035114564) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662547) (lf 7305703376888051138596) (lf 16443662547) (lf 16443662547))) (node (node (lf 7748434236364146507923) (lf 1008913531129298998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 7822284277342989189172) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 8781587002582412951560) (lf 1810643) (lf 1810643)) (lf 16577847487)) (node (node (lf 10551816850382935736334) (lf 1135039060579942512) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1614019) (lf 9298167925027583557696) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 6124994650483552600078) (lf 1925283) (lf 1925283)) (lf 3522863)) (node (node (lf 11745468587) (lf 1008901980485435422) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 972862741059141644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016824881924623227781164) (lf 8560027921910960783380) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3375457))))) (node (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 15771984011) (lf 918833285130780702) (lf 15771984011) (lf 15771984011)) (node (lf 130305886871749) (lf 698140415144149006) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639725) (lf 9002803822876323872788) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476770955) (lf 116559171977246) (lf 11476770955) (lf 11476770955)) (node (lf 132504104607919) (lf 8265060173910305767468) (lf 132504104607919) (lf 132504104607919)) (node (lf 134704738771155) (lf 936857584546742342) (lf 134704738771155) (lf 134704738771155)) (node (lf 1108019665060905138) (lf 7231952429390097743908) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 46732801187861) (lf 1135007169977540662) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543159) (lf 7822338320538517733428) (lf 4362543159) (lf 4362543159)) (node (lf 1826971) (lf 5534662810227242549260) (lf 1826971) (lf 1826971)) (lf 135255903944894)) (node (node (lf 15101075613) (lf 85767141703708) (lf 15101075613) (lf 15101075613)) (node (lf 55531042086981) (lf 1080976068271784012) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315726437) (lf 8559964868217642598414) (lf 7315726437) (lf 7315726437)) (lf 3375413))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 130304007577765) (lf 1008911876090232862) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523106831) (lf 1071941932995690510) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298226494919463764140) (lf 6789140491931134230550) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552835717) (lf 878307491996762156) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482805) (lf 7084360467899201519662) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 5460866824533992112136) (lf 48934106488855) (lf 48934106488855)) (node (lf 1103514964915290292) (lf 7969930278730879074340) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3691241495) (lf 1135012670153392192) (lf 3691241495) (lf 3691241495)) (node (lf 417835) (lf 9298239976024551850036) (lf 417835) (lf 417835)) (node (lf 15101305045) (lf 7969660049559096819724) (lf 15101305045) (lf 15101305045)) (lf 3449251)) (node (node (lf 12148121765) (lf 7527055294175667142684) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768159698950) (lf 1080987063388209230) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547845) (lf 7674593210272011567118) (lf 16443547845) (lf 16443547845)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 819740898585133084) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122169870) (lf 1080980466318344222) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7583965263) (lf 891802896575283236) (lf 7583965263) (lf 7583965263)) (node (lf 62129856913457) (lf 9002803823975835500566) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 95667109314694) (lf 864786790463569966) (lf 95667109314694) (lf 95667109314694)) (node (lf 828761849185206420) (lf 8855301942174068244526) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798001593970114710) (lf 9076437670186895654920) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974953) (lf 7969822198936891752496) (lf 974953) (lf 974953))) (node (node (lf 5972877321) (lf 123151745400899) (lf 5972877321) (lf 5972877321)) (node (lf 4094009373) (lf 1080963973643878454) (lf 4094009373) (lf 4094009373)) (node (lf 6375989279) (lf 7674674273965792755724) (lf 6375989279) (lf 6375989279)) (lf 3391773)) (node (node (lf 12416508069) (lf 7896125283639350624284) (lf 12416508069) (lf 12416508069)) (node (lf 14027366537) (lf 698134917183275016) (lf 14027366537) (lf 14027366537)) (node (lf 16577847527) (lf 9002839848374808018958) (lf 16577847527) (lf 16577847527)) (lf 3375437))) (node (node (node (lf 10134560903) (lf 1135014318951071772) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959233624260750) (lf 8855247897879028072492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 972874286937866288) (lf 16309215443) (lf 16309215443)) (node (lf 132507192074449) (lf 6494001601647080685604) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1225005487863463944) (lf 1008913530995081268) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 135802505339063) (lf 8855401021365870575662) (lf 135802505339063) (lf 135802505339063)) (node (lf 761939) (lf 8560081958509419560968) (lf 761939) (lf 761939)) (node (lf 13872483031964266987576) (lf 8707800052675719594040) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 1269899) (lf 1080981565829988419) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 954868679756595264) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 9003074034455920082956) (lf 1892581) (lf 1892581)) (lf 3211559)) (node (node (lf 15637881009) (lf 954857684640038942) (lf 15637881009) (lf 15637881009)) (node (lf 13758980235) (lf 1107970729612066824) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 9076842997451894620174) (lf 15906726059) (lf 15906726059)) (lf 3408215)))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 1135006070465789982) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 738668412469018638) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823917) (lf 9002839851673342902292) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624500363) (lf 123151745310750) (lf 13624500363) (lf 13624500363)) (node (lf 16174817457) (lf 1080958476085739564) (lf 16174817457) (lf 16174817457)) (node (lf 119311307415701) (lf 1071965573368102982) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852433461) (lf 8560118002699601379364) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516339626117) (lf 918841539252813888) (lf 99516339626117) (lf 99516339626117)) (node (lf 532537) (lf 9298077846437966217268) (lf 532537) (lf 532537)) (node (lf 999920077649821850) (lf 6789041407241773760524) (lf 999920077649821850) (lf 999920077649821850)) (lf 8389533793)) (node (node (lf 15033958556) (lf 1080949679992324124) (lf 15033958556) (lf 15033958556)) (node (lf 97926681115943859833552900) (lf 9298113888429124780108) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 6125057700878335901710) (lf 7315693637) (lf 7315693637)) (lf 3506485))) (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693907620) (lf 954875276826345502) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 61028197523471) (lf 792714906532446228) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 7969732112650693017622) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 918828891447050372) (lf 107213927071788) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93089501971846011145191444) (lf 9297969756748374245422) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151126) (lf 7674476113383164837896) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 9002947946860493013028) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 112163272900684) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564827) (lf 7896071254737473241142) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 7674521151578461880332) (lf 14832804045) (lf 14832804045)) (lf 3383707)) (node (node (lf 8412526040113556504708) (lf 7527082315773431414812) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027382981) (lf 8855401042256591503444) (lf 14027382981) (lf 14027382981)) (node (lf 1892455) (lf 7969786151448175050766) (lf 1892455) (lf 1892455)) (lf 3473729))) (node (node (node (lf 1105927) (lf 918823944650850332) (lf 1105927) (lf 1105927)) (node (lf 131403519221927) (lf 1135024762163740702) (lf 131403519221927) (lf 131403519221927)) (node (lf 7584096337) (lf 882796796832153638) (lf 7584096337) (lf 7584096337)) (node (lf 62129722695761) (lf 7969822184643240591382) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11678113926) (lf 107214061289518) (lf 11678113926) (lf 11678113926)) (node (lf 1098979476296204436) (lf 8265060175009817395246) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510288983) (lf 7674512142180183867400) (lf 6510288983) (lf 6510288983)) (node (lf 7986815033) (lf 9002902917461288992816) (lf 7986815033) (lf 7986815033))) (node (node (lf 5973155861) (lf 138549404860494) (lf 5973155861) (lf 5973155861)) (node (lf 4362592311) (lf 8265105215404137693238) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 9002839847275296391180) (lf 1843297) (lf 1843297)) (lf 3522845)) (node (node (lf 11879637129) (lf 963856087936253980) (lf 11879637129) (lf 11879637129)) (node (lf 15638143185) (lf 738675560167014408) (lf 15638143185) (lf 15638143185)) (node (lf 16577781927) (lf 7969930266636251168782) (lf 16577781927) (lf 16577781927)) (lf 3539277))) (node (node (node (lf 11208351879) (lf 107214061027358) (lf 11208351879) (lf 11208351879)) (node (lf 62125695688749) (lf 7896026213243641315372) (lf 62125695688749) (lf 62125695688749)) (node (lf 1744981) (lf 1098975076504469552) (lf 1744981) (lf 1744981)) (node (lf 1085498367919587536) (lf 7674593222366639472676) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1225023082331209736) (lf 864791194952532022) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 135801968418983) (lf 9298239972726016966702) (lf 135801968418983) (lf 135801968418983)) (node (lf 778315) (lf 7674674271766769500168) (lf 778315) (lf 778315)) (node (lf 114852565098911132447113276) (lf 8781695128555888640080) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10478164998020038606868) (lf 1080987063388209219) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575601) (lf 1135012667535769664) (lf 12953575601) (lf 12953575601)) (node (lf 1876131) (lf 6789068429939049660430) (lf 1876131) (lf 1876131)) (lf 3391789)) (node (node (lf 1044936280432230564) (lf 1135001672419213342) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 44535388921925) (lf 738675560435449868) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071986469458493610) (lf 7969669061156398088212) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3539287)))) (node (node (node (node (lf 1597575) (lf 3195245) (lf 1597575) (lf 1597575)) (node (lf 90671650296583557193433100) (lf 954863182198259742) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886822541) (lf 828747553117241358) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 8560226080294565445652) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3020136461) (lf 131954482479134) (lf 3020136461) (lf 3020136461)) (node (lf 92487031301390908245950482) (lf 8855392013067104190508) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8117540287063797563540) (lf 1071971070926241872) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134706483601589) (lf 9076626836764408348708) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 810733704834072708) (lf 954868679756505152) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953526453) (lf 8265096207105371308084) (lf 12953526453) (lf 12953526453)) (node (lf 8389402717) (lf 8559928838321111941132) (lf 8389402717) (lf 8389402717)) (lf 925761)) (node (node (lf 1351843) (lf 7527046286976412385308) (lf 1351843) (lf 1351843)) (node (lf 15369674949) (lf 9298167931624653324364) (lf 15369674949) (lf 15369674949)) (node (lf 6778560549) (lf 7305649321597894688782) (lf 6778560549) (lf 6778560549)) (lf 3424567))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 1135019264605519902) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 1098963531162615828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194287) (lf 6494001593950499291158) (lf 16175194287) (lf 16175194287))) (node (node (lf 1171471) (lf 1008913530458210348) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 7896026214343152943150) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415315) (lf 5460875831733246869512) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781975) (lf 9076843009546522525732) (lf 16577781975) (lf 16577781975))) (node (node (lf 117659959222418) (lf 1008918473160097859) (lf 117659959222418) (lf 117659959222418)) (node (lf 104465551409306) (lf 918834384776822838) (lf 104465551409306) (lf 104465551409306)) (node (lf 14832738461) (lf 7969732107153134878732) (lf 14832738461) (lf 14832738461)) (lf 3457297)) (node (node (lf 12282355879) (lf 7527091322972686172188) (lf 12282355879) (lf 12282355879)) (node (lf 14564335815) (lf 9298239993616737894484) (lf 14564335815) (lf 14564335815)) (node (lf 7047274535) (lf 9002803819577788989454) (lf 7047274535) (lf 7047274535)) (lf 3178821))) (node (node (node (lf 4764803079) (lf 107212853329948) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971407) (lf 7527055302971760164908) (lf 131403384971407) (lf 131403384971407)) (node (lf 16175079633) (lf 1062940781927301158) (lf 16175079633) (lf 16175079633)) (node (lf 7584161873) (lf 7969885235038023893014) (lf 7584161873) (lf 7584161873))) (node (node (lf 5435940877) (lf 1080959579020197934) (lf 5435940877) (lf 5435940877)) (node (lf 65424767508519) (lf 963865983540903982) (lf 65424767508519) (lf 65424767508519)) (node (lf 729173) (lf 6789077433839769534472) (lf 729173) (lf 729173)) (node (lf 958521) (lf 8781587024572645507120) (lf 958521) (lf 958521))) (node (node (lf 1261056277933637652) (lf 1008922871206674499) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4228309023) (lf 9298167919530025418806) (lf 4228309023) (lf 4228309023)) (node (lf 15101321433) (lf 8560226075896518934540) (lf 15101321433) (lf 15101321433)) (lf 3473695)) (node (node (lf 15637733513) (lf 9298113862040845713436) (lf 15637733513) (lf 15637733513)) (node (lf 1044953874766020804) (lf 882790748243132424) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16175145191) (lf 9002947934765865107470) (lf 16175145191) (lf 16175145191)) (lf 3457359))) (node (node (node (lf 13356032135) (lf 105564055535646) (lf 13356032135) (lf 13356032135)) (node (lf 7583703085) (lf 7527136367765052981292) (lf 7583703085) (lf 7583703085)) (node (lf 51132995510293) (lf 972878684984377400) (lf 51132995510293) (lf 51132995510293)) (node (lf 1085497268139327664) (lf 9076545771971115532324) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14161191059) (lf 963870381587324982) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 9297978767246163886132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007691) (lf 7969930263337716285448) (lf 1007691) (lf 1007691)) (lf 16980476124)) (node (node (lf 14832345229) (lf 1135030264486920288) (lf 14832345229) (lf 14832345229)) (node (lf 581699) (lf 8855401031261475225664) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 9002677718788222386190) (lf 1892515) (lf 1892515)) (lf 3408175)) (node (node (lf 1044936280432214152) (lf 95662746484766) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 44535388872717) (lf 882790748511567884) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 6789140490831622602772) (lf 62129722466349) (lf 62129722466349)) (lf 3473755)))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 918839882200645662) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 936833944174329870) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368016167116) (lf 9003056024455457079316) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 95118293049483) (lf 783720904101576748) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282388627) (lf 9298122878036193493036) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834291348) (lf 1071986464089030764) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 134705544077493) (lf 8560172045895129923620) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7822230220957683957892) (lf 1008913531800387648) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 499755) (lf 8855401024664405458996) (lf 499755) (lf 499755)) (node (lf 6241820701) (lf 6493920523659648335884) (lf 6241820701) (lf 6241820701)) (lf 3195139)) (node (node (lf 1351717) (lf 8264916049926136627228) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1135023662652096590) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 8781388847497343172622) (lf 15638241445) (lf 15638241445)) (lf 3391803))) (node (node (node (lf 13221568645) (lf 774708756574732316) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060967) (lf 131948912164894) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843434573) (lf 1062934734277804054) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 7674638250666331865110) (lf 1974385) (lf 1974385))) (node (node (lf 5301985295) (lf 1135001675037114412) (lf 5301985295) (lf 5301985295)) (node (lf 101716973625493) (lf 7527136368864564609070) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 7969633025762309292040) (lf 135804116066455) (lf 135804116066455)) (node (lf 1112522164304265398) (lf 7231952430489609371686) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1543675913) (lf 1135019264605519939) (lf 1543675913) (lf 1543675913)) (node (lf 8389140541) (lf 8855355989767643299894) (lf 8389140541) (lf 8389140541)) (node (lf 6510338127) (lf 8560081960708442816524) (lf 6510338127) (lf 6510338127)) (lf 3424537)) (node (node (lf 15503646887) (lf 8855301932278463594524) (lf 15503646887) (lf 15503646887)) (node (lf 14564253833) (lf 9298240000213807661152) (lf 14564253833) (lf 14564253833)) (node (lf 6912794663) (lf 7674674275065304383502) (lf 6912794663) (lf 6912794663)) (lf 3162439))) (node (node (node (lf 2617434119) (lf 1008913529384468508) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959783715651750) (lf 8855220876281263800364) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7718215763) (lf 828759096714264624) (lf 7718215763) (lf 7718215763)) (node (lf 111225344864161882050265136) (lf 8560262110191096102934) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3288440841) (lf 1135002771931029550) (lf 3288440841) (lf 3288440841)) (node (lf 93696104703966975552176150) (lf 8265096203806836424750) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272279) (lf 7674584199774221926408) (lf 15101272279) (lf 15101272279)) (node (lf 860249) (lf 9003056039848619868208) (lf 860249) (lf 860249))) (node (node (lf 237595) (lf 1135023662652096579) (lf 237595) (lf 237595)) (node (lf 1581247) (lf 7896125303430559924288) (lf 1581247) (lf 1581247)) (node (lf 15101272273) (lf 8707836057283482812428) (lf 15101272273) (lf 15101272273)) (lf 3195173)) (node (node (lf 12416491657) (lf 783720896249823262) (lf 12416491657) (lf 12416491657)) (node (lf 1044953874766020744) (lf 1044920334828765192) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1908965) (lf 9002983963562884136974) (lf 1908965) (lf 1908965)) (lf 3424597))) (node (node (node (lf 1122439) (lf 112163272884254) (lf 1122439) (lf 1122439)) (node (lf 106114751783085) (lf 8855301941074556616748) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726248130400632852) (lf 972885282054144068) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 7674638258362913259556) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 1080963977066709046) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 8265006135112823734324) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 9002947931467330224136) (lf 1810635) (lf 1810635)) (lf 16510730462)) (node (node (lf 10551960965571011592206) (lf 774704900767727644) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630403) (lf 9298239982621621616704) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 6493929531958414721038) (lf 1990851) (lf 1990851)) (lf 3178801)) (node (node (lf 11611234443) (lf 1080959575597105182) (lf 11611234443) (lf 11611234443)) (node (lf 100344237589254090412032012) (lf 1044920335097200652) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091627) (lf 6789194534027151147028) (lf 139104396091627) (lf 139104396091627)) (lf 3408225))))) (node (node (node (node (node (lf 1138821) (lf 3539297) (lf 1138821) (lf 1138821)) (node (lf 8633859947400709554314) (lf 954862082686615582) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 675618017685717006) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 7674674278363839266836) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624254603) (lf 116553870237726) (lf 13624254603) (lf 13624254603)) (node (lf 12953460909) (lf 8855355984270085161004) (lf 12953460909) (lf 12953460909)) (node (lf 134704470319253) (lf 1044943975603830854) (lf 134704470319253) (lf 134704470319253)) (node (lf 2007157) (lf 7305739405685070168100) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626131) (lf 1135014320695902262) (lf 99516339626131) (lf 99516339626131)) (node (lf 466999) (lf 7896125296833490157620) (lf 466999) (lf 466999)) (node (lf 1728715) (lf 6051171644292049518604) (lf 1728715) (lf 1728715)) (lf 1024113)) (node (node (lf 1573020) (lf 954848888546902044) (lf 1573020) (lf 1573020)) (node (lf 11953940565911115702338) (lf 1135019264605536332) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7852597349) (lf 8781325797102559870990) (lf 7852597349) (lf 7852597349)) (lf 3391797))) (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577741) (lf 1080969471201902622) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028197556295) (lf 738671711003901972) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007367613317292) (lf 7231862349700968775702) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 112711552966797) (lf 918828892922937388) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638464533) (lf 7527082325669036064814) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 5534653800828964536328) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298262528114529304756) (lf 8560226089090658467876) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5838725143) (lf 1135012667535679552) (lf 5838725143) (lf 5838725143)) (node (lf 94905178124558540946620442) (lf 7527136373262611120182) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305037) (lf 8707529812508821061644) (lf 15101305037) (lf 15101305037)) (lf 3482023)) (node (node (lf 11611185285) (lf 7895990175650529263644) (lf 11611185285) (lf 11611185285)) (node (lf 15503909063) (lf 1135030259721961550) (lf 15503909063) (lf 15503909063)) (node (lf 16443547813) (lf 7969741115451901263886) (lf 16443547813) (lf 16443547813)) (lf 3375425))) (node (node (node (lf 13221666949) (lf 864780749122306076) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943849737030778894) (lf 1135023662652096542) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192781) (lf 936838892849070116) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211025) (lf 9076590800270807924758) (lf 7584211025) (lf 7584211025))) (node (node (lf 9597698182) (lf 878307492130979886) (lf 9597698182) (lf 9597698182)) (node (lf 1098979476296319140) (lf 9298023799943902789678) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777753) (lf 5534689829625983565832) (lf 1777753) (lf 1777753)) (node (lf 974937) (lf 9002839867066505691184) (lf 974937) (lf 974937))) (node (node (lf 5973155863) (lf 123158389325902) (lf 5973155863) (lf 5973155863)) (node (lf 8389107757) (lf 1135007169977630774) (lf 8389107757) (lf 8389107757)) (node (lf 15101321431) (lf 7969822179145682452492) (lf 15101321431) (lf 15101321431)) (lf 3440925)) (node (node (lf 11208532105) (lf 8265060165114212745244) (lf 11208532105) (lf 11208532105)) (node (lf 15638143173) (lf 698136016694919176) (lf 15638143173) (lf 15638143173)) (node (lf 16040911047) (lf 9076626824669780443150) (lf 16040911047) (lf 16040911047)) (lf 3391821))) (node (node (node (lf 11208302727) (lf 94568939094046) (lf 11208302727) (lf 11208302727)) (node (lf 1450033) (lf 9297969755648862617644) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1044931880975925296) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856721) (lf 6789149506826970382372) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1225023080049508360) (lf 1080962874132160564) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 101717107859607) (lf 9298122879135705120814) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 8707655911099364409352) (lf 761931) (lf 761931)) (node (lf 1024123) (lf 8560262135479863541828) (lf 1024123) (lf 1024123))) (node (node (lf 1286173) (lf 1080981571400237142) (lf 1286173) (lf 1286173)) (node (lf 4362543153) (lf 963875879145553984) (lf 4362543153) (lf 4362543153)) (node (lf 1925349) (lf 5534689832924518449166) (lf 1925349) (lf 1925349)) (lf 3309863)) (node (node (lf 15637815433) (lf 963864884028997662) (lf 15637815433) (lf 15637815433)) (node (lf 15772246155) (lf 698136016963354636) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 6493929535256949604372) (lf 16040943819) (lf 16040943819)) (lf 3424599)))) (node (node (node (node (lf 1138823) (lf 3228009) (lf 1138823) (lf 1138823)) (node (lf 59926672416805) (lf 864791188308672542) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323533) (lf 747682759824424974) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091597) (lf 9002893894868871446548) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7453250302387237781643) (lf 123158389325854) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1080969475564880044) (lf 1135001672419491884) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 134704738771093) (lf 972891879123910736) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329169461) (lf 8707691955289546227748) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108525670533) (lf 105564055650368) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719541) (lf 1008905279020580916) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 7231763265011608305676) (lf 1810525) (lf 1810525)) (lf 8389533761)) (node (node (lf 303139) (lf 1134992876326076444) (lf 303139) (lf 303139)) (node (lf 14295867589) (lf 8855401037858544992332) (lf 14295867589) (lf 14295867589)) (node (lf 7315693605) (lf 6493992582353198022670) (lf 7315693605) (lf 7315693605)) (lf 3522869))) (node (node (node (lf 4630618117) (lf 3473789) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693907596) (lf 963882476215304222) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100949364644900102929465414) (lf 882790749048438804) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194347) (lf 8560027923010472411158) (lf 16175194347) (lf 16175194347))) (node (node (lf 918828892453707914) (lf 963864884029186092) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93091568025198314593337380) (lf 7084369475098456277038) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511405016791359471638) (lf 7969624018563054534664) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577880279) (lf 9076734923155465437220) (lf 16577880279) (lf 16577880279))) (node (node (lf 118209782145159) (lf 954875276826345539) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 8265006136212335362102) (lf 1466539) (lf 1466539)) (node (lf 16980353237) (lf 7969669056758351577100) (lf 16980353237) (lf 16980353237)) (lf 3375377)) (node (node (lf 1368103) (lf 7822230220953321111580) (lf 1368103) (lf 1368103)) (node (lf 14564253893) (lf 9298122900026426048596) (lf 14564253893) (lf 14564253893)) (node (lf 7449944167) (lf 8560081961807954444302) (lf 7449944167) (lf 7449944167)) (lf 3506497))) (node (node (node (lf 1006706695) (lf 918820090991370268) (lf 1006706695) (lf 1006706695)) (node (lf 131403519221903) (lf 1080987063388209182) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101206733) (lf 891803996086911014) (lf 15101206733) (lf 15101206733)) (node (lf 62129722695729) (lf 8707691947592964833302) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 95667109314694) (lf 954858789453594670) (lf 95667109314694) (lf 95667109314694)) (node (lf 1499191) (lf 8855355985369596788782) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 7969660047360073564168) (lf 6510288983) (lf 6510288983)) (node (lf 7986683961) (lf 7969930285327948841008) (lf 7986683961) (lf 7986683961))) (node (node (lf 5973155849) (lf 138546787237955) (lf 5973155849) (lf 5973155849)) (node (lf 4362592303) (lf 8855401025763917086774) (lf 4362592303) (lf 4362592303)) (node (lf 6510321745) (lf 7674728317161321299980) (lf 6510321745) (lf 6510321745)) (lf 3359007)) (node (node (lf 15637815463) (lf 1080949679992717340) (lf 15637815463) (lf 15637815463)) (node (lf 14564335753) (lf 747682759421771784) (lf 14564335753) (lf 14564335753)) (node (lf 15503777959) (lf 8560226076996030562318) (lf 15503777959) (lf 15503777959)) (lf 3359055))) (node (node (node (lf 13355835527) (lf 100066497314846) (lf 13355835527) (lf 13355835527)) (node (lf 4362477615) (lf 8264961094718503436332) (lf 4362477615) (lf 4362477615)) (node (lf 48933972369477) (lf 1107982275759226928) (lf 48933972369477) (lf 48933972369477)) (node (lf 1085498367919587504) (lf 7969741127546529169444) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1204243) (lf 100066497511478) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 7084369478396991160372) (lf 135802505322663) (lf 135802505322663)) (node (lf 680011) (lf 7969822176946659196936) (lf 680011) (lf 680011)) (node (lf 139104597410012) (lf 8707908156658962727000) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 10478164998020038606860) (lf 1080987068958376032) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953526449) (lf 7896161332227578953792) (lf 12953526449) (lf 12953526449)) (node (lf 1925351) (lf 7674512145478718750734) (lf 1925351) (lf 1925351)) (lf 3457325)) (node (node (lf 1044931881714614408) (lf 819750793317302302) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535388921869) (lf 747682759690207244) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 8707538824106122330132) (lf 1941613) (lf 1941613)) (lf 3359067)))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 1008906378532012062) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132676) (lf 828740405016592398) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590573) (lf 9002947938064399990804) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5167620109) (lf 138549404860446) (lf 5167620109) (lf 5167620109)) (node (lf 12282405043) (lf 9298113870836938735660) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406036) (lf 1044953871208480856) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461525) (lf 7305793448880598712356) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954848892909928580) (lf 963875879145463872) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105565532897460) (lf 8855392017465150701620) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321693) (lf 8781289767206029213708) (lf 6510321693) (lf 6510321693)) (lf 794689)) (node (node (lf 1368227) (lf 774704903049543708) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 9298239989218691383372) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 7674584203072756809742) (lf 15906709733) (lf 15906709733)) (lf 3506487))) (node (node (node (lf 9463472261) (lf 3211649) (lf 9463472261) (lf 9463472261)) (node (lf 26941189349415) (lf 116553870327838) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644899552838074382) (lf 792718756635082774) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943791) (lf 7305658333195195957270) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154239499) (lf 1080958479508570156) (lf 3154239499) (lf 3154239499)) (node (lf 101716973740181) (lf 8264961095818015064110) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 6493893499862860808200) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 6789194543922755797030) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 1008918479804039244) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575925) (lf 7822338321638029361206) (lf 4362575925) (lf 4362575925)) (node (lf 16980353181) (lf 6789194529629104635916) (lf 16980353181) (lf 16980353181)) (lf 3522833)) (node (node (lf 11745419399) (lf 8855256896282189807644) (lf 11745419399) (lf 11745419399)) (node (lf 15638077639) (lf 8855446079352376918102) (lf 15638077639) (lf 15638077639)) (node (lf 7449927751) (lf 9076590795872761413646) (lf 7449927751) (lf 7449927751)) (lf 3195205))) (node (node (node (lf 1543626759) (lf 954848888547205148) (lf 1543626759) (lf 1543626759)) (node (lf 105015105872015) (lf 7822203208151649861676) (lf 105015105872015) (lf 105015105872015)) (node (lf 131956429430988) (lf 1071947981182058534) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584161841) (lf 7969930271034297679894) (lf 7584161841) (lf 7584161841))) (node (node (lf 3288457225) (lf 1080959575597277230) (lf 3288457225) (lf 3288457225)) (node (lf 65424633159703) (lf 1008901980485697582) (lf 65424633159703) (lf 65424633159703)) (node (lf 794713) (lf 7674521149379438624776) (lf 794713) (lf 794713)) (node (lf 7852597337) (lf 9002947953457562779696) (lf 7852597337) (lf 7852597337))) (node (node (lf 1261056277933637640) (lf 1008922877850550356) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 4228243487) (lf 9298239977124063477814) (lf 4228243487) (lf 4228243487)) (node (lf 15101321425) (lf 8707800028486463782924) (lf 15101321425) (lf 15101321425)) (lf 3490079)) (node (node (lf 12416589989) (lf 8855401011470265925660) (lf 12416589989) (lf 12416589989)) (node (lf 972891882010476680) (lf 891797947497889800) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1908967) (lf 9076734911060837531662) (lf 1908967) (lf 1908967)) (lf 3539279))) (node (node (node (lf 7305658333200028598407) (lf 105557613084702) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7583834161) (lf 864785691690139692) (lf 7583834161) (lf 7583834161)) (node (lf 64327135043605) (lf 1062950677531951160) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 6789194542823244169252) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 963877534855512118) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 7527136372163099492404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608356753915930) (lf 8560226073697495678984) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 139104597410012)) (node (node (lf 121506572181645) (lf 1135039058432458864) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 9298122889031309770816) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 9076464695083194810382) (lf 1990891) (lf 1990891)) (lf 3457327)) (node (node (lf 1400875) (lf 954858784151683102) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 891797947766325260) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 7305649324896429572116) (lf 68726792233005) (lf 68726792233005)) (lf 3539291)))) (node (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 130304007577771) (lf 105558351282206) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 972862741193359374) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167084) (lf 9003074038853966594068) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112710479093899) (lf 878297596391964716) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308953267) (lf 8855446056262632734764) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 1099008061853302892) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980628) (lf 7674737337554715590692) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954862087519248516) (lf 1080969474624847936) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 516147) (lf 9298122882434240004148) (lf 516147) (lf 516147)) (node (lf 8389369933) (lf 6789068428839538032652) (lf 8389369933) (lf 8389369933)) (lf 3219847)) (node (node (lf 55528894341157) (lf 8855211860285916020764) (lf 55528894341157) (lf 55528894341157)) (node (lf 47834057990151) (lf 1008923970718318670) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443613413) (lf 9002749776382260445198) (lf 16443613413) (lf 16443613413)) (lf 3440955))) (node (node (node (lf 10000375941) (lf 878296495806578716) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060943) (lf 138546787237918) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436465229) (lf 1098963531296833558) (lf 5436465229) (lf 5436465229)) (node (lf 7584211053) (lf 7969786155846221561878) (lf 7584211053) (lf 7584211053))) (node (node (lf 25840603750411) (lf 1135014320024813612) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702591025317) (lf 864786791201767470) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 8559928836122088685576) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974965) (lf 7231952435987167510576) (lf 974965) (lf 974965))) (node (node (lf 3825393685) (lf 1135019269370642508) (lf 3825393685) (lf 3825393685)) (node (lf 4094074925) (lf 9298077847537477845046) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 8707655913298387664908) (lf 6510338079) (lf 6510338079)) (lf 3490073)) (node (node (lf 100617059360903) (lf 9298023790048298139676) (lf 100617059360903) (lf 100617059360903)) (node (lf 15637995657) (lf 85221681618958) (lf 15637995657) (lf 15637995657)) (node (lf 16040927463) (lf 7969822180245194080270) (lf 16040927463) (lf 16040927463)) (lf 3211591))) (node (node (node (lf 4764917767) (lf 1080949679992627228) (lf 4764917767) (lf 4764917767)) (node (lf 8781442908838841073806) (lf 9297942734051098345516) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430150867) (lf 882802294390292528) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107241) (lf 8781623039076013375510) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5435924489) (lf 1135014320159031342) (lf 5435924489) (lf 5435924489)) (node (lf 93696104730989123407757334) (lf 8855392014166615818286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272277) (lf 6789194527430081380360) (lf 15101272277) (lf 15101272277)) (node (lf 860217) (lf 7674728341350577111096) (lf 860217) (lf 860217))) (node (node (lf 253979) (lf 1135023667417153620) (lf 253979) (lf 253979)) (node (lf 12819292335) (lf 8265060184905422045248) (lf 12819292335) (lf 12819292335)) (node (lf 1013431976714764496) (lf 9002983962463372509196) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309861)) (node (node (lf 15637880997) (lf 819749693805658142) (lf 15637880997) (lf 15637880997)) (node (lf 1044953874766004360) (lf 1062934733338279944) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1974505) (lf 9076770939857856561166) (lf 1974505) (lf 1974505)) (lf 3490133))) (node (node (node (lf 1122437) (lf 10939383838) (lf 1122437) (lf 1122437)) (node (lf 132503030849709) (lf 918828887218683948) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974708232082422267924) (lf 1044942876092203076) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577880275) (lf 7969786163542802956324) (lf 16577880275) (lf 16577880275))) (node (node (lf 3557007381) (lf 1080963973643788342) (lf 3557007381) (lf 3557007381)) (node (lf 3825655861) (lf 8855301945472603127860) (lf 3825655861) (lf 3825655861)) (node (lf 1810587) (lf 8560262102494514708488) (lf 1810587) (lf 1810587)) (lf 16510730430)) (node (node (lf 10551960982613777399830) (lf 783712100156686364) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663171) (lf 954875276826361932) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 6789077437138304417806) (lf 1990819) (lf 1990819)) (lf 3244337)) (node (node (lf 15772000427) (lf 1135002771930857502) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 1062934733606715404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873101) (lf 7674638249566820237332) (lf 132507057873101) (lf 132507057873101)) (lf 3440993))))) (node (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 1008905279020367902) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 738668406630473742) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091621) (lf 7969822183543728963604) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476787339) (lf 117653516083230) (lf 11476787339) (lf 11476787339)) (node (lf 16174686381) (lf 9298077842039919706156) (lf 16174686381) (lf 16174686381)) (node (lf 134705007239381) (lf 1044943973456347206) (lf 134705007239381) (lf 134705007239381)) (node (lf 8389566549) (lf 7674674287159932289060) (lf 8389566549) (lf 8389566549))) (node (node (lf 117108525670547) (lf 918839888039215168) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543157) (lf 8265060178308352278580) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 6124958620587021942796) (lf 1728667) (lf 1728667)) (lf 1024097)) (node (node (lf 1835164) (lf 963856087935860764) (lf 1835164) (lf 1835164)) (node (lf 11953940561512599404548) (lf 8265096220299510841420) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047258181) (lf 9002686725987477143566) (lf 7047258181) (lf 7047258181)) (lf 3424565))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 1135012667535654942) (lf 130303739076749) (lf 130303739076749)) (node (lf 61029271330887) (lf 747682760227078164) (lf 61029271330887) (lf 61029271330887)) (node (lf 1957999) (lf 7305649325995941199894) (lf 1957999) (lf 1957999))) (node (node (lf 774704907278172292) (lf 918841537910636588) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864357) (lf 8264952088618760306734) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151174) (lf 6493884492663606050824) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041811574325428) (lf 8707800041680603316260) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5838921751) (lf 1135014321366990912) (lf 5838921751) (lf 5838921751)) (node (lf 1564851) (lf 864791189248278582) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 6493929530858903093260) (lf 16980386013) (lf 16980386013)) (lf 3514795)) (node (node (lf 15369347237) (lf 8855220867485170778140) (lf 15369347237) (lf 15369347237)) (node (lf 14430036103) (lf 1135039055815114830) (lf 14430036103) (lf 14430036103)) (node (lf 15369543845) (lf 6789194530728616263694) (lf 15369543845) (lf 15369543845)) (lf 3408193))) (node (node (node (lf 13221798021) (lf 864776894858919964) (lf 13221798021) (lf 13221798021)) (node (lf 97318524510351) (lf 1008923970718318622) (lf 97318524510351) (lf 97318524510351)) (node (lf 6510223437) (lf 1062939682415673380) (lf 6510223437) (lf 6510223437)) (node (lf 7584210993) (lf 7231952421693516349462) (lf 7584210993) (lf 7584210993))) (node (node (lf 95667109314694) (lf 918841538044854318) (lf 95667109314694) (lf 95667109314694)) (node (lf 1098979476296319124) (lf 7822338317239982850094) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5973401685) (lf 6493920521460625080328) (lf 5973401685) (lf 5973401685)) (node (lf 974905) (lf 7674728336952530599984) (lf 974905) (lf 974905))) (node (node (lf 3825377289) (lf 131948912164931) (lf 3825377289) (lf 3825377289)) (node (lf 8389107741) (lf 8855392018564662329398) (lf 8389107741) (lf 8389107741)) (node (lf 1843423) (lf 8560117989505461846028) (lf 1843423) (lf 1843423)) (lf 3473693)) (node (node (lf 15637733541) (lf 8855355975473992138780) (lf 15637733541) (lf 15637733541)) (node (lf 14564237449) (lf 698139315229851656) (lf 14564237449) (lf 14564237449)) (node (lf 16040911015) (lf 8560172033800502018062) (lf 16040911015) (lf 16040911015)) (lf 3457357))) (node (node (node (lf 13355786375) (lf 107213926793246) (lf 13355786375) (lf 13355786375)) (node (lf 35737416622125) (lf 7084369473998944649260) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309182611) (lf 1062946279485440048) (lf 16309182611) (lf 16309182611)) (node (lf 132507057856689) (lf 7231871364596804927524) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1225023082331226124) (lf 1080971125033140276) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 135802102669479) (lf 8855446057362144362542) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007709) (lf 8781442887394336833544) (lf 1007709) (lf 1007709)) (node (lf 2072701) (lf 9002983999846767853648) (lf 2072701) (lf 2072701))) (node (node (lf 10478020865789331144716) (lf 1135024762163740739) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11806208975238779568176) (lf 1008911876090347584) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 6051198666989325418510) (lf 1990885) (lf 1990885)) (lf 3326247)) (node (node (lf 15637880969) (lf 1008900880973791262) (lf 15637880969) (lf 15637880969)) (node (lf 1053954476615417994) (lf 698139315498287116) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943787) (lf 6789077440436839301140) (lf 16040943787) (lf 16040943787)) (lf 3473751)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 59926672416781) (lf 918834384642424862) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629957) (lf 792711602964226062) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091565) (lf 9002902902068126203924) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1155085) (lf 131952334995486) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 7896161321232462676012) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 1044949473161969744) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576213) (lf 8781478931584518651940) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117110136348821) (lf 105558351306816) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639157) (lf 1080962874132250676) (lf 12416639157) (lf 12416639157)) (node (lf 6510321749) (lf 7674485122781442850828) (lf 6510321749) (lf 6510321749)) (lf 8389402689)) (node (node (lf 319523) (lf 6420241642551826022428) (lf 319523) (lf 319523)) (node (lf 15369609413) (lf 9298122895628379537484) (lf 15369609413) (lf 15369609413)) (node (lf 7852564549) (lf 6789140487533087719438) (lf 7852564549) (lf 7852564549)) (lf 3359031))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (node (lf 1062944631225090188) (lf 1008918473160097822) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100948774286038799349235726) (lf 936833944576983060) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194343) (lf 9002749780780306956310) (lf 16175194343) (lf 16175194343))) (node (node (lf 7527046286980775231620) (lf 1008900885470511148) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593337364) (lf 7527091332868290822190) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215052822) (lf 8707493781512778776584) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880247) (lf 8560262117887677497380) (lf 16577880247) (lf 16577880247))) (node (node (lf 100065692762246) (lf 963882476215304259) (lf 100065692762246) (lf 100065692762246)) (node (lf 1466523) (lf 8855301946572114755638) (lf 1466523) (lf 1466523)) (node (lf 14832803997) (lf 8707538819708075819020) (lf 14832803997) (lf 14832803997)) (lf 3408145)) (node (node (lf 10847144907794593103878) (lf 8855247889082935050268) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15637995717) (lf 8855446078252865290324) (lf 15637995717) (lf 15637995717)) (node (lf 7986815079) (lf 8707655914397899292686) (lf 7986815079) (lf 7986815079)) (lf 3522881))) (node (node (node (lf 1543577607) (lf 918841536836894748) (lf 1543577607) (lf 1543577607)) (node (lf 96218744414351) (lf 1135030259721961502) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948557) (lf 936839992360697894) (lf 16174948557) (lf 16174948557)) (node (lf 7584194641) (lf 9002839852772854530070) (lf 7584194641) (lf 7584194641))) (node (node (lf 1006739465) (lf 1008901980485607470) (lf 1006739465) (lf 1006739465)) (node (lf 31339772796967) (lf 9298077843139431333934) (lf 31339772796967) (lf 31339772796967)) (node (lf 729175) (lf 8707529810309797806088) (lf 729175) (lf 729175)) (node (lf 958569) (lf 8560226095687728234544) (lf 958569) (lf 958569))) (node (node (lf 1261038683465875464) (lf 138551552344142) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362592287) (lf 9298122883533751631926) (lf 4362592287) (lf 4362592287)) (node (lf 6510288977) (lf 7674737324360576057356) (lf 6510288977) (lf 6510288977)) (lf 3408159)) (node (node (lf 12416508041) (lf 1134992876326469660) (lf 12416508041) (lf 12416508041)) (node (lf 15638077577) (lf 792718755695558664) (lf 15638077577) (lf 15638077577)) (node (lf 1908841) (lf 8707800029585975410702) (lf 1908841) (lf 1908841)) (lf 3408207))) (node (node (node (lf 11208417415) (lf 100060054863902) (lf 11208417415) (lf 11208417415)) (node (lf 7583703087) (lf 8855256905078282829868) (lf 7583703087) (lf 7583703087)) (node (lf 46734814781461) (lf 882806692436803640) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367919390896) (lf 8560036937906308562980) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10134659219) (lf 100060793167926) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 8264961099116549947444) (lf 135801968320663) (lf 135801968320663)) (node (lf 1007699) (lf 8707691939896383438856) (lf 1007699) (lf 1007699)) (node (lf 16980541676) (lf 9003056061838852423768) (lf 16980541676) (lf 16980541676))) (node (node (lf 85837127663780156267462668) (lf 1135030262339436640) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115624272048) (lf 8855392024062220468288) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990887) (lf 7969660050658608447502) (lf 1990887) (lf 1990887)) (lf 3506477)) (node (node (lf 1044936279761125512) (lf 864786790262095902) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 42336231399437) (lf 792718755963994124) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 6125057704176870785044) (lf 68727060930637) (lf 68727060930637)) (lf 3391835)))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 1080963973643681822) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8117504253868195217548) (lf 882790748645785614) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307497500845) (lf 8560262109091584475156) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5167751181) (lf 138546787147806) (lf 5167751181) (lf 5167751181)) (node (lf 12148170899) (lf 8265105209906579554348) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 1062968269717995608) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461493) (lf 7674728330355460833316) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 954862087519248530) (lf 1008911880586788928) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 516157) (lf 9298113875234985246772) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 9002650696090946486284) (lf 6241820749) (lf 6241820749)) (lf 7584096321)) (node (node (lf 1400995) (lf 7822194192156302082076) (lf 1400995) (lf 1400995)) (node (lf 117111747289221) (lf 1008922871206674510) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 7969732108252646506510) (lf 16443580645) (lf 16443580645)) (lf 3522871))) (node (node (node (lf 10000343173) (lf 85766403506204) (lf 10000343173) (lf 10000343173)) (node (lf 26941189349391) (lf 117653516173342) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 882790749182656534) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 7969741119849947774998) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154370575) (lf 1080958476085649452) (lf 3154370575) (lf 3154370575)) (node (lf 134702591025331) (lf 8855256906177794457646) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441649815) (lf 6789041405042750504968) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 7674638259462424887334) (lf 16577650871) (lf 16577650871))) (node (node (lf 117659959222406) (lf 1080976068271767619) (lf 117659959222406) (lf 117659959222406)) (node (lf 4362575917) (lf 7896125297933001785398) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 7674638245168773726220) (lf 1826911) (lf 1826911)) (lf 3375385)) (node (node (lf 15503581351) (lf 9297978754052024352796) (lf 15503581351) (lf 15503581351)) (node (lf 14027382921) (lf 9298167937122211463254) (lf 14027382921) (lf 14027382921)) (node (lf 7449927719) (lf 7231952417295469838350) (lf 7449927719) (lf 7449927719)) (lf 3293509))) (node (node (node (lf 2617368583) (lf 963856087936163868) (lf 2617368583) (lf 2617368583)) (node (lf 131403384938639) (lf 7895990184446622285868) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 828759092217905179) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 8560226081394077073430) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435940873) (lf 1080971124630487086) (lf 5435940873) (lf 5435940873)) (node (lf 93694038668630720082395158) (lf 1080959575597367342) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709622509781) (lf 7969669054559328321544) (lf 123709622509781) (lf 123709622509781)) (node (lf 7852597305) (lf 9002983982254581809200) (lf 7852597305) (lf 7852597305))) (node (node (lf 1261056277933621256) (lf 1080980466318344259) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12953575607) (lf 918839882334961728) (lf 12953575607) (lf 12953575607)) (node (lf 15101305049) (lf 9002947933666353479692) (lf 15101305049) (lf 15101305049)) (lf 3522847)) (node (node (lf 11879620745) (lf 9298122869240100470812) (lf 11879620745) (lf 11879620745)) (node (lf 1044949476048404616) (lf 936833943771676680) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16175145189) (lf 8560262105793049591822) (lf 16175145189) (lf 16175145189)) (lf 3375445))) (node (node (node (lf 1122313) (lf 107215269134366) (lf 1122313) (lf 1122313)) (node (lf 11216124835161333678124) (lf 7822284272944942678060) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 102762974726248130400632900) (lf 891820488761327684) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 7231916400593078714404) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 1008906378532118582) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 864790089736650804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 8707800026287440527368) (lf 1827037) (lf 1827037)) (lf 16577847519)) (node (node (lf 990878240020267148) (lf 1135039055815114819) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 680003) (lf 8855446067257749012544) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 6051207674188580175886) (lf 1925315) (lf 1925315)) (lf 3506479)) (node (node (lf 3154485291) (lf 963865983540641822) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 936833944040112140) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623630434348) (lf 7674584206371291693076) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3318163)))) (node (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125901) (lf 954868679756480542) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 1044920335231418382) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8855504637150434525356) (lf 6125057705276382412822) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95118293049477) (lf 819749701120606252) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308920467) (lf 9298167914032467279916) (lf 16308920467) (lf 16308920467)) (node (lf 48934106587207) (lf 1108015261108060268) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135041812513980596) (lf 7969885242734605287460) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 1080969471201927232) (lf 1237015) (lf 1237015)) (node (lf 516139) (lf 8855446060660679245876) (lf 516139) (lf 516139)) (node (lf 6241755165) (lf 7231790286609372577804) (lf 6241755165) (lf 6241755165)) (lf 3293443)) (node (node (lf 10773348923200854310916) (lf 9297933718055750565916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736546106338197510) (lf 1080981565829988430) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676933) (lf 9076536752677232869390) (lf 15906676933) (lf 15906676933)) (lf 3473723))) (node (node (node (lf 11074117765) (lf 783712101566103580) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 963886874261880862) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192783) (lf 792723704772952100) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211049) (lf 8560081966206000955414) (lf 7584211049) (lf 7584211049))) (node (node (lf 25840603750407) (lf 878301994572759086) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702591025301) (lf 7822284274044454305838) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191327264458147414166) (lf 8707502788712033533960) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913369) (lf 7305739412282139934768) (lf 7986913369) (lf 7986913369))) (node (node (lf 5972877333) (lf 116553870327875) (lf 5972877333) (lf 5972877333)) (node (lf 4094074909) (lf 963870381587415094) (lf 4094074909) (lf 4094074909)) (node (lf 6376054863) (lf 9002803818478277361676) (lf 6376054863) (lf 6376054863)) (lf 3522841)) (node (node (lf 8486322024707295297670) (lf 918820091125661724) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564335813) (lf 96767426125872) (lf 14564335813) (lf 14564335813)) (node (lf 16577798375) (lf 8560117990604973473806) (lf 16577798375) (lf 16577798375)) (lf 3293511))) (node (node (node (lf 4765048839) (lf 1080971123422527516) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959783715651726) (lf 7527082324569524437036) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16309199059) (lf 891809493645049904) (lf 16309199059) (lf 16309199059)) (node (lf 132507192107217) (lf 8707908120375079010326) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5436219405) (lf 98961281540148) (lf 5436219405) (lf 5436219405)) (node (lf 101717107957927) (lf 9298113871936450363438) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159866687700) (lf 7674638242969750470664) (lf 123159866687700) (lf 123159866687700)) (node (lf 729145) (lf 8707746009480191049784) (lf 729145) (lf 729145))) (node (node (lf 1286299) (lf 1008923970718318659) (lf 1286299) (lf 1286299)) (node (lf 1564855) (lf 8855355995265201438784) (lf 1564855) (lf 1564855)) (node (lf 876645) (lf 8707908114877520871436) (lf 876645) (lf 876645)) (lf 3326245)) (node (node (lf 15637717129) (lf 864785690750451742) (lf 15637717129) (lf 15637717129)) (node (lf 5302231115) (lf 1071941932593037320) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 8781695092272004923406) (lf 16040960235) (lf 16040960235)) (lf 3539285))) (node (node (node (lf 1006739467) (lf 5235040286) (lf 1006739467) (lf 1006739467)) (node (lf 12953460911) (lf 7822338316140471222316) (lf 12953460911) (lf 12953460911)) (node (lf 102762974726246480931749908) (lf 1062957274601717828) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880243) (lf 8560081973902582349860) (lf 16577880243) (lf 16577880243))) (node (node (lf 5704491029) (lf 1080971125167358006) (lf 5704491029) (lf 5704491029)) (node (lf 3825655861) (lf 9298023803242437673012) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 8707836055084459556872) (lf 1827027) (lf 1827027)) (lf 16510599358)) (node (node (lf 10551960982613777399822) (lf 810733698323562524) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1728707) (lf 963882476215320652) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 7674521152677973508110) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309875)) (node (node (lf 11745452171) (lf 819754091852234782) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939107644646129676) (lf 698139315632504846) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057873069) (lf 7969786154746709934100) (lf 132507057873069) (lf 132507057873069)) (lf 3473761))))))
set_option maxRecDepth 524288 in
private def p28028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12e47ec4ff98fee0b348264ff78282051c7148df701de00f40b8903902291d8e735805100ee099406a80db03d2365469887631d463fdc2dd837300a2063c7e78233035e1d9c3d187c10742128c7a88e289fef16ec1b982cd05d240f4714876709461e8c3e083a08ec7036c69880d51b2a02042dd8051031e16fc81983c51d2e3fe43b19029035d1d8e06d8d3106e61d8c3b388230f461ed43e0838707120e841f4849d1fee3cc48094ff986e6014416682e9207a38a43b188230f6a3fe409d803d1bed40468088e869fef00f406a8ff71b29416e0b8803d0151091e123821d010e081282cc58f1d55415e02984a085db19ec19942eb85d60bb4199505583c63a1a7d1cfa30c3d414e24782bf0d4541462ef861ea09f177c31c504d8eca40f2825c65d0b7a18e2824c2070c3d411e1b08700a06f19dc81b504583a23a1a821c201066541061dc903f829a3a8a81bc6a308d6122481b503d831e16ec0d8503b828e3f646fb503988d6122c81bc3891d2d40d641487fb0aa140ce01483c51d2d40c61748132a05f078c73d502d847206ba815c373031e16ec0d883a1059a127435d502984660332813c7bf201606ba812c14d1d0d408e0b8803d1f3912861b985b909420e827f2c18f1fc940862458114a03f1b3c755421b84360cca80ec2e9203712e409950198b861b3c80bcf311d55405679a87bca0273aac23a8df6a0230504714500f8f461f02806c6bb0b863e32805c7f70ec940263618eaca00f089420980aaa00b3eb44045003847606ba800c5750d393ffe31a857e9ffb11742604ffb88e20e227fcc029070e0fa409d80d501b637dc6ca8d311fef05c47e44ff586da06127f9c6e10daa3a1c15f8eaa894b16e425283a09f4306347d04fed831e3fb27f8c007000604ba7f7c00302613fb62d9805b03611a9e27b813786be1bfa099c137001e04ca350c0ef0225189635385670d41188631285650c413fae2268525083d3fa6416876d902e1db27f3c6890d162dc27f2c7610f7606bc05d8fbe9fc707dc1214fe18b4e06aa7efc6770d3d3f7633b85a30d3d0b8e17182e106653f6e1ae82f09fb303bc09846d78dae35146a386d51a9537462218dd09faf1b746eb4fd58f8a20a43e74dd1817618ac6e84d618886112c2248b808daf35846ae86d71ab1358637086d91ac1067e0c6802b0422067a7e9c0ef02313f462ef86229f9f02040614fcd810202aa7e5c195037f172c0df4f8b86b23e2a3c9c81f0f253f2604080a89f8f058c0af80a89f8b117c3414fc3810203127e0c2330c713efe2dd8fbd86e60e7a7ddc29506653ee60228114903306542e3857e8efb20643be4fb78ba206bc7dac0cb10111dee410877a9f6707e412c47db903e1f6a40ecbb508822e7a391c72310393ec61b883869a3f00ac0198d1e9f5f1d647d6c8210f753eae27e8509082d3ea60c6819e9f4f0dc42c383869f4b3c1c31c4fa3843a0cca33cc6790a153e861528589005e06827cfc6990de13e76077811481630f7c28883fa815b02b400280b09f37111c0734f998a921adc37f4f978dfa0b9c1304f9582ba0d4c091817c9f2705741aa80c102fd3e4634a868f0afd3e3e1ad85470dfe170c29386f30bbe3dfa7c6c5471f113e2e0fc827b04bd3e261ad87009f0f15040ae812502f63e162558f839e5e1d427c0c5310de53dfe37886f30cee16742bf411d850619b208bc117000e047238ec015001e031238dc0010e3a1c6a7bec5e507cd0ea603883a88e77207c39d43a986f612ec2e483a89ef716240cf4f7986be1bf27bbc48d09bd3dd6043824f01853dce098801501893dc60c4852903093dbe14e83329edb0a541794f6b808a04627b4c0ef02693d9e1bc8193008e007a7b2c59f081e0e627b1cc230a153d863ad880a9ebf1fdc3db4f5d825e0054061475b90461d6a798c6770d751d7e02182c102311c86390875e811b058c0464089811203123a6cf310e993d6e7928c109eb314f42a18a889eaf0d641b7410d821a1d327aac42f1ea71c943a94f51818a00540974f4f8a921c02381c1bf0b8e172c3814f4d832a06fa7a5c6890d3e3b1207ac0f5025d3d26077812e8f9b1f34086c8330ff1041e0868107003d3d1e0b281869e8b15d434f4f438a56124a7a0c5c91e7f0dec1d445cd86f617341d44f3d832a17340df4f3b8a4a113420b465b8dba196a79cc8330f991e3633b869c8e531ca43c64f378a4e1bca79ac8230f693cce3fc87e190661f823e9c7430ff51c9639287d28ed720a43b54f31906620923f4c8030fd13cbe39187e48f2b1fa440187949e5b09fc1b74f2b8f6e1fdc3ae4f298f0e207c3a24f278f6a208c4054f2582c60312791c5df0c393c863c3881f10553c7e0fc825a9e3b07e430b81a70455205639288149e37065c0cc83329e33139439a84330e521f5278bc1f904593c563b088210f653c4e1f1850a9e231c9439980e68e8720a43a14f0f834608a2786c2af0f4e1e1641487849e170df41bf850a9e1311642554f0783f20cca782c15b0a4205aa395c72b0fc212aa781c24306460b62780c29105b1032e41087608193032400680ca8f5f1ca43d747798e521de23bac8170ee91dc641987709dff117424a48279052209a77ec06101893bee3d2875590661d323a4c8030ea91c9e39387489df3056c049816d1def039c77ac74310521cba779c3e10829) (ReplayFast.packedGroup 6 0x39ae2dd805f08463ef2714c05f207937de0c98fe0833f16340cf4d9580be3efa68fc02f1a3d34c61be8f7c99b7150c7c9482386f23d9207cc16101f108160cb820487cf0df41f3417782be05da0d5c19303550e661bc839885430664150446986fe11a2123c197048d20461af8f988ac301cc79e446f80b2017c6c541e383c63a74237805f1cd601646ca82550ac2018c7a887d98366032225dc45d0979078e12a81e307763a8a0f1c56103c61b8436486d51d0e3ab475584bb0b0b17241748f308ac315847438e29028a3a8c12a83bb0b0a017474e456184aa073c7148e6b0ac2016c2c247bb806219d23dbc17102261d9e00a80a68b0b09541dd846f83c620448208e870ece078c23790088973177c30d446f8fb24104743846f03c63a742d88255039e12e41748e6b0f6a1eda237ce290b0a37dc09e8e8708de1d9e73d81e104a911be71485851bee04fc75187d9027a3a1c12a846f039e39aa2c2c585208239ec66d82548b0b38a474e81e3104639ac16a8ead08de16042c285870fb23aac74b8ea3091e19dc7f986a288df3a740f185b106e61eec3d18767207a049c2374823a082208c7434cdb83c23a1a411c1cf04a92086151811890231b6c751480f8f461d9a3f2c3e308351f6612a81e30b0e40923ddc1e30b6220443ec47b5831e08ec3218fb688e73ed42e8446f87421efc3fb880f073f19542e843898b86177c2bf438780620dcc4058809104620843da87bb070e0e241d0839f08e611bc29f83df09ea1f942554807a00a17423eccf750ba11ede6988ea88ec320a43ec467586e2161c7fd425584aa158682c8ea285cf0dcc82a42d38b960b9c798425583c6095481c82d284ab095473d8cdb1d4a158402890188ac3078c80485611c524074752462986e20e222b0d01f204e39ac66d8ea505a604ec6fb85c903c616cc1d68e9706e2161c01485610ba2202441087611fda1b3c16690168ac3078c2d9818f1d4e1edc3fb88070eca06bc7f682cd0d7634c433a8ea90c521582753c1e30d9e3aac15f8ea6a04f409c752ce871d4a0b4c038903b19b540de0388fd88363063c0d84763831e16cc3b14ea783c640dc2ce86491d4d091e2f18246a04f09540e48e7a85a70b4c80fd04d1d5940660e48e6a85a7406480e82d29ee7063c7b9823f204d40661698e2919b6078c2e7813b1bee407c1eb4d31a032078a177c5c3209d0b4e74381e305de0b4c71484b90d963ab2177c1e30b9e07bc7438cdb1d4a01bc81d41bf80de065417781be84ab336c6988254a0b31b6c0f14d3183c605340a181491d0e38a46fb80ef0daa3aac15f80db1a6200f40b88112a0ab128c1d0425584aa3a8a801c18f2005414e27a87e58fca207c3f8504d8d86078a822c5b32035410636e81e2a07f161c2d686430ba140d681a87d8a03f407c817c6770b46414a7bac65503c53d762f0850a84ab09940f185cf03e640bc71481ed04aa336a622c21f06650956172806f188a03546ca8f5d01ea3dd412a8332a05f09940f185cf03da40bc8199039896a4022819c0730b9940be66d813b1bee09940f185cf03da0f5c0228379032a035406d8d951a6201ac040871d003d40b61b181849027208c40950118a963f961b181888f3320cc3cc83249d4b38a474382d38282336a0f1cea505a6078c7f2806d1b2a019c66d80d5205d3f960338cdb00e240420f1c2d31d4a3f940f381e2a04b0f1c74b41e39d4a0b4c66d8fe503c640bc03480d51b29406e0c7902c83c7336c71481431d4604ec6fb8fe50006003c0f18e7b01b634c40b88113022a0c4c26e818a9ff3029408a4fe59d3a409474380631c523fe40328e6b0b7601846ca80631c523a1c1b9804b0006003c006813d1bee07947f28e7b104203443d98d31078a05c474b8115015211ac80d83e9070940967438e9d19b640fc743804b202201bc0348e6b1b2a16ec8198373028e37dc0678fe51a62208481187b3204940c61668132a04b406c81c4f738b6a10ac7de449b8aea18e2169cea505a6336c1de82d319b63a940f38e9d1d0e126c714837303a639ac02f85bb07a240948188f73074140c624e8fd8a04b3a1c751814b1bed126e02e837303a639ac2dd82d1207a1d9c3d187c10742128c1e88ea2892f125c27c849a9ff305147514f739e923fe43df477b8aca18e2208c77b0ec10b4e75282d3208210423b1c2d103610b4e74e82d31d46053420842d385a610467438763205d0b4e2088141028e38a46fb80ef2036408c69880cf1ee6365473582d3026212e4756501b8916123482c8e96a0270c4c0c2500f857e123435144a5856a0cca169c05105a60b5481e8e290ece403c252441188223a7480d8d3101b6404a80dc4111d3a3f0c6ca80d5202739ec1dc901a9fef05c40c24f7381b6073473d45b98ae215cc00f44a58b72014c252441180f210447568053202639ac16a8e29031e16e47fb8d31019e365425287bf0fee1d9481e81af059a08cc7ae44a586e60e8424e8f7285ab0dcc16a84a5207a402e80587be9fef104475687631cf616e40298fc31b2a3f9441087b31fee406e751814d20a93fde1b98ff720a9404e0e68e7b0ec7035406d8d951f8634c2208c41103c63a1c0a68141028e404c75144119cf640943b19045207e050471482ef2035101620884050a15409674e83b91d4640940a18e29097640c2809ce291bee)) (q (ReplayFast.packedGroup 6 0x8cc40f4807900e3ef26f9cf270ba137c6015820b1f5100c601882a50341367e3ed87ec9b3b1d6c40585d09b371ee439081a09b2711c43144d9184ae030a699c5931f523cac3144821806618a40d0846b1041160e2d98582883f1e4416c4419883213ec20f4c0b8b76017c11d8421103d205e12b846f8b8e3d320e9cea91cf503b62d8880b10123cd47d68fa7087a3ef202ec05d05cd02d623780b503a636640e780ec88df02d40e9846e8b9b1d2c0b6446f816a073c2e681e31a66205c1e38c0b08dd363e10f8d8d8bc62072605c059084616c47de8fad1012302c74b86dd1d05302e32b8c0a902f34cc0f180b501b239fc40b8e7c9b170a541614d77853a3f122e6cd3303c6173479e4d67840215fa699c1cb0169302e73f86dd1ce9301e2478398906715b430d45cd816a01942e648298bce20760418204902f1b840e78e748f77152c225881c8ec70fc47d346cd86be0cca365c1650b0b152c0c342d180c63f620d8c5c51e7d04d615f8490816b01ec05a83d1077a07940f381e3026a398c6c5413583c604d46c78d97036205146bb41b19b2e052c7ec8d66826b04d41c38e851d3e37d40a28fd91c4d04d673c8e7d1cea108c1688e871c420b3409a80ef029620ca05ac1e3016a06c42c2464b8a46124a2c2cd9908df036473f438780ae20a20d8c0b503c606c41c38d8b1b1a016c2d9865708de364c16a8d9f0db6365c1e38d910b0e3a5c3da88091b36032c7d685c3100619dc3678d9c88df0eec36d8d96870f078c05a83871cc6078c2d986db08de3a8c32b876501961efc4048e6b1d2e3a7c1e38e9488df16cc365438787760ec432586db1cd906c605a81eb00f6078c2c281b11816301c6bb8d8b1b1a364c2d9865708de1b6c6cb83c71b22161c74b880901963eb471483a1059a1aac7b483871acd06c60f180b503d616146f88e6303c616cc36d81b10846205c73c8e9f1d460f1c0658e9510123a5a0d8c1e30db6015c81881b08d9739e473e8e6b078e3eb46f98e76836316cc0d88e870196205c74f8809078e3a5c74a458587760ec4365864b1aee365c36486d51b3e16146ce46cb9c3e39b436486d51ce61614738464b8b661b6c73e8e990b073a8c32b8ea6816b078c0f080b50b0636647378e8b05a2192c75042d188460b42325c1e107763abc0a28e8a8b07078407680b503c6160c0f086dd1cc9160e0f085b30b061b74741864b1d0a3a34735464b80f60eec7448f410d99160e02a81e107620f1c2c18e851d12108c16a85b51d0e3a4c74782cd0b861b547988e908b0701543b187650f7e39ac3708e9e816b078405a8d9901db1b746c740b583c2078c05a8e2d1c3e388c2d980ed1c4e39ac7d688090b06192c7124583878e1b8471540ed83c201ec7a086ca816b01ec0f187bb0b0634cc7508e6f1d360dcc21180591cd6063c77c8e870f7a1f04166880f026a06bc07680ef1bf200c405a871a9a67078c6998e691cce108c02c85b11f7a3a367d68df39012192a699cef900ae078c6999031036134ce3b280cb0f7e20247358e950c97194c74b45838f7634cc0f18f6503c201ec03e81e30c963a1473284230b6239ac7438fad059a202409a8015200e160c746464b878e192c3708e6c8c970f1c03d807d03c63be43708e9f084639ac7438fad059a202409a8015200e3ac42c1c5830c9617423ddc1e100f60eec1d88e9d1cca015c7ec8e8b0b663a247418df31d661eec2e487b30daa032c74881b10cee0b3435d4e9d8dba3abc0a58fd91bf134ce0f081e31a663d9436e8e851d3a39927b2cea11cde3a762118e9c9a67078403d81e307763f646998f731ec934ce0698d329ee7052c3708df89ecb0ea47594e7b805a39ea7a8c58f0c51398e06c8e629e7b036473c4df19c4e108c6f84f1d8b0e1ed24f9c23f13e53be62d985bb1d4137c670f80571c4e37c471042d185a23a1a759c6cd1d113a962388ea49d5b13fc2ae4e31a02a0e82365ce2d1c461b2c71846cd8d9a3a4c3648e8a9d57151c2ae408d87c60232754cf271d2d3a9e7da8e969d4b3a5c2c3803110163cd43144ea380ae411274ed0311d0d3a5e2c385d09d0f36548058e289cf70fcc7d34df59d3e052c6fa4df18b7608e440fc81f1b291b3636686e11d6537be1ae82f2906711bc6f88d671bde20a673585bb0472207e3e0880f035d205e73c86571d41200e02f902a900316747d147f78b863ffa3fac35f1f2d1fce1a18ef88f6f00f43db47b58b661ed22dac5b51ee51fc60348f508e07065438142d580be0b520c6c18d1ef51fbe7c78f8c816310e4058416b82b605aa0bcc15d02f105fe0ae817e8dd71b9437541a1831a06820b6c15b02d905be0ad816e82cf056c0b3416982b605a21c2c37107090e2e1b8838a830305740c0417d82ba05f20bdc15d02f50e861b983a0835f063c0d747b184f23c721d1c37307451e5e3d887968eaf1ec43ab474b8f621d2a39fc7b10e7d1cd63d887348fbb200c40047c990061f723d1c8030f911cf6401873c8e3f1e8c38f40018fee00023dfc7f70f7d1f1e40b87c68e67205c3994787903e1e1a3cec8290f391dfe414877e8f8b20a43e2479f90661e7a3c7c8330f1d13d63fa84f48fdb1fc427a47a18fe613d23cfc7ed09e91e763f784f4864b1e84192479b8f3a0c923c0c79f06491dfe3cd832485271dfc149471f8f020a4a000c71f0001) (ReplayFast.packedGroup 6 0x57c4c9803700720cbc07e8a5f20260b0a1d7c0210a1213f41978bc3007600e401b841d17e60ebc5f58be70cea2fec1e7889b03ce2fc4161830914bd19d60c6875d1ebe1d8c33a8bf7079a2fe25e0c5b10ba1237606d80e117ed22ae06d8f2501aa2f92454cc191b223132452c15f01fa264a44ec47514fd219e0b18d9090cb2194023803b179521965e9803918810b961728ff0838b0714427c50307df0cac38043af875e418c5fe43af8416083c62340cd82c603320e2c331045a14240b084fd02c607146338bef07de30fc108884f083a0de400f819510ca31241d7819f18be1d642dd805f019606bc11980cd11520304608484f987e08440b08163114a0fd41fb8c6118ba0de400f819511390fbe5f78c67066208b4284816102be13f40b181931ece007c20e8c5d07ee229c049884e838b0fbc198822d038a05840b18867041a083c5f581931156007a463c5dd07ad22ae107816302c208345f58f6709fa142420e8bed06620cac792825917ca22ac11c85f5118d22ae5f68331065613f412c8be504721bcc46e4867866208b40e283ef178213f4284841d1e4a219a452c16102c62294453801e9137226c1fa83f117e5226e5fb83f718f1219e19881610656058c12c889b10ce007c45488651d462292433c8ab114e219c751c0c1182e0fdc5f24bc1866208b40e2850902c2057c27e816306f23d9c00f88a91076227420d88a5087a02545fb48418c7220f6792825887df0cc411681c502c2058c5fe83ef003e064c623820b107a31fc0c98bfd066208b428484fd1082229420d889d87820f0c0f6484182be025441d43af87620ebc0f6483d866208b40c98c4717fa082c0af883b0a1213f41c0841d0cc7025445243ef866208b40e28c5317fa189c0b1837906f631fc644802d0b76017c1f78c470416164c7d486630eb10fbe1f78c9903be4192331c0cb2036198a1f7cc5306f6322402f85bb06f231fc0168bc1066205640af832b0b0e20f47af87bf0c523ec473d8fbd0742145c1f784590a7e1e743e78433016608e412c88410132227241ec05f0b76058c3b28ea30cc706bc8148c20838b14240b084fd02c6065400f8379083a198c5fe883d188e0714832c0db17b920f60af820b20cd198e27e850906f210741bd9065041a1634453883d17e62fd4019866317f619342d890699b3a0632331c4fd0a120de420e820d114e20f45f983f10cc62fda41ec15f041a20f2331c6630ca222e2832c37b06f2057c832820f20cf229c41ec095107941960b0815f17e62fd45f5858b038607140e38bf117862fec014864d0b6217444058f350c5211ac0a3811517cd226e0b08163113a226c00f5063841a2faa830c12502f53e7e2968f9ea0bf02640b6503d8bfa18242bf4e938872144404c816d1d2640f282ec59f0b3a124282cc5e50a1541560cb819504b1414628a8ea8a09b117426c8492a08b0b04805504186f20df420a503d8a223e6281dc6070bf615fa81cc6910d2e15fa818c56f0ac61a8a815c60d0839409e28a9024900b1cd440244c18a0a140426050258686024c0b6501f8cbe414280cc459099211ea80bce670a1520b628e882d1f35405629a86f2a0130cdc1339008a01716940d543eb89da0fac23c42618a921bfa12ec26106520972804c1f7042d401e80181e8a00b18cc82350038b3606aa7ffc547208d3a560fa8e949ff70a440c04ff388ca03e27f6c5491f11084e04782128ef3090c3bc84329fc31bc43798e778b3a39dc30f4fbf8cfa11a2742c67f1d093ede3a482428f231dfc3c882d68e931d243bb4fb585220bfc15647c98b4a168437a44f1855e1e0c3c587990f9213c423d4fa383ee09ac10b4f9b8bea14743754f978ed61e147cb4f9987be0ff27cbc21706460aba7c9c59d20a13e3e35786b51efb182c2ff857e9ef7177c2ce861a9e4f149c2a3835f0de61bfc38086031e4d3dd60d182c29ee71c942194f698a02106a394c2af0e521f7a7b2c5270de106061a9854102521aac0c082d91ea31e4c3a84f418a4e3ac279ec0c91b653c9e2e18f7e9e431d2c3ef4ef988ba12fa759c3df08653ac630786f29d5f3d4c2194ea981fa05aa753cf21055d3a86194822a89d713ac1fe449ba01a170c24d4e9f8bea276274ec7db08ed120e241850a9d37049c16c4e9985221e6274ac1ad04b51de63bc87d49d271f1c3a34e9187ce142a416c82d0f8e0ff2747c7430e711b666a48d5b0db2358a746c1b304b13a2e392842e9c6b025c05b826902fe3e6c0bac7330ea5013e027805100a638d208dc03d0236057c0ba850a9d1316ec0d74e879f761a8a742c0f105413a0e7318332902f01ac40b424d849a03223c0c2430eea1e026cac4430892365273fc5470dfd39f623a8f509cf31c943d04e778aea1a8a739c0bb016e2842738c55b030d39be2b7849a9b2b3ec480a8d948f2b1e5425548218b262082736c3331cd719ec1504e698fc6129a6f8c5891be1169e2d380470731399e0428d309ccb08141994e638bce0812716c5750aca1a8a715c5890b5a190c6ce8df09c4f00f40b890230d4211ac1518d9b0c51201e2c38e268c8316b43208421100d0206040806b0189389e3148fb10a2e11641fe87c70f4138862db9002854f0a9c7104e258b263ec270fce1f035d38862c881a09c3f08cc0644df987c217aa17ac29505e937d62388d32903f))) (q (q (ReplayFast.packedGroup 6 0x1db43d5438b87160e8c06780d317ad0e8e5e180d717ed0e2e5e28be501ba306a0cfc16102be40820c7c15f030d04e62e3884080ff01fc09a813901a203545e14139826a01fc015813917862f9446e806917d2057c0a18e7117f104e609a807f0056012c0af80df01b62f5c5e2806d00d601a45ea8bcd179216ec0c3855b17b2128c09c87c1101e387a09ccbcd0b760e8209ac07f0056018c03380610272063c5f6813517ea034460c418f831e2f9406f8c1a831f034406c8bf682732fa40688c02826b01fc0158061031e057c0c2832b09460dbc03f802b00c2063c0af818500ca000c09c8135027e309a09ac02b0006057c0c28503027201fc030818f00c6141c03384bf06560cc40328259026a04fc5ff418f97f2034460e413982c2057c1898112826b05840af80d1047227dc09f812317ce2acc186811280ff00ac025833102be140c195850717de04d460880cf01a62f3c630806300ca019c5f68c351892096462f8c63097e063c2dd84a300fe02464fb80bb146d01fe1b9807f017202dc1d189a50f7a0484048871a826b01840348bcf186a04e40a18c62805700ac1c583cd033e0f0c03e85090662057c19584fd0a0e06140c384531e760dbc0ed8135062608a42498fe10c41367605c8be49b2337c42c48d9c98fb177c8254c4d82c2058c1bc803b003d00ae63e802b1e4a313406c8be4989b313463e4beb86620cac5f54c7d97ee00ac0688f251835313606f802a97e73c947b1438b97e62f0c015838b18992fce015838b11b92fae12d80cc9157008c0148bf2914b3d1430e48038626045a1c5c38b109d0e465e8832b06de191c1b28ac2871700ac0cf85df0cbe0e2c4018391178603444338bc4913b009c0118bea87170e2c0158bfb01b62f6a44dc0432089210632f904e900716f4198832b10811d8e1f490488b7331ec1d98c7687170e441c545ab9e4a30222c5c5750c450e46792802b01aa036c5f2438b8b1600ac1c58bd30db62f645e183b307222f5a2c5c38b0db62f642e78bed07ad153e02f87b48813140c19586fe8723195473d8f3510163a5c2d585af0b622f8c5ea84b51e7d0e2e36d8bd9178600ac0cf833102c2058c7b382291796082c2c48df11c561d6c5ef880b0bbe0e2c31d85d10b5e16c42d986cf0dba2f8c5ea8bcd17c22f4425a82d28717167c1bc816102c6187c2048bd70cae22d41c8801e83a7011435040498bbe2062015c02b02be0cac1b78184805701240158c6502c2074c09782e90d9231b20e9c049186a074c2a784c5071604d60b0815f09fa141c08a81350225153e61a802b18ca01243648c6d027e30a481786d518d5074e0248c3503a600dc1c5c13f1851074e61a8143179d0126024807d18c6074c5f7420f8b0e162462e8047187d074e5e7813982be03747388c608093318c0248bed18c501260158c6517de067c198816102c63184024801f032606542b58579045231242d98139078e0e2a09ccc6117de142427e8c5d082e074c31d861e809331840158c6517de0de41bd8c5d18be194c73d8f35101616c474b402b97de14240b084fd02c60124015801f06f2317409c8c61082e0fcc1078c6307a20e2a107c4c518c2140c27e855d0a9e24d209ccbef02c60584024802b003e0de462e802d06f6317c2bb857b038a067c2ca83310cca0f2c6318139045230fc30f859307d23ec43d980cb1f5a0f3c5e79057029a31b462c81d11006312209ccc6303ba077c62c814d179d00ae0158c63079600ac6318331032608a42bc819f0b2a1424281832b09fa0f1420b820f0c3d00ae5f78193187e00ac19882290af2067c2ca85dd0c3e0fa409c8c611f560f241c5c0dd179d04e60c98c3f07820ed462e8c5f0b2604e43d98fb0841f19743804139832a312402f85bb02c2032c7d6805d074230d424e8139059a38a20e2c16102c616e20d2c56d0c4501260e28c5d0042067c2ca83310092318c427865d0bbe06945e78039006e08a461f8c290c3e164c23883e907161ee439081e7006231620d2c04918c6083c0a481a51851083e3b18bee834b318c0b085030a0e05340a183b518b230d40988f4905d212f2024cbef009200dc5e783cb0ec501260e2819f0b2a213c32e85df07960f447d58049034a187a0e2c3c50b15067e0e2820f17de067c62e858b00762f3c1df876381ba31822c5c03b179e01144328c28833f083c5f78c67038a162c1fb819f042230fc01c8043179e30a43b188658292318a3b1c0211f621ecc0658043185200e45e781610276051c61a8c591fe204c40e182cd096e31247148c5e833f13f42848381083a083c5f78c6707ee0714198822d033e00e40218bcf18521d8c0a38c588ec71d8c61482bd114a297a3b1cc29070213f42838c6b093222720cfc20f17de319c0e28021187e0fdc2c5819f0ceb1d747af8fb0841f083c5fe80d11e4a3082326cbed192116360678c20875f052464b420f838a0cc4116850909fa141c45583af0cea226c01d8037083a124c10788650ec60f3c1db8c7d0b1a31da107c20f07ee29fc32680d11e4a2ffa326c15f01fe264a2c6c58d0c9a16c46ce819e913707144558331045a226a626c0df17ad19d6198822d038a22ac33a889b875e3c940688bc48ceb0ebc33a889b17db057c738489b80761d8e06f8c788ceb13f4284803b083a00dc10783f70cea0f3406f8c2e8ceb) (ReplayFast.packedGroup 6 0x1b22370c1ad00062fac06a8c191836302c61145b9800600ac01283b5077200f42dc80e1185d16e60a480e119191026004800b0b2a13f42ef865d0812028e30d80a30c3900c62c980308b570fa410380ac841f064c01f801e804b009403f820f18c90b96113803f014d083e107800301aa3f0c60f420f80b203841d78c8e82b30104026c4131f8d009603f807700b2057c0b1804d06f6083c17280210052009c0128be91786056405783ab044e0952172c20f009a01fc2d586e105ca20f41bd839b17d2010401e8c79185a05242dc42e580fe01342d5837b0f6a2fa4020803d007e3174640864305c91ed603f804d041e16ac370816102c6201c7b383ab03c6324c6308c4f0b121ed2403cf2518ba035460b46e180b22f0c0018fc68b57083c026807f00b216ac001806d075e201a2d5c6e1041e01342d5883d907a219c792872090cf01642c6c3310656163241ec05906620cac630858d907a16322d5c6e10b0e083c03f80770b563184432803f03d921961d780588b573c9406a8c0d0b561ed602887b48dc3083c026837b00fe2fa401f86e100e601dc198815f06563c9412f856103e60c440c246e186f62fa401f803d00e6219c32086e1100f3184390c0d518351b8602c815f081a0ecc05682070dc2035443246e1981237d460e4641985203545ff45ab8a12140c27e850717e50b966208c2d0b1232042d685d110161d6c7d0813b18de0b9461b442781ae3f0c608420f841e000c070842581ae3d6a107c20f00fe0aec02c815f02c6038405386411e561b8215dcfc700fd083e03f805901c2109a0accc41185a168411381ab057607c2026c07f084a05640268021005203845ee8058809b01dc02c815f02c6013407080a9075e029c2d58207044e1ee410782548b570fa47d38bc2831b089c053404d80b2000c01e818d0e420fa40268f351f4e03845e1418d807e00f40018207009a1d6c0c680d50b55013602681610f7a035440385b107421274792813117fe04ec60148079e4a3062026c16300a6014402688a88e43057c056415982b2317a370c3e908263e9c62e464180b2081c113818d187d109e0af81630dc10566029805902be058c370805902be058c0ac80a9014e0fa42098207044e31747d38c3f0f72083e390818c82b316c45df808f02b2057c020803f041e317461f8427015a081c0c687590eba3eb47af8fbd07423ec41ef853f087a201a213c04118ba083c2d8805907d210347d88c610f6603b47d68e9708863ef2212c07f00ee01645de8c5f18d2014c21380210849109e0af816301520ebc20983d6884b16c45df808f00b205640af8041007e083c62e8c3f0c82318420680ad040e06343ac875d1f5a3d7c7de83a1084e10944034bbd80b2142428184fd0a0e03540708bfd177a3d8c64986d5075d30860c68faf1f792ef62d8805902be190c5de8bc31f8e02b40108041007e081c620858920d12ef62d88053011e0564014903f0b0e202c4048f351f5a3ec47de83a107d2109c2128fc7100e000c7e18bbc97fb01640af8c8b190610341d7840b015a008401f8c77040e310c81f8f6103192f767e38bc3881a104c63c46e1804200a40138c5d187e104c11380ae8dab000c79246c989fa10267bf84088b1b177c2e2865f0c71092e330824a879f057c0b183ce833f01140cf424b8b8e092c82743cf844a029a1d7c40d1f8d01c633385950c3d01762e1863880b30164648858d17ba0edc64483cf193216c41e68c9702c201c43d98fad00ba1b2461d8c9f0dc2018c63a82e9025d01c602c8c910b1a2f741e68c97075e31fc0388c470b2600cc0b0815f0c52364c2358c310c9b00dc08a458d82be163464b818700b2156c648458d9786163461080691e4916360678bfd075e31fc0388c470b2600cc7138c5280e301c401c8bdd000600fc2c6407180b232440388c99079e0f2c5ee8c9703ba3132038c059192201c45ee83cd192e1b5402c8c9100e22f741e68c9703b631d4326814b186119360b0815f0582044a038c19300b232440b081630c9a32241bd83b3003e325c0388bc28c9b01dc2e783af073619341ec4c53829230c21d7c3af1862011402c8c91078232641df8c9718a61b5636a8c9c98a70ebc618816102be123c08a43af80b232441e18bdd077e0eba626c14d18e9309e0af8ff48c9b01643264bed806621f671287b90e423ea2205c04108163f1a40fc33102be058c05480ad007e08aa2c6cbfd1e4a1632210c4890d4501665f6881f00b201ec6264059884230846138c89084601645f6881f079232642d88fbd0f82203c0ca887d18a602dc0d74c27903e0ec45f6c42117d92fa60b08163032a01cc00f4be7806a02a240fc43709fa142420a842118422f9c5fe8fc7006a035c5ee4421984e3c940358c5317d2319c1268c890b76017c64d8421103e0322613cbe717fa10dc5f48c6717ea058c036827901852fa65f48be717fa10dc198826504562fd6284815f09fa058c05680a7008210525f4cbe717fa10dc284816109fa058c01f8be917ce2ff45fa8c21184e03646334c27807e057c0b18c2697eb2f9c5fe803f02be058c5fa8c67184f08840534bf580c203845ee4bed97ba035c6104be99ece10547e34be797ce03745ee4be781a621046104bc3828630ea46ec06d019921060308f248e37096c06444a398c2324c7108c4e8747)) (q (ReplayFast.packedGroup 6 0x16e0228c0680af376c3678dd6809b05840b1820e80970a2c0c24029871a0f72011c473035d0086011804d00422f5c5e7804b01b22f12010c04b0052008c0268bd900fe0164198815f0656103402b825900b62f541bd8be90756008401e803f17a62f1c5e580ad08e2081c699405b8046013402d8bdb00b22f3c03f85b1075e0104057405b80960cc4195805704b2008c026802917b2074436f8bd080af012c011804d00fe016402b805b0cca17040518409075d028e0e88bc5179e2f7c11e839080b7015c0ca805b004601340258bc500522f645e7807f17b6028c5ef823d0c8616b408d8bd506f62fa41d5803d17a63a945e3411b82c2058c1cd842b1196007c02083d88147015c09c805880af016c011804d00962f140148bd9179e01645e6823900ae028c5ea8e890eca1efc2da84a117be2f8c32f82ee81472f345e783ab0b1a2f4c5ef8f1d076a2f6a02dc07f00b2000c1d7404b80fe01642dc8003075e008c02685b900da2f540148bd900d22f240358bcd0b76140c28384bf00962f3c5eb8c0b05ce0b545ef87c117c6203c2e18e29059a3cc43688be0809b01ec0158fc300f600ac0c6805904aa3f1c20981c702c6057c053820707d20ebc0e280a30b262fb2014c04d077600a2026c02906f6008c02c815f00fe2f3c1d983b9075a2f5c5ed8bd30cae161c0268be9004200f401f8bc71796046c5f0859d00b6202c81f85d117be16bc2ef88190cee2f8a02dcf350eb63e9c2d58052809b0eb45e983b917b62f3c1d98bd70cae2f342d985831d2e2f14404806d019601342e288dd1e7e08cc25b81af00b62f22026c06d17d500a6026802902b20f1c1e6818d026a31946428c8f054e3c9406c8c1e854f01940308c51070e307a0c6c003006a00aa09ac2a700b2057c0b1818d02690a9e09a80590662057c281832b0a0e058c05380a9040e0fa430281c7054e012c032806100c6109412c805d098602d42c48bed18ee31e46258387182d0a9e0af816301520fa40538207054e161c5f68f2501450a9e79281c4838f30fc62e803305750566026802300b201fc5ea8bdb038e05641eb41c78b62008c03f8bcf077e02be0578bd2823739f41548d9a815f161c02c840d02be0ebc056803f040e2f2c029875b10160e7a014c04d00460164057811b00fe2f3c5ea8bdb179a017c014840b0cbe2f4c78e8bde8053046c026807f00b20f5c0208028823704d408d8058815f016405780650056046e01a8028815f18ec026802300b2057c03f8bd517b616c4057840b081a00a45e980ad007e3a5c1038bcb10161d6c02940af97b62f542d8819500b205840af816307ae2f5c1bc859f0082104c00f8399015e012c035848b040e089c5e28bc71796108c0178c20809b177401183d1078a2f4c5ea8bcf079601642ca81c7179a01342ef85bd023607745e58033054e1d643d980530ec63892153c5bb00be032c7e081ae823716f402c85df00460f441e28bd307962f5c03f815f02c60a9c172811a854f01fc2ca81e90326089c01f81ab0c3a0a9c81c41c780460f441e28bd307962f5c03f80590b2a071c0e884270236213c33b85df10320a9e5e88bcf06560dbc32c83651241046e5e88bcb0066164c28481610a060cbc28382c517c20a9c3ae8f5f0c5239f4235811b178d109e0e883d100462f8c3638bd0884b109c02c815f02c6029c1138424884f142428184fd0a0e31546498c8b070e3d8a212c0a3038a014c3ac80cb1c42128c06c8c0c838b31e406c8c168147078c06c8c0880a700cc2c98fa8809b2f545eb8bdf18162f32014c15f02c6029c012c6110151008e051802310ca01fa011c023038a00940708c82804b01fc0128fc3084e0712012c1c500da109a011c02500a6008c01488ab113a0f140ee8bf9029a2fc2014c0590146014c0138029084a0134620442580b2028c12ac15f02c60632029c0a300b201fc1d7805300fe071412a8081084d0956198832b04b60324213405380fe071402c80250b2a177c32e84250c361874206822704aa016420685bd0cba177c31c823300a6095c213c0e10e41014e02c840d07d2014c0708c4f17863a2478a8e2484ab01dc0708254884b016403f80a302be058c0548619014d0aee02c815f02c602a405383e9040e089c61f859310f9071615d8c6101461b2462f8025084a16fc3da81c4884b01fc01286e1078a31740148331065610942138641182201ac38d8011002601642ca84fd0bbe19742bf8f7f0cee186c30e8c6b07d2081c113858f10fa30fa213c07f0576109a212c2bb18c21b2462f84250f6b31b406b8c1100d601a462482d518691b8615d86c900ee0f5403f80590146013215dc0590576103403f42bb81460aea364c6c900da3044320c0a300b2033c5f780d7075e3182051c0a30c82317c00186c9805600941da8427884e3182320c003005600f40518c2900b200942ca8053028e31640e886c9189231a45f585b51821028e01280a30dc207443da8147000600ac01e86408f6b035460946e1800616e67e1802a8147028c001802b00b200942ca86c900062fac06a8c0c8147000c0128059035a1b842dc80a317d6000c015803d01aa19040a48c1c81471994001802b0b2a177c05145b9800600ac02085b90dc201dc1ea46e18b72000c0158059004a16541e586e10d93177c32e80a38b7a028c2ef80090016) (ReplayFast.packedGroup 6 0x8561aa8e7102fe14dc3b942139cf638d40fb8345030e0d6c1b782651bee2e5c40c8c510ed2057c10a85f10dd2084a71acae91bee38d210ac2c50666066c0fa8214990715042648c829cf7314c6fb8a9f18a61c1454e4e2b8c562a225cbcdf7030e0d6c1b782651c562e5c5748a4f177607dc5d7c0b71c3e2e925cbc1871bee0d6c1b782651c5638d462f81f7068a0d6c1b782650d0a02dc6288769104a084c2f88e1f1f461bac04785190f462e5a109c35b06de09940fb80b718a21f5c1aa815d068a39c43a7875304261dd407d810f04862ebc31385191f1240642a48bb49ce30d5432b86e116a220445da4e358e0a2b9a715c35b18a62a7c52c8a9d13ce02dc7158e1f151138ae1aa80b70d0a057c62981f506360ccc14a82b914da195c3a78753104e1ccc71a8e2b150538d628e85ef0dd538ae2998177011e039c2218a889c4f1d4439d814e80cb07ac0f980651e9938963138fb698cb07dc7124c19980e085a3b9c35502ba0d6c372834503ee31447c487690c4e3064121819b0ee6319416245c18b823d32712c34508063fa42d74e1f8c562f226fcc5ed1f0131461aa87550ee205fc121853718a137de1458df498db1d2c6364df586b60dba6f8c59d0b2e19aa6cdc4f70925364e06e8cb69acf10f405d80e683770d7c14a869720721d8c0dd4d338d561164173c54105cd32fe0fc82790455329e77a80ea993f3a3c0ab4c9b8a36326a64ecfcf00063f2264dc0ff02d53266750836e988b14d41dd9015057e0adc6228176992f0afc0bb4c9381fe4062648c35904f60dba647c6970c2a1bba15dc4490575323604a816899170d1c12a4c7598ea1d42629cc5319130d6c0c44c85868e3c12641c45905cd32062a4904698ff0c4c1b74c79852a0bc2629cc5318ef0c4c0c44c758e760552637c6a904c131b641886ea804b00941144c538312314c1b74c638246318a635c6ab1b1131a665a8d0901ba36a2633ccb5194e034c66f4c65851e1dfa631c3051af9317e3828a4c98bb3c8480c4c598f1e1d0262accc10dd232fa629c285031131463138700989f1d8439c446f9a7233840678daa85e7019423741bb83760bca626c4c91e1130d609182d88f4714bc3d145f98e1230d22fbc76d0ea5157e2fc855f0bed312e18d8366989317cc5c94c478c2208c25f5c9f917d62932620c4431881310e21e8ba298831ecc61fc0b9182d0e8e1d190089877183c80a4c379e163dfa61ac713177530c622180e6985f1d543d94c2d8c1a3e02614c34f0f65308e0cc8bce98430fdc76e4c1f864e0b0a60ec1fd0665084e372876b0efe16bc1478213172130662f881f704292f1e0528bc684270b0c299819b042605da60bcf110ea530461aa817e96ef1c145bb4c0d899e302e22c8f868dc302dc1aa86e098134024603c76d0e8d300e457857f03ee23425ffc173014a405a5fec69d058d2fe63b8874082170414085801e97e717b420a4bf18a863e5238fc51d0bea1c7a5f7c5df04552fb62958f0a97d718ac51c477b8ac61dea5f4c12702a52f8e01e8ff897bf07dc5e48ba297bb0cb41988bbc8f7f0f643df83da97b32d2c0928a1497af2a2405c89e692db0a6434148af915e22cc2bf496992d225b42bf4bd58be22a0a5e9c41d077e106a5e7c297003d2f367838f1b053215fa5e5c5dd0cd52f2666d83551f6d2f1e29981768ec71ad43b1403b80ce000c01d8f3f07b52f161f083e304092f0e27e850917ea106a5dfc04107b92ef678d8d67066523765a080b91429219e1a68866915706b409c48a980da0f6244ec5dd0cd921f62ee867290cf0d2c55a486585320cca41ec5670ac61aea410c3331e3607f42bf470380de1c0a40cc81915aa02e44fc4819816e02ec51c48099df60d9a403c04107311036206845480cf0f741e980671e7d1efe1c784548f6b021c10247b38172150c0bf42b384560acc19947a3821e05da3b7c12717691d9631b857e8ec71abc2bf4721817610f4074471f812e1c6e21e8f988b5f17d42d746e18a8205fa364c0a50459195e05b8643824605e2320c6351bf118c61c68ef28b7304a42a0817c8b6b148481245af812e085a2d5c7a30edd163e12187710f4916360d181f28b070d5471a43eb89ca0faa275c3431d250c9613e8324896f150483044a38a6240aa250c33f1d5111ce0348130884f00cc699429383220a4a212c1910e3d0ee613c83b888470d0c1d942cf868e0b3a207c0331c49102602f8e8888070d147cd41af8b4206ba057c2b9015d016e2d1805a877714d43784047808e37da1c4c35b1f120e2437f43b986c218dc0db8f1e8767147c82f41b983720ebe03081ec873f146407f834702d504de2a3813687231494228855c870f0cdc138836686cb146c81242558a3e0952197cecd028638ea192c1b70c623c7a191cbf90a150bbe1a98305024605e43a987510eea1e4c78142e79f0a05f2172c541024a05f216ec2730fe50b6e1ae8e8c85ab0f7c28b84f4859f14840b642bb8a3e0254073872d0e5e1d543e284eb02fd0aa630c8f80854f152c0c44255812a05b2120c3610c661bf2107c5430dfe1bec1a486271d5e05fa0e2c323069607141b341c78696099c0fb8367064a07161678240835f00fc11381aa831b100c207850a82b31674024413985ba0c7416d413586c2032208dc5431eaa05ea057c0f11cd5028e79a875b1041)))) (q (q (q (ReplayFast.packedGroup 6 0x32437b80310dbe0e142d6896906122a9a4b4cdd10c560f2c6ec45ad86122c321c2c309163d00c60c3835b02be14d480a83bb0b3a3c6c33b8a9d1032032437b90691b8218045f58f7f180625a44688e1f128900be40c80c908d6061c80a83bb0a6a3f5c2d684891eee0e140bb86dd035e36646e38d71005e164c3148f2b00612a767858388877f3c0c2fc83bf050a0d6c40c86fd0c4e2a743828a9f149e2ba456d8ba4877f0efc781c27f0bf13bce7818a069d07169434f4ddf96422edc7fd8a4e9ac319dc34f85631e612dde5bb8fb716412dde3449062877f06241b6818702be0a1406481bb077e189c37b85c31032377c4088d610bb63c8c7ef907709660f2c31c8a9d20b214cc5bb4d619fae13643128df3061235843828b209be736fc3678dc29bbf189c40c85c3030e377c2ed8f231fbe41dc26f83c5079614bc31c8a9d1de62dde5bb8c431b9d377e31385c30dee1aa40c3815f1fae131426f852f0c722a7482c84570e0a2edc7c38a4e877f06ec7c484ff09ee14042a483bf0bb63f7c40c818720ee137c1e283cb093205c420b8c4320d21b4c6e943bf90320efc2d6cdc10dba377a1dfc8191fae137c40c83bf070a1b4c36e8de11b9a22947ee841518850e16235881920d20fa41c68384877f137c2358455077e0f341f483850da61b746f08cbd1eee051c6b843859d0636dc6df8587070a16b46f95077a0ee1b4c36f8ddaa0ef36f43688dc29faf3f5c6df86db1b793f5e36f8fd6a0eb0c4418982a0a0e716840d54815942a29b455a81f7102a2ad2741cdbf0c7e37025efcb1f16a229345da829105fa3bea573c01505363a0a54eca9d15ce2f7c5264bbba0e618845c88c4308aa2eec54e85f51da141ce3108b7708aa310c768476f8ede2d42838ccab1aa20524690506f800a000c062506d983a0172835c4f70a923cc437842bb86aa02dc15d5069903211546218dba97472e8c5a850678cfe0a827eac2911df70d4c77d4f2d8e363f547c24e6382463cb20a7c14f1cc605e2832cf531f09418e3438b12a0c3048c713ce2702f931261488ea496ef2ddc6248a9e9f53089414645918b223ea282fc0411f993a9e753903e846b08d416b50578202406282ac7510f2630d2824c74f208b07dc19e877e986b0a4417e8c34a07f0d043755013850a16740af835903f23c6c80983330cf602bc2bf8177036e06bc78f82590b7a3eb2788cf11055d40ae0078fc2a05303ec15750218f0a0aba80dc2fd055d2f565bb8b93153e17cc5dd4b7796ee17bc5ea4b7796ee2a7280bc67b0ec9319e00b801118cd404e7d18332a013069c1184ff987c20172295c52b071a10727fac2290bbe168430d4ea5867e3a940b54fe9802e00440614fe18c0618543b14fc185fa0b627dec5650d3d3ede3458bb09d330d4474c4be9899e2fa2794cf2909413cf640c8f3c97db2fb44aa4fb1807a044a7d7c68108ca0a827d6c22918be07b27d5c27903660d7478f4fa7853e0cca7d1c57b003a0a827d0c015000e02a27cdc01501513e660c9819503d53e161ef843d08653a960818ea49ecf0a147ad4f63889e21f27b0c51f0e353d6e1ab8f5186220dba603c03f03d10ece7d18c0707651e6e3c3879a9e8b189c2f6866c9e5b0d4c3c7875505ae05e40d680b304b13c7605c84b6926324c43a24f1586960e1a043c253010d082610487989e231cf43c548a58b3a2292784c521094105ae19f851b020605aa783c03702252e8e5d18a4c8b730d4c2dc4f058ac61a7a781c0b916193bee094854105b23d440be4edd85063d5a754c5970d3d3a9679482ae905f20bc39384a098db14841a38c6d059d0ede1db84be9d47005c00480a89d430dfc1bc84909d3700fc01e82c29d2f1aa416c4e939a8633ac0678dba8ecb18d43b24ce399be194c6714d479a8a1b6c6a34e8f800604526b0c30516a1310e6b08c4317213a36006800301553a261ac8f2c9cfb006400580a6872f0e5c0888f42837706ec0c44b778bea2e42046c1ff013a02320ddcb7704fe06ea2cdc59b0b2e0b2a5bbc18906262dda5eccbd91cf7049c0918a469ce315d42b686ba9cc71cec3a84e3589b21174715c38d1e8531de82386fd0a9231a62e586ba96ef2ddc0c4408184be020412d4c67818a415262fc0611f85314e22e84d90a560e342484c0d8ada18725d1cbf117452dde7ab81ba8bf317e45bb8b7881473a5c051880a810f021c7314baf98ce31a406780d71a6d2ea62698ba8837731dc0dd4b978d563a6a548c75112631cec0a9465b926224d400f421582be3c2c299893484270b0c2d282c6837706240c3815f18a6084c7cf901507761674348835b1e3603240dd8819042a22345208a150712134c182854909be36f210ac18702be084c1dd835b1e36314c7cf901506de37dc0dd80c904ca1a442ce82150cb607dc54841bb8d22167474385e3040a00640dd4a91816e0d5440a81230cae0c143a98d7d0eea04cc12185490c4e3e2240acb511c3e2d0232dc0b70bda22cc54e8a9115120e2471584d30192110c66d85490ea6137c40a865b1b792b6e0fb8e1e842b1a442ce8f9f11a22b6c1c484d30a92032440c84df042a1dce3638dbc842b2b6c6068ae0842737dc1ad836f04ca39ec71a81f70426293c5d78bba842737dc62f8df7172e39ec71a835b06de099440c83450dca07dc0ae8355042a1d3c3bf828f0425) (ReplayFast.packedGroup 6 0x48c7ca82fd1521104602f823b1c42104413b4ef3a0a612c276dc0b916d52e2654985f517113b2e2a28ef898cf319c1b74e8f801e3a3a764c32906dd33fe67f86e91a013ae62878539206a4062740c52902ed39ee29184d71dfd391682e8f5d0c35387e1b086fc991b030475746418a3e3232100c2010c81377e19f90509bb30cc401085ed0459009e01381e2838f1ddc0e34dd1867a3e5a6e3c1611f4d36c600a81149b33168c1cc448989120b1a6c6c34f05c932ee0378fd8982302dc6084cab975e035406880d91955328607080df194131e60068003014d31ae63c8ecc88df11bc6358cbb01b63442403c413100d080e10185ea8f831f0463c80e1197531e63e08dca98d7034406a8cac98cf0c9c1624c43812e12d261bc015000e02aa079c0f302292fb60c98bec984314d437a4c0387ae0de41c7857e890f0a642434bfd8a2a1fca5f6c19704552fae2ce90010c452f7e06f8cac97af32a466e80df19d5162e2b3858a93b7064c4ed4bcf812a25ea5ddc29506be0bc20d2c563034903e609980f897471a6c1624a9d8a26145428889c8890f1a4c7e24483890e120a526cc211dc5276e0ca81e8900f167c4034981864e0b224b4c10d02f9237604b809313011b3614a86cc8f7f168c34e476f8ede1efa452c06900d631e2416c269158120663aa8f94902b057c407cf1b179e0cca3e0c0d501b233ca3dfc9df04d227ba3dec56f0ac61a723b7c27104da276a398c5130a22143c5c546f78a5633840a38dfe8cf70b1c33b821384262ff22d6ce3d19c204ec6ff452b9d8633740a48dfa894f14e425345019b7a33b40678d44896b17d41a2882c88d715ec2b886ba881315ec2b486a2876702642f983b287c70eec7c99014877314b47c886f0875f133c1d0c12515220b921cac68b1d490e16342902885bf18ac6d8424b86660b7c12c42158e4a3e12046c15f011901560928c74805f062410a802f04ca061c0af835b06de0be418983850a6a0eec80a859d04961bfc37e80550a92177c0998bd9075e09cc137839520262f5c5368c6b152d0e5655a8ae10d560e82125c187070a0eec80a859d0a6a00bc132835b06de0c4c17c815f1e360854354867704962a74139826f0dee152416983a1072a09721d0caa713f22ad47ea8ae0870b00bc132835b06de0c4c10a83a10dfe15241d7870516a60e143558bb6875f2f7c5a886ab17690e86017826506b60dbc18982150d52092c3828384872b1aa41ad871d20ce0ccc12981f91f1229b453089e70a920a4477d8a96870b293c5a98b21174a0d4c82a87b2849729345d18b51077e2c7a10ac35f005e09947a8818880ab03241b08c67070a1bf2017c189005e061c0af835b06de3d6c78d831300aa1bf437f85490266092c10a83bb202a16745ec8d7b01920e1612983331f46405a125c13311ba39ec72286ab173a02e45234215805e061c7ad835b06de015437f85490dfa0c4c17c815f0496032440b825306660e1410a867b1d523a0c7d6438586b6061c0af80550dfe00bc7ad836f0a92092c06486fd04a60ccc280831305f22eec1c2821582660f8c35e82151c850e1631288a51cd640ac295424b826635ec10ace7b0ede1c145a94055805e061c1ad836f06263d6c02a824b042a14d41dd90150552180c8098c4308aa03246d4424b86260d6c0af80b310323e2c1dc81f90dee0ccc12c867f20ce070c35d846517fe08a210ac35b030e057c10a81f90666419c00a800f01e203145e38c4308aa36a210ac35b0d520dbc17c80c904963cf41f18b770da213646d5408d8a6a30da02ac02f030e0d6c1b7831302be3c6c7ad80550a6a0eec80a86770b3a2a7437b854920d60b4c2df82151032023210ac25d04b607fc062800300c2402c0f6408d8266032440a8e7b1af50156354802f06b6061c1b7831305f2057c78d8f5b17760fa41c28233011a18945bb83951de6237414887310a921ab47c482150fee015476b86db0bb63b6a02ac49d07d2407425a8e43071e176c76580551d923b6c2d883a10f7a1f0479a880f081e102474081c31d710e560c38bbb0a661aa41ad836f05f2057c6d983e30a923e2404385ad0666142c2329066811b00bc7ad835b06de0c4c1c28bbb075e3bcc46e8291011a11ac1ad81870d5214cc1b782f902be3c6c1ca873197be1c145278efb176d023601781871eb60d6c1b7831317760e141d780b3011a057c78d86771ac23f747ef8ea909b215a422e8f43020e01ec1d387be875f00bc7ad835b06de0c4c354838517760be41d783e308d6061c299815f06b63c6c1cac5490d5a11747c48bed0fee0e5426c84908b5b021c0448333001e419a1f1cbdf0e0a377c5a943af805e061c7ad835b06de0c4c299815f0cee35847548e830a9211747c4850b07c60ebc6d684d90db636aa1d7c817075e03121dfc35320a90e161ad836f0192206440a824b1e7a1b446d5901d1af639ec26c8b76849735847ef85490d661594018c6391f1100be0dd8189030e0efc1dd90150b3a14d40af835b050a09fc78d836d005e1bf437f85df0a9218e430f904b0192206412585711fae13147bb8177011e06bc6c680a1013a07bc199807700f6038c00f873105361cec40a8e7b060a0552017c18702be14d480a83bb0b3a0d6c78d8677153a1a8c37b8549005e16fc0c3815f0a6a40541dd859d06b63c6c33b8a9d1032)) (q (ReplayFast.packedGroup 6 0x31121bdcc1f06dd077e15890150aee15a430f828507760dec1bc817108520f5422a81df07a50f561bd837908aa0f52214c569003a15ec246900f0ebe10a2158c28b07764054307853517f605dc44d857105623b741b783570bba01921c1c17f0f6602dc46542b187764054307853517f605dc616815f06d23d6c2b4857b201e15dc1bd8379003202bc19982050bba0f4c1ec901f1f6e073c12e40538c1a4052018cf930546014c0178be506f600740058379003200c441c8535202a0eec29b8c2d0c1e02ac0bb8119091a0c24158891b051617747ad888d07b223e403b8fc485633e4c0298031001600740178c2d0032405430783090026196c459809707761a142f68be5056209c41c38dd10f4d00c67c98053005e2f941be837910b600c419f891b05620c1c1c187a70e86059c12a808f094624d22d8c60f0ddd139e0b58f2108f50e0e42d803112360d9c132885b0062246c029802f0aee15c42b4800b0af60064136838711a222bc0fc82a90c1e02a411642d59b1a049454842b1869e2232155c37d06f2184416a4277883a19a420b420983ee05be0608bc880a70624017856900163e4c1518053116606ac145816f041209dc17e8f5b11f109de14582a312e615a42bd8f4a841300bc45982691dba23420b7c88d02ba25cc1a082a30dca2f942b4801d002615ec17c83110d3e23e4097868905220d4c09182af1c8638bc104878280a7014c017828912e600c442d8f9306820a8c446815f06c62f942b4857b02de14bc785853704ee05c434f868906123a8415884c50f16388439e88f902ae0c4476280db1a9509de018885b0a5e00bc151837906fe0aaa0b7c207054622344b9863b17ca15a41bd801d0026002c2bd83790032255435281190d1a2f1c7018e0f1c1a196c1c185dd1c3616c42e8880d0efa09dc11980b7018635ca029c2071f260a8c4b9802f0c762f942b4837b003a002c2bd8379033605bc4aa86a502321a347078e0d0b26014c3ad880b0bba2f0470d416f805e00c442d8f93054622341bc837f0a5e05bc0b882ab855612620b7c02f051200c442d815f003a004c0058019045208c40fc85ed0c223c2c468865b0a6e0d5405b851d0d1205fc3a6903e806315c42bb816f1b360be44a288d1184e238c19f816517ca353c3cd831111f20a441a882af0f061e3c5cb89610a9200c20b7cc2702ca007400581131b36309c471831111f20a440b742ab8ad215ec34f86a30a5a3ac20b7cd9b05f2309c471833f17ca05bc3cd82ae82df1e1c415878b0e4e309c4718be50f3605bc64284a112e61434379416f82de309c471833f0bda183c4b985210dd505be6ce8d9b05f225144688c2711c60cfc0b2815b17ca15a400e800b116606ac0fb8311022623e4148835105561e6c15787830f161e6439384e71856082c0b7479b86f20dfc34286890d1625cc4ac8954855730943cd82aa9b3b0db46cdcdf7005d25166ce835906de0c440b28c271a9e0be44a288e311f20a441ca88f917ca0074009888d025e150c4318d9b098a38826cec283005d353e00e800b0225309e1518f9297cb309c5f2885a984f03ec2b4857b06f20dfc7c981bb0202255429784990d3e05dc0178bfb801600646168c3b01552f9607e8f9292b314b424c486385220bfc3558efa9073057c29a8f0a8c370a5418682c685e30a54186835705e115567c28f390e8111c6220894885ab14cc052841c80e33e8c238844d05aa20e429385770aaa0cac281846d0de601c437f884f04f20172238d00105a911b6009800b1f8e00aa0efc1e703be10a6764822885ab002c429801905aa10a42a3855d0a4a02a4291801d06f21c144a78863127a257422180951a9a354423881151a4110a642985470aee15c42b480130aaa0cac79287010c7210a44a7844d0c3624ac2f78058885315dc2b4801300160064226861b015201640158429113224f405c8be5012a218a214c8a70bde09ec80942d590a6004c0058019129225e4372885f068e0b542268555127202a479280951b3a224a16ac85310be056c2a3837b00160de400c83d50aba01dc291852512b224e40548095087a09546a68d511a9e1d1c3a5846d0e660b5421480e490a7057c2948f3c908309ec78b483997f60de41bd83d307b211342aa80130016057c4208fc7005620e44298c2701723f5a5fdc37906f60f4c2ac83d91faa11342bb8569002600640b28be717f6155401586f30c3e0a140c24bfb86f20dec1e9855506f20dec1e9844d1faa0f6400c816517ce2fec2bb85690c36004c198802b00b2229c0eb822ea027242c386893897f715dc2b4861b12f224f404a855500b219245fd500b8a8a12f2800c5271d553f561bd837908a60f4a453c8a7127217d445c48a78bde17c44534fc586a641827d9c3591f65366e1bd837912aa366c4b04fb78026006406248898246049c4444fad8a92142a2aac37d06fe15527d3c525208115562ac85550a153dd614a8f749f470dec1bc84530bba0f4a7cbc43d12913e4e0dd88e29ebb155c79ec5471e152efe2a38390806b00d45df4f358ac615b430f4ef98b1217426cdc45d1b363be2799c80700b605da314c0330c510146028802289173ccc2a8432387ee0c8a244c48b09113cae38e84729e4700341f345b38b7a171c0f640238b66008a781c0ff1262326a56dc0c115b53bfe1ad86fe9c43) (ReplayFast.packedGroup 6 0x1fe479c80b908650f5647d886b16a214f41548b3b0a5a3e7c379860308da2224313863707aa2d0a444c53d0a221c0437e85030a92172c5a18b4d0872132c2a887f90eaa336c55b81f90666098c38e8e6a910323ec43588718e2a2d42435c5470a4e1bfc415870087ab0f5455b485f991a336a273c51b0206139a429c125190520e63ed87509057170c37985df04ed17162ef85c501d9208605c83df087a046a25dc5450975205629e89690aa1201e36686ba8deb010440383990b461bd2407c5e1010a0f9a005c00b104120360058c228fff002c40747f7801620521dcc00b0771042e005810a8fdf002c7f0476580161d923cdc00b17991d8e0058bbc8e4f002c5ee465b80161d8a2c6c00b1f1d0136005804c82b3002c0ac457f80163df21c4c00b071115ee005903a8aef002c81e4571801640e2083c00b020d15a60058f268aa7002c3fb446d80163e421f7c00b0fdd09de0058f7e81db002c2bf401f8016007a038c5bb00be36540768ef88093117426b8490806303fc0b44019801616840244007800e3fba005c00b003200c2005c0710aae154c0054019803209da005c00b07de3cf2235c5470df5109e7cf84de84ef09dc3ff437d86be1c0217ac35705e90de61868f6c86730d6413d8f1e83bf0a2c7ad40198032077c0c342f5861a0bd20efc33906f2077a19cc019067200c20efc839003200c40ef827f06f90ce613b833886ff0d6c37e437d9eb60dfa1bcc01904ee00c2105c20b084d0476311811c80333e34005c0190062214c00c803100160df41bc846b08a214947d384170c2239f2235c00b030a0a2c00c803100e211b47ae43eb8a86419466d43cf88b203fc1f5879e849341943d9422d816e343a00ec8091b19006613b800a802702dc1348d7a8017004c005846b0061002e00984370032002c1be83790a4a3e9c79e84170bda0f3c0104019802600647cb89388033110c224892a80270924009886b0016006400e88531e6e029c393401d803a08b2124c01d0b1a004c2bb85690c3e21ac124857b006109263ff801d803a004c43585770ad215c41248f370cb6187a3afc53b0aa115c673e85710e4f151c2ab85770ad218741be83791e16107402c88a712f222f42f9893c8cb721ac2bdc55b105515c619c80308493061c00ec35b0aee15c44298031003a1c9c31c827f1ea20dfa00ec15f06b60074199857b003215dc00982050492214c018886b098a137c2a4883906b620441b783130e0e1d7a2bdc853006200642bb801302be0d6c00e8333040a1e6c124886b001602ac2b4861f098a14bc26c817701f63d441b7901505f220342a887fd0e76196c0a9401d803a15dc2b8827f0c7100761ad801c86731c1c38889788027004c42f835b0aee15c431c827b02be07e4199801d803a15ec19c485f80261636429822c87070a142c640138aee15c431c801310be21c44408383006122064408f5d10d5220600985770ae2222431c48718aee15c431c8013110221c4444c27908d922062bb85710c72004c42f822c90e3149c79e485f83f20d8400e857b04f611b41998339a0ea0dba116c7ff0061004e00985770ae218e4435818504f621c41be83790a4a3cf4010855b17e5004e43584c50aee15c442f80130062145438389790c72252429d85510ff61d0c3e282a903f2217c0058019015224e404a82550e360ce42f6822d1241004e4358949002600642ab80c51e7a224c05c855b18350ece1a183b290f702e47c2487783ce0dba435c0710062004c00c887712921c1c4bc80c5112602e40c3889300e200c400e8013107213542a4813110d6259243bc07110e31c44018486b824a360242dcc1702fd212613d8fb2905715dc2b4837d06f239f420b84190a621872116c27b04591ffe38a871112411d6e0a38dea88e314543ad4383870611c232dc88911ea0494438447192421c3c4bc43838e160e0a235c277089611c21c1c717124d0ac664d80ff193d09de808827685571c943ff855084ef196c155828b05020a1c48888c5114621dc05d853b04ca0df41bc8cdb0b061d3c3a9890b0e861ccc81380e71092023c29982768557196c153835b0a9600742bd8df51eb641d40c7833308d618cc23586270a960ac42bb8019040a061c155879b101a13541c1480d8a26144449e446b86b63e2437e854908d5202e2a484be8f3714ec29e8880870715443fc87551e721e6c7ca838306aa22fa3cdc88110f621ac3bec0bb1f091d7e4a7890511d2257444c853b02023882158c2b1030d1d6e2a887d31bbd1d3608685508e4f057c2998f0a8d4b0a2c2e8465b8cb630b42208707129d196e2238441125517461868df4894703f40a943d599b60f7c06084391d5d0dfe1ac827f06de0c4c388889311fe239c431854912c9077e15881df055200c41ea8711002600640618577040a057c00e889311fe235c05b84a306fe04bc63144a3803a15ec150840986b60cca1eac2b10062077c188835702be20e415480190aee08141998295051e0f5438888d687ab004c00c80c30a6e1c4444988b911ce05741aa80b7061205fc60a904886ff0eec0af82b706d20cca0efc2b1202a0eec29a815f0aee15a430f828503be05dc6c7822707aa15c4009837906fe102424984a306de0d5c7a6806507a207a2251c01d0af60da4214d07506650f5680a853502ee089c0af837b06d2))) (q (q (ReplayFast.packedGroup 6 0x2fda39ac443121918a669b864f1a79108647d84210c51198e049809511420aa44834629832e064c114802a884310dc8168417108a083447d875f0a4e15e42b5844d121a241c1ef80950a3e1bcc2f6861f07fa09e43e588c10e6a359a20bc20d11f6198c20b844d0fed105e0cb819911f6198c1b583330a12140c10685270aba1fdc13f84171fd20f1c1c5420d91f608341458662841b40b442288fb107610844838f411142108c3a387c70e66147c314889f121a114c21e819303c6083469b8d670502230241dcf41205a23ec293819903263e7c3798c2d0bda18a441d82c31106228442289070a3e108c3a387c7113f1c6c486488386da198a41dc00900360452314c62910751086293856b0afa183422888f908321084376486d8af2006c2be801709b613742348e908fef15e42b58f37050a187a3cdc65f0cd209723afc197032609943318229124d198e0cb8193045224aa32bc8b3016e305a1dec361077918a604986628aab14f47ca44a584ce0d9a1a5c1290f350b7e2a284d70ab90b5626782d4818f134c78140ab847e08f475b402b818e24ac16f8629002602ac15f818500561c241dd88ba805724ac0c2810f05f20afc07d802b032e15541a58f150f4a1ea43aa873b094a0d841dd875f1106195c466475f8e12134c0a9812311291556436834f070e1e943aa88ec87a3024c0b340ab80563c6c1a48013018e0b7c17c80ab113e0e1c3d2875511da21b2055c02b0ebe3c6c009892b0012005c1e8853502ee023c0558555185a249a2aac3490e26405461685ed116a0cdc1b0888f11a6048c2aa475f818e0be400982df0ebe240445d8f150f4a1d54314834b0e2a030c0dd88e9112a195c46c475f8e12004a061c7090e2625d2009c62905be24ac47588a10012065c008801b002e0614097887302461fdc1b088c10186004a314c2df018e24ac18a44738e2a1c244b743d1925606121e4c4410ebd0ef6319825a85bf24ac0c2835f11e9031e7cc892b032a065c00d8199079217741de830511d60b7c06382db1fb61adc23940c79256031a16fc2df018d0f2618583bd93b63e644958195032617741e883c9077a249c75e8ebf1cea3ad476185930b76017c26984cf1c6218a2433c3670e2a219a49ac53502ed249e493891d04e62282495c35b1255125e1e183cd092d24ae0cb8199066600ae0048011002e057c053802a804b00945f6492784e209d445a42df832a06646f740c7923a230413785790ae6004400b80c70c72243405d82de924302dc469491b817230c2488c1650309242e0478c411219212e00480171e8230b4055483b9076025c4254905889a157247fc4530ab923ee0048017014e0aa475148f98a4e0e44228860d1ed123b63d988ec8813065c0cc840891eb057c78d48e98a8e4012473c7150e0e248a2f5c2911f8113ee2fd84fb0e0213dc37944fb86521bcc27d85ea91c7196c7bc42fb8d66220212fc2fb189100661ae81f904be057c199829b053a006404d809f003d235e21d8eb291a32ebc6558ca11972036c68748cb8896110454548bf917e335472481471bd122fe45f8ccb0282381245fc13d027633aa453c44b088228ea451c0ed0b8a16f41e9400d801a000c054489392623212446c12905fe1aac1a98f008f37131c69945058a460e3479d84dd0a0a124a2fbc6e50a321e722aac0b703ee05e42fb821687ab155412a438982d62d441c4879a849b1ecc2208c3e82d705ac1c48b2f11f6285c1a7889316aa4004435901507760d842ce8ab704da02dc12683d5114e1cb21eac4370a8e23ec073844d16862cec1ef8097111a29bc30188b8849b151c50b8b4d02660f540928b470992214c71e8d810d52093437d489387121c24597416b87122cbc47d870916aa21ac1b08ab7142e0d3c18584dd168e05ac44948998b2e1e32438c80501d10e261c4818316a10e2650b853d117e40541dd859d0a6a23ec1ad84d5114621c43aa87f90aa2143c44c8b470a921a3c1c4487191f621c46088b4d156e152482388c590561bfa45fcb5503061c1c5a848bd8c4e3e3245cc6b30d5a03b2459c53d182122be0498c19204d229e6178b42914711045a14899969a135427184e109ca285c09288710ea61d443928f2f168612ac05c84410d5210cc313837e91271ecc5a14839a03220e4172488d8dfe083c1b080c1156d00660fc82591e2e006411448898a8e3bfa0e9c49503a61242440c5490df521c625b80b916851c86548817c87ab148c2a3855d168621c45978d8d0eaa1e943a987250e660d3c24e8133024a15040c280b907aa2d0c7c28627208e2adc064826d1ace3604390808f029a1e8c1b3833515e121c647d83ef03062d544da8347017212dc3a7874304aa0f562268b3a82d709b405b834f0ea61d543ba87a506ce0e1c18d8a6f0486189c0b583d506b62cbc1a488fb10e21bec354871516a2149c379860304ee1acc4298b4c90e3151c438416b8de213dc2938b5102d63e243cdc715165d05ae378852716a214b45a384d10a7a0eec4da86ef0c2a180c28684fd05522cec5a184390aa21fe43fd87550e86336c0b58ab715e20d8431b879a87ab23ec4358b510a7a0aa459d851107aa2d1c2688881165e222438086fd0a9219dc5a186bb0872172c2a883390ff22adc3aa8cda911323ec4358b511686189c29e82a91676144421c83df0aa2) (ReplayFast.packedGroup 6 0x10dc3b2837106ea14741728543128e17bc1fc87cb0e96322c42881830e12243a172c51d0dca05741bb8375105613d41a7875705ca3e543d9886c90871d942f0884310e6148c75548738dca05741bb8375112621cc4a888570a320e7c3a0879f0a862502439c6e50bee215429088948bef15040ae837706ea13242fb8872912714a475548438bc215142ae85290a1a0b7c24e87651086150c428893f10da03fc26983050246224a421c6e502ba0ddc1ba879f09ea1d043ab8f951022210c1cf88f0904305741bb837509ea1d5c0be47658bc21d944b385451042157416f85250a52256c49d886101fe14341b88375012a19043a387c707f610f44a648218eca259c1b9844d1276253441081231022240a3b2c5e106e60dd409285470eca15744a684370172046a3b2c5410a1a148c4ad84c90b8a1d943f1489582ba0ddc1ba8541099e1e74439c7e30b8921b64a0881111dd20ae372815d06e20ddc1ba851d0f3e1f0c1fc85ef123e1e860c187a08fdf149448247a18f42148428e884c8f431b940ae837706ea13d43d0874b0e4a1fbc4948c8b10a11fbe1b98375117a10b232dce8b0f41178626e84db098a17843b0865b10561fba435c0ff08f120ae2a085c50fd61d5c204834905c91fbe26d84dd0bc21d8432d84c50a8217143f587571b1a1d943f7895b122614840c188548fdf05741bb83750bee146c492818310c11d962a085c50fd61d5c0ae858d06420b9232dc4c506e20ddc4a8865b12ce1a1c28c84768cb7196c28b851b125e215c0c18915185a1c4c4b145e189ba136c262874f0fc6178427085c512a214643b245e189ba136c2f085430a8225022f0c7e30e9e13140ae85c512a217843b2c9671f2a23cc331c35f0811196e262837106ee11dc23c868501fe0eec42b45e186e20ddc1ba86e50d0e3a743f645c586ee0dcc09284a88903150c060837306ea10dc21787d50eae336a23ec47d09c612022dbc5b7017602dc51d45b795ae02e44fd45af812a304405b826f182d16ae2508c590bd516361ba83770f39160e38289bc8aff00f47cd811485b709e416d457d84d207dc38f85ab0b5d15ee1ad8531001108b62ce85e100490026004822c8aef00242c14573801216da2b8c0090cc515ae00488e28ad300242e24553801222e2239c009114511b6004882a881300244354019801200621f7c00918050ee600483b882170024085408d80120232176c0090fdd0b2600487648503002432d427780121632117c0090afd0666004857a832f00242bb4195801215c2083c009020d064e004856881db00242a940c3801211b2051c00907dd00ae0048276804b0024076401f8012007a00bc2ed0de1004609f814919a10026004828100562fb42f680210811002600884730186028c140802b0012065c0c980170049028e0cc8281014623042a3802b032e064c0af852911ea21cc5f68229112a114c2ae8349016e05c447584c5032a048c182807718ea05e20ccc547050200ac816815f0a5208bc229886d0ab9065644a8547050215cc2b58195032e15f40cc819303d207b418a865d05921bec34e84d7100d15e604c8c0908450a062bc82810af209fc00880c2912b0d7c78d4579912a15e400882850187030c48e8705124522561438578845f0294308822e8af3225420485031f1215e42b9828b0c712256008889f124623641a688bb112a252c3d987550f4a0c2c1c3489f913e1c24460489f851a099444f870910e5220e2918882913f227c384890c913f06241aa87b30e9e1f142b9857d0a8e227c0fb871f02de189c38086fb06be1aec38489070723136c1c8489f8e122282117c197032608ba239c8e708e6245a200c1a7197d00e60f8803903d50af615e81ae85370a6c7f94085810a1004698488f84fa3c5a441c4dd11fd212e703813b19d905ae220816a86970d4c1a540318a3600c2135c26b15b50b7e29182de8977135c25d437986ae0de2024c5230091203e2cb8fde8e4f0ca439347ad871226d2203c407101d071e3d681c684970d74125484582be2ffa0e2c319038920ee0b08ae68fef0d8463b475f860a2e5a39ac30517d116be1a285ae8ccf0d4c61a46638a9222e437f45b78a92160e1ad822c88430a7434143bd8d523e1a116c8c51f110836134865683170d8419940a3832a065c1de40118022322400880a282d709a405d8bfc814723d40c3401b8516062a009c53d0b0500461068011185a149c7a0901502be151c015866910da4002008c20d11ea0d8410688f506be004c80a80a30a4e1c4c00d8011025e0c2c7f4836302d6223c4698123124209b46be8d7b062a3ea464b40a387760832009c20d0a4e0eec80a8013045a108431d8f41109630b43308667114205dc483805b012e0a0443981950012006c0c988c11fd202dc68a8d051a26341c68685b70145108610688f506c2004c1168873041a40541dd88f50a4e0044460828d1fd202dc112817706be23ac7a48305024635f420bc2bf062908b60c1820c802708340c1820d0026212c47a891d069208b41378361118108b6439890b1239004e0cb81930452004a106c8fb205a08343af8417123a21143318421045a1cd469b422d884240b420b88450cc6083448e88fb0fee0aa413c8907118211244398fe904591fde20b902d11f6083448e88450cc61084146819703320d8448683330886)) (q (ReplayFast.packedGroup 6 0xc0c12f85df0c5a3e044b5894304ce24ca181c2e5111611fc4b886f10a6224cc37780f505ca11fc4b885ed0af222c42d8896b1286099e21d870c84bf0b94181895301ea040c2a486ff06b6246440888f7110211fc4b8868504be2384133819486070b9408185490dfe0d6c48c832b110211fc4b8845d0a5a41641dc82678c5e0c0a081c2e50d6e23dc359847f12e203d41b883750902254c28d84c10bc2154c08188e1191e065423688b10dde14c41a185ed126602641ff85cd0f95040e07a851b067e0a4434582ff02061ca4133439585220bfc1ca45e185ca18b401744c185ca12044a982e50a9211fc4b88f8912321adc47b86ad0d6603d4389896b033213ec37785530d0a1a5c12f88e089031ab435982e508fe25c4296848103321bb406184b18c5a13ea240c2e508fe25c42a488b50606246223fc2e5107e03d429086e502b60b941bb83750902257c26784b111ee250c29f879f08fe16343a0811f0d520bd425088e089630b9437280f50a4212044af84cf02b61aac450858c88ff03d429086e502b611fc36285e088ff03d429086e502b60ddc1b983751de5099e07a837106ee040c23f40f585ca099c3d080f509a6254a07ac7a105ca099c07a84cf12bd03d640882e50f42222c0ae82670a9221640af852f08ba142c26288f706a6048c18288b90ae60d6c4b886e5096203ec08788e105221a241a082af0f061e3c3cc85eb03ea1aa419984c1097a0e9c07a44b18f420b9442c852f0ae625c444582e50f42117413384c51c5612c44a145b9811e03ec49a44b182ba0b944998869087a196a21acf53086907ee0fe81fb1d2104a609485b91f0612c23e6c09d0142007a3d7c4cb12cd1e8626a82668bef132c268895089eb14bc22e88508953313c0a942678f4212a4172884709ea25c44af82e50a6a15cc48c826706071c4c4b5426785ca14d42b989190a920dc41bb8c2d1876215480287cd11620eec4088953119e0cdc34288f704ce11dc18187df0f5e219a27ac84d09521e84423871110ae15242fb889712ee40144a684f511b517de297857310aa17da42bc715109a12a4423854910ae256c492850f1f12189c4a6853b1145215e42685490e2a1e841b883770a6a0eec2b986850bee244c43a90050a1e11dc46187d70eaa336c4874855a02a0eec2fd80c30c5e0bea428c4d909292136254884712ce12a4443894102ba110432d8511125e30b43888962908f211c172870712bd211e383848185ca120441fc709123112062a486e505ca1c144b590051f1220444a188cf0c4e23dc1a880bb107e0b944458543090120fe172837306ea138421a87d50eae3e544454837928e0dcc1ba842d8a7610b23d0c4a905ca216442b88510f42211c387871710c221742a49005107e20dc616884d08721c323d0c2e510b2214429d84a910ae0dc41bb837306ea15247c488bb06b6189c37f87070e221acc356886110ba06642bd88b50dde213442a8685087211dc3d0842c91770b9442c850d0a2615dc43048a388821712434c2e50a26147449947cd85ca1f344a9851712651f362878511125917de38a88a28b8b0dcc1ba82ab085913d61aa80bb088213d2254c5c5095204943e644a98b8a17dc25487cd8f9a225c28988688f9b1c444488c2d0f9a144443c48b985ca06220e2c1c505b122d6296857689530dcc1bb853909521fac3ab815d02fa16e419085e10a1a144428988b5109a2184616871110b922d60bd88b5017224fa45ac17d06aa05ec05c894d07761bcc34a868f11de24a446482c90c0215aa451c711123d171617285c51115228629f89428fdb18cc7d545c585ca15042e287eb0eae12dc05c89428deb14d437a8935008a016c1cc859f184117de2fb87ed0bee20da3f6c7ed112e1464172888b10d31c2c44887cd85ca222c29c837706e621fc22087cd0aa221a43fc82410fc21aa425347cd86e60dd422080bb0aa21f34217489f91c20b940dd47ed8fda143c29c837106ee0eec34284770ec21fec2a8887f087e10e4448805310f11fb6172888a8bef0b941bb837502ba150409285c50bee1fac797875702fa0c843f6850f0a2e25c44998c2d005d21be4a68c2d125116361bb83730b191c361aa870c8cb70ddc1b9837510de02e42a183210cb5224e300802a910b07bc1b681ec8bc30ddc1b985e090e705f47c184a890df02e427a482181761de22c6c58d1cd1120e2468483080e24d23d0cf390fad11e66cf84788e1b030427a448182462082172c70d08a60b94448871309011c36172870d0f42400444b486d985a2242435c3631221139e34584e68f431c3426d84c509020b941bb8373110e225c1858663081221bc1a48361024e1aac43484ad04da1fac3d7879706ce0c643af470d8e1212022f0c58d0fc612a2240c2e5090221d417285e10a8e0b941b883750e1a14843d0855d0a4a21e404a8c8b0e8e1f1c1fd8843887a21fa3d0c2e5068e131426e88850f4220ae7908c9a8f4314841b8837710d51c3605182e5112d1206172848108a60b9444b8705112117860c188368903028c43a42e585ca1c342f080a3121e12043b288c28bc30b942f090008e1b0b942f09001086e114c38680b9016e23243b2c36108111c361a784f50e26251a27ac37306ea150c7aa817e85cb210c229844d086e1d941728929126e150c38687a112110b964218453089a) (ReplayFast.packedGroup 6 0x18bc31688830b9a13443a087550b8a1abc14081970bae0dda2e6c9e5147e024c3438c6d0bda0a2c43e458d88a2184414486730bae19bc4448bbf0c5a0a0435483c51fd6023c16787410e8a1d5439185c5019227dc51b80bb0b1913462da839f151d10c6074839b0a4a13ac2688547089a157426e84310e0a2e7c5d5839f0e821d545f88b4d0b1f09fc7ad44d1873613ac07485251f1a22242e1805d209e1794226841b0862023c16787410eaa1c145718cdb173d10c63828a48873713ac074858f11d20e6c5648a2d08620b3c3a0875519b62dfa218c52101262a041448df516fe336c3a7874309420c4c58243fb85123d6a1cdcc8b0e8e1f1c39987411e721d5404a85211f1a189c1cd81df0b890f562a183d4873727dc51b80bb087a0f7c072843107f601dc1cd838109a1171625385c50a862b4c59f83550c85163e275834701d217347c686270e0a163c52445cf84ca3d6a2e6c705171917166088f951565163e5cf84fb8a8602e41ea44eb81d213ac47484fb130e272c4d28cdb0ea21c8c06480b908a23e344448bbf0c4e1aa42c6899904d208222c6c4c5051218446fa867305f2079c2e786e30d0a1ba462a8dcf01c236ba27dc9c309f6261a2bcc1f704d2085a2b4c2891be913ee7c688e90c4e269425383eb139513ae38289d489a3114c46344c1830a122e07481830915129e05b80b915a5122e074848b11d203a424584a714422d945608cdb0e9e209c3b084510a8e2efc44184c516da146434384c114f20d1413486eb041217b43138bca898318440528bc71fd603ec1c0847c894f122c07488e916b61474245863b14420574074852902be1b9456080b708a603245b28cdb0a8615f421e83df0e9e1d4c53c879d0e4a0a1c22b8f85085e36a4313841108d619bc2a38da30bfe09dc2858f231f95122e3828b728903099c5b2447786a217aa21dc0a5188d10d6047838107f5090e6258242885b09b41a681f70b1e0e1a1c1c31307050fe61898df4877f21944034377851619ca1bac285193103a6074818886e309c441640e981d20dc401781bb1632291c1419005048214dc35481291eb62d2a1b8c0e9005e03a457080c9051603a45238b9d19b602dc5db81bb16320d043728df505f23d6c523835502ba2d2c0998bd906e103a607487070e222ee2074c0e90e0e0a0c525853d1bea09043548f5b06262d3c1b9c129163903a638380e886e30a4411a8d7a86431aa433340e994962b9445980b70ea203245d08793088203a454d82891bea3d6c1898133169e2c7426a81230cce36046bf83cb041b1b0c6c140e991661d4c39980b704d2004c10680e9171e023c03b828b089e234217ac9e504d227da176ca6b04d22aca172c2f519760de211ac74f0ea21dfc3c9823484cf150c31580c119b63d4c46b4129877e3e52040c1f906c218cc13e82411e3e020433f85cb045e223a081c46d0ad212f207ac52d0de5026608188b906b6026438881290c4e0dd413380f50a2a2244436862f0c5a21e41dc857110fe210c2fb8370820722e41ad80990e2204a4313826705ca15c43168635128e040c46a42e5813214f438881290c4e0dd407a851505ca258c616862f0c5a24bc1dc8941087217dc2e242e5813203d428a88950132132c1908125013214f41bb837310e504a613388b901320bb4172835b06fe15c42b586a90e2222444b1812911f90b9645c837f05da0dd47c484f7005617242df86f30bda3ac4354853704ce0d6c2b88c2d01ea026428a815b06e60fe4265858d05ca321c21b86dd0ce20db463843f9813203d4456892f09d62502172c09909960b92176c375117202641fc8f8906fe13dc2a48e710de60bb42f686010e22026407a8937128e13ac45b43f989f60dd604c84c10af20dd4245895b09a21104216437581321c1c45c84c106ea18b47c4854909ee15e404c87af085a10dc21c843b0bfa18c21bac579013211041fc4103813214ec1b9837502050fe613388b906b615c404c85790a7603d428a815b06ee0dd41fc85c50aa2189c3fc837f0f3e1aa437282e512cd0fe604c826711720d6c2b887070f5d099e04c84d509020fe4133842d813215e429d80f50a2a0ddc1b98707112e1c342a888db0ff2090480287e10d521524253896684cf0fe424085650ac622e407a80990a2a181c1ff83b90de61a140ca84f704ce3e2449f862706e314ec2e24267813222e407a851506e20ddc1b9837508ee1f5c79c82671f12237c313842c87f3130445c848101ea026428a837106ea1c4421a85cd0de21bbc27b85ed1f120fe431387c31e7220da2e6c5650982158c1dc80990e22255c0ca826711c9130604c87070e2225da240c4c10902026438889468983026422384c08af3122c4a644c1890221bc245c70701311206220809888ff175c339443b81321c1c49d4435813224dc38389770a62184c37943ff8c0e1bba181c52d01861bb2172c0f5013214541bb83730916129a094c0990a720ddc1b981288207336c060843481330b9404c89530206257c26482e50132254c44f826781ea0ddc273425f8a5a1bc204cc2e508fe25c429686f11f3e1a3c470802f05ca11fc4b8888b0de21bcc2ce85ed0206257c07a837106ea30b475885fb033224cc458862f0a3e02642b583ff11ee1f0c3c7888c8207040c2a482e508fe25c437f888106b60d844458919119e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c76e82bd05061202048c0e900e200241dd8017012224d201bc0af066607fc01b401781d2002403885350de60eec7588c2d02be0a2c7ad801706e730dc6c782b91be9005e074807100120a2c7ad8017086e14d437985fb0c0e0eec7588c2d0306057c49a805b015e3ddc6fb8369057e0dc419982050f6a0014468811903ce1a3c2398670802f03a40388009077614d4379801706e63b7415e8283185a3ac461b848182be3d6c218c2b9010600de03880e91dba14d437985fb0776090401b85bf00550dce03880e9001230b429a8eb1002e30dc37983bb02be363c1b944299ad235ec09d8cb486e70a2c7ad8df705730da41898e6c81330a04120401781d224d403880090776005c048c28306b214d4758889b0de6057c7ad80af066607fc0388edd0bba00de14182410c660b4c338879b1dfa221200bc0e900e2002449a801703060eec29a86f31eee02440648dab1b52199436d8dac802f01c4145800980e2060c04c80e900e2060c01b853507f23d6c0178017126a023c1ad80090a6e0dcc21484310172135415c8bf10ea61d5439287f90aa2139421986270c8e0dfc58d84758d5204a2214c429005d0dce2148431049a0d4c15cc7111699094e3888a98806f01c413f80e9002e24d40c1802f04ca023c04c84290e22195c571401780e20dcc1ac8171030603a429a86f10de61674175889b0572180413f80170d1e0ee4164837f0ad61fdc2df825b03da01ec0ff8106802f03a429a80710de237d415f82eb0572226c7bb86f30b3a00bc1ac815f048640c43518893002e387c129825108de00dc08c800f03ce3cfc2188429017236ac6cb8d111bae36946e486550b763642218c711173d10a63888a48857303a429a80710de20d64379859d02be187c31a904306fe0ae40788e6b05c30b8474442eb8a6a0d640af81f919220ccc00b80f105d50dce038835b06e603240488071030603a429a86f1055200bc7bb8431085211d426a8daa88eb0db42ea8fd688531bcc449904f0df90dce064809100e2060c04c80e90a6a1154378802f1eee13546e54371802a03c473242eb82be10a210ec53502be1bcc1dd859d0c060874400801705721a8a121c4d5175102663dd84a7176901c60748099185a01c20e2cd571a9a11d46904071830a03a40c480991e8223a41b880910192198c2a381c5202a17ec1dd815f00e20c2c18a8da70cc219a437d9001011a120c818407181d2062404c88e9012203242a381c5202a17ec1dd8699032a1bd431786fb0b92172c2df81890616114c33883d703ae078405a8db91b6e36846df8dbb0066164c03841c581d2062404c8f4116b629e404b8b65144207143b28370838b02e42a1843d10b60d24204409985d603a40e2824314920d3c04c87550f4a0c2c1c382a915310bae389824381d22dcc0e281890eca0aa45108ac105d629e20e2c18901d2120412185470eca0dcc0e28ae284871c4c24041c58616198c5248b4d016e0d3409181c502f21d4c3aa86a90eea1e9412186fa89030624074876509011346112893489032b045b98b5b09022882260c53b07be208204fc09f003d0bae1358b6484c70bac13144a788862e72245c10102a5114604b85f3042d0dee30a860300490dc61b8837a886310c4571827314ad10c613782691531106e3e2871e85d70bac33f8c6886f7295c1368a7886e70dcc560827515c50dce136826f16e505b619f816c841300347e14035806a3f220cbc53d0a7628da0b4c6a906fd0246253809081d303a40cb816904120dcc5dc837b06e62ee4228826504d22a6c308887c86e7099413a827304de2dd454d8ae5149622246488f5b0d522e841898b4f0a860dca104c0e9032e082420d88e91771106e0cb841b0e262dd220dc0e9041223a40748197041205a45dc8a4b06b214942a38f8d1112060c31b89d7174202e4221844d0aba13745d6851b01fe1fcc54d81f904f631846fe83bf022d092616e8f19123508260748169049211440cb8ae5149608241a68363177e06145d08cdb0eaa1e941858367070e0c6c54d816f0c2202943138feb078a19aa124c19704121c4c5dc4209832e2dd45728a4b016e05a41f480e90a963e344448627049218ec38c8ba1019220d410488131536157c30882891b5d09262e18ae506aa14945dc8ba100ba413c62085e5011e113420d4169832e03a40b48b75049209d41368bb906f723a45724249832e05a45ba8b8f01d2292c1a7837b15ca151c8238ba10c4e02e42a1824886f7065c525816916ea2e3c07480b7069e0dec1af8b4f0602048c1f5c1c502f21aa43a9875508d61dd43d282438c4e090a1bdc547016e1c0431383eb174107161a78301024605e43a987510eaa1dd43c987a5038905a60cb8b8f01d210c452584c113ae025428f816915ca3e34474862717722e8432880b90a863cb20b4c26506aa02dc1348a9b1eb62d3c09181790e9e1d0c0b484a101f62c7418981a306f510c60cb8b8f01d2292c2188ae506b2122a260c18301d1122e7c681830c4e122c4eb443186b6060c21889d6891702542188ae511d22ee45d083d581720f5418b8c40886302542188d67174110c605b872d0e5e31443a1831b04a902665cf87b31491000604c800087370a1c2298da8832f1c24074848b098210c4474819686ef1d9c0984197873603a421884eb0b1a11442a38f8d1112) (ReplayFast.packedGroup 6 0x13ce38889a687ff1c444fd40b18162130415340b1854e15247c48627102205ac15584470a22135405842ab8e0e27f20b5c2a702d6139428684e10a22144c2a685491f1215cc3138a3310be2e120b5c2a700e615241ad88110dfe3e24359862705561eec2b988b50a6a196c1ff879b02d61b22278c71116110ffe13481f70ae614d42a488b50c4e12cc0ca83ff0d0a1e1c4df89c1136626ac26a853b088202ec1a88305067a0a44080877909e613c23c3d02502d61d145998b010f0e163232dc81114d2264c53f8711072a196c54247bb8f7609a40fb87c702de1f5e3838a328f8f1c1c5c247bb8e0e2a1a155c2a709820aaa3dac71113991ebe38889e8898315cc29a858485570a9c2a48f890c4e01cc26082aa8f4317cc74f44c184d2004c0fb84470a923e2431388110e1a0d44260879f8e0e28f2155c4470e0e1354546853b01760aaa192c4470a760c923cdc711138d1e0e3888b3a8e43048c18287208ee31c1c3888b948e631c1c3888aa0837b14f43838711037a2d52394c70713d51c363838a188e071c1c53246f78a6a15ca377c50d0ae62a72302c6050a6a2e52364c7111705196e0ca8a5e8c0b15cc5ca45f9812e2f3a2f4c3470cb501be037812e815702ac6d4823b1b45114622883e6897b17bc2f989ea88471eb42118a6e85370a6c25e44a38612128a228c5e906650bae1758934887309cc22842a1850e0a820d6c4390359163619f858c8bef0d5c7dd45658aca17e201bc073006d0b6e0fc82da8bc30c4c31241c7866e071a2ecc4cd1d7116f61a188ae8b6714542a84195896213440ca84f90dde181c0cc855312d913460ca86f0887f10fc5af843916d110fe21f844516ad0c962a8880504c3025c1348d66848b1c44561421d8d2e1bba105c71116bd080e1f28202807f06ac021803f1269046608c80831269070e01086f71bb106d6154836b202a0874268407380e6157c122409b864a07e40e181b5041632fc04d8dc7045d091612282a700e609ec0fc854b0f62061c364860502e509162a58455054e01cc13d86fb048a0d640fc871d06663244189827b1eb60d648338260848b09ec37d8f5b03f20d6464883130bc23e2c42481cf11a2152412288451f4112ce3168172890336ac06b8ce0870311042258707174d0ace3838b5480e7152c0c382a706b601cc5e3815f054e0a141508f5b06de0c4c2a48480854318447b142458dfe0a8438042319fba4132039c2a700e63fb20feccdf1c7604ec6fe41ad8a763aca039c0c900e5027e2ec802480e717dc1538f5b00e616f463e85f7054e152c04f835b0c5a17642b8409f8df618e41ad81ad03fa0dbc3cd82b3013d01ce2fb82a71eb601ca0b9c35b0ae101ce2a58073030d027e37d84550a920d6c37f88d11f420a82039c5f70df60a9c03981ad0a920d6c6fa86ff0c5e18b40ed86ad045e08c40b9807b013e026a0d6c35b06de1c340ed8782816314f42a885ff0ff21d5479c8f950e5221ec5584073854e152c2fb879b1876189c2a4835b1bea1bfc317862d06261ab42a9822f034e19cc2d981ed046208ac21b8073035a1c0c047884502e207d422e84b30e620f641c084d50b5a1e7c29d85510ff21fec3aa87710f8a02c439489f1141e02ec1a882448f3f18943cf80d500ad1e7e67f8ccd162204045cd479b8df611542a4835b11a20dbc386884506263ebc60e478383fa2fba3b3c3571edd1ca629e88b31f2a2aba38cc7070e222baa386c05d04c106f60948b22803309ec42481bd0031121613d81f909091bee010807f0def17b440f46b18d162912068cdbb01a2350a337c0d51ba512fe6dd8ec101aa33aa231cecf19ea03546e6442188c6108214dc1bf097d04ae095829a88431ac421045b383da16cc7a646659fe200343324485908212141154617816e185a334ccf31aa2036c76646659f3604ba32dc341135d195e035806103e114ae37b852b029a052c66346318ac620ca30bc0b915b1185605d8a348bff14f43a688b28bfb05246fe80d51ad917de14282a68bcb3844679813b1ca90bb67b782ec8bc33ebc19945cd9f2a2ac22e2c4d50aa10aae1558f848b770a1c44e45938e0e2b122c6c29101fa406a060c3df0182083a2b2c7150e221c1c5bd44a78aca129c50e4565817202ec4f7455f8a92401227ac1091c5513ae29d83df087210ba253c0b71579121601f8fc8831707e40c542a18d5a12141508c1d0aa512162b185670aca0a847d24483816e02e4568443186160c14218427584ea09b44fd44818dfe1c04742906c88e714f4514446595b202e44fe443186122bb21b9cfe715fe1a1c57c42f5a09a3f7427a42ed8c2e181401242bd8d0e11ea13ec44b0882111c5c1409f802a1194748409b8136027a114c60f111d082e0fc827d045102be287851114550246383871114a100de2a58017830e002600b826501d2002403885350de60eec7588c2d02be3d6c0488edd006e30dc15e8430806f01c400480e901220d6400b82651eb614d41dd8eb102be24d444d8036812303a40388009002e09947ad81330a6a1bcc2fd83bb1d6230b40af82f505da0d4c182812306e6060c29a815f126a03ec02d889b1eee02bc048836906260dc419982050f6a00140458119090a142c29b8e2701aa036c68140919c9634a47118e4709a6082a00bc07101d2002461685351d62024461b83bb0de6)) (q (ReplayFast.packedGroup 6 0x19b2252c03b1b3100462d680111bca050c663442b89fa140c215884e8007000c08944a1899e090a24cc0ff0a36317224ac2410c660c942e5825c88f337c42b540c389620264061430381fa054c1818118882311747d6430388221cda12fcf95025238843a786bf04bd031e0918305018d097e3c2858c8403080412f86010c261a3c164856a8403080412f83030d2a18dc2b543078e923f8a17bc6010c260a0216ac30b05a90946199825105ed0bae1838f0d05d510ae23686fe807f14d43e4803e864b12c4120900509ee00aa061c4b10606030c303842b0331087625883250d4e1ad410e447388ba14b221cc0f50c060ee2215c2811aed109e22c84c709cd0af622c82bc85730f7c2a182b884ef148c24a409f86be04dc38082770d5e1ad4316809f0ce50ae6313885e85130a0409b424b8d220662114c1f9051230ec758860f045216c476e84fd090a3e8412582b8863f12cc7f6416989c2216a057c15f031501463888acc809f005c1318770802f0a9c002c58504c602c42a58017099a10ac25885d90a6a0eec342800502660fb40278f9f084e134437a862f1ca20dfc72e85cb0b9216fc71b8e531cb6161c2a7828b1c79013e1f684b1099a11cc31d805109c6143c0b48a0f1406278405786ab060a0a4419e83b9095618bc3f187eb0fc20dfc3c2873f0f2e206c2e585c9055a05542f581390dc6013c2c48351004505a618f84b116662cd405c83b91f0e18bc0b4405187da133423984391452283c50189e108821aac1828291067a15443fc87fb0ffa1e3c3c2873b0e4617ac09c82ad02aa1b8c1a8858900a110e6266843906a620544318441160110e62668b331e3a11043a64005832a0012215c2630a9602c400b81df07da133421c842b0fae0d4c40a84e3063d11163888b8c887311043e3442b8e0e2cf208cc11909411046271872a87db049c0928a0e864b12c426880998ac60c92002c5350132001210ec6af0502066410e43d987b226ac08089c087b303f407f8b02864b18bc2b5431f86a61aac173415b82b61d02175c307066a0d9a131d0110031081619b834d0949016e02d803107e60fb423c415b8fc2313202dc74102b61d1200cc05b0b0a081415380b104fa152c22a80190e22002426685110a6a15dc29b85510ff61f1480a85ed0776152c51d871b011e025c49a89e905d63ddc2db80c91b9500660588009099a144429a85770a6e09f42a887f90eaa049440a8353096e1c44059835b202a0eec2ce815f071216dc00c861f0bc6177c821826306fd081602d8585054e024428880b10a7a0814222870b001213340928551102a1fe43fd831f062e0d541a987550ed60c9421c8730864b0c9478e8b44864b12dc05980190b89081622380b10012133429e85110aa21fe43aa87071e3a2e9a08ec70713b1046607e893080b7152c0c4835b0162152c2c2811d187612c429a83bb023218cc1208283005616fc2e485cb04b609740ff906f1f9a031449a806100b63ddc1ec41198b0a14d42588c3b0a9602c400b84cd019204641928427032a134409982050c5e049c1bf8e5d1b0217242e58e531c6e10ac4f94325823216141dd90151876057c2a580b1002e133429c8511000a081409384470aa21ff439d828b1bea0be40a980fb126a30dc6c782b8840b14444f689dd064a284208cc5851876152c05880170a2208140ca8118840b14440028119888e1262002d0150c0e12c461d815f06b615ac317883b077206643b38205000a046208ec58502be152c0588017099a14e43c18411200a18cc120808109ee1aa408e8edd05f20a0c28884470aa21fe43fe878f0e76054c07d81771d1a3f0c0ef825d11561c3208ec5851dba057c040854b0162005c14182410c66133429c85110162111c2a887f90eaa12dc05987f504ba20f473881d1023910463c1854b0162005c26685390b9a032431d8511088e1e7c1558551064a02ec3fc8f390f1e1df4275862706fe0a2c0ef86a91bea04cc38682f91af6104409c45cd8a9602c42e680168933133429c85510ff21d5424c45cd899a14e428884470aa21fe43aa85cc8f07152c058801703be049c092870c8ddf0d2c5b1410b821605da364c70715711a5e093812514190f3e3838b1082b71f6c0ad83ce813312c404c86070de5017602e86390b8e0de232dc459157d11de09386ab08ed18161868d8a8bb330ec0c345cd8dc21c1c2e2cf1d15b112663708f1d0b990206040818a84ab0c5c12a419587761a5c80a815f0d9a17442f181950cc215aa245c68b20ad10d62e183be865b14bc0bb84350931082e19682c682d704042ec40b1891605ac10580b088e714ec239420b8a92401438a820a8917122c0b5854d0e0e20443c1853d1f2a1d3c3a185c50e2218122e2c0730dde1e6c3889025150915363888a308a5b14b482e80f48917157c05841bd85fa122a0b5c0b10a9605ac2a483610abe320437f80910c6a18dc046818682d701cc058855f02d602c42af854b0a920d8437f86a910220e540de843f86263a220d6c7250359108e4f485f514a10e5637b8186835b02e40d641958a6a405479a84d082d71c440b58715144905ae408816b0a7a144438a843f0b8905ae29e87110ff21fec3aa87431f2a108a058c2a702d615241ad88110dfe3e2435980b1155e1c443838acd159e18b40ca88b5011a2a9456383951345) (ReplayFast.packedGroup 6 0x1c444fd85b71802094a009c03f0d96013c05887110f5a218c00980878dee0022009c4f313aa26742b980130a621e6a01fc6cb009e02c4408803f010e11e445383bb00121a140b5871107fe08045214087807e204402780b10e22161400484d5010e098c0928309170608040488b98810f02c426a804f077640542ce82a306b610ac2a584410172021c1f18e771e6a0dfc34782e10ec5021e1dd90150b3a204421582010c020bdc35184df0ad60a747b78251010e001c7e98dcb081a24d201fc6cb009e02c415180c508f21ebc01f8811001202c4266804f077640542ce85ed0d0a0cf4388830913f628ec1ff81f704d2180417b856b048a189c63e85c70a5a0c7408684e507721f3c3b58785042e16e4157410d899a13f403b8884818b20440cb80c90d96013c05887110b6e031400489d4818b1c441ad842b01620a8c2a584cb018a189c7c4837f09ee1ad437886f300560bdc71685e304fa11541718dcb1bea36ec24686dd1ada373415281d903c503160868a8b11960312086c10d08820312086cad7096e0d541348306818b043427284330faa1d5c78e40918a1e122c08084a8809f02c404880c5070200dc266804f0a7a11c408e8bc701f638847b381b6818b02c4048835b0e62065408e824f0e320314004827f1eb6218c0db40c5816214f44088549018a06da127c195023a22cc05b83550ea61dd4260862706fe3fb41c086a90012049426682e709c620520cac53d204e1d043aa8f95036e20441c080e9099a0652058c2a7049a02c2062c4750dfd02c62c282a706b6057c05882410c66157c04081df054603120d5c4870219031676e883d05060014155871d20de419c0d5833303fe093c06280610bba2212155c25d03a2113c33840b1854e077c15382ab1fda02c425982f585160bd2155c4f5054e0324074819702660a2c6fa82f90556120443186c88903304405b87510e760014266812502aa35ec070848085570324394879f000a11041558513817609a42278da889eb0a9c277c2a10009121e26681c08903113c6bf447f89c60f2223ec7111411116e388845a88f71c444d744798e22262a22dc707164511163838a0a884b0d7c258870108f215ac27b86070dd9107e317867087ff098c51843e9990218d42b843cb901a0b0a1dcc53b0a690e5e2678576857b146415e43798a86217a1b8c4490b5d0d9628d8c9285eb182423f40998ada0262114cc2d04510b960288aa684c70fa4131410382061bca16cc52f05e90ade0b083708567167434f4293a02a18041dc418185220bfc0c0425386a20a4429c82ff09961aac20f82d909de1e5210cc93504321252121c7cd02ed08de2fc88dd13c108668378fcc8383138c7c341b78e220aca000c2a30002152c21f8188836b118427a41978a72065a0cac5b10b6506463e0848118d505fe5cc80ff139905f634d82b70ec50486243802480bb17542ed8024805b06dc2ea81f08033136471a80190212007a00cc45d072d005e3ad8cd6800300041538051002e0d5402e8019024a133424e802d0d520b9c27188150b260e02016c5d1061a0a541bc82e5005900661268f9f0ba200642c281b5032901760008051054e04842c9849d002e0494266813300ba02dc1c080c91afe0f2c1898d830dba35f2090c001093a04cc15380170a963e7c26f8001024a1334028805d819202dc6c04017802e01740908c2d0031017602e81218b26024202ec0171f3e017200bc017017f098c2a6405d893a152c26f8133185a01742c240bd8e22285a02ec4cd02ca032402e8d810e2216da02ec1270e221eb2016c1c1058500661ad853108561bcc02e82f706fd0006000802d054e09340744001806e0a9c00083e906c60062000c051005a02f407484451f3e14c47c086f10bda1a1400480bf04a614542a582430a7a1c440008baa817f27544cc826b139502f6524800901d2261c137803713ca0ecc11b8df9145901ce13487f2805b01cc1ff4001868607dc1aa815d01fe0d943a087470e8a1d543b687db02fe05f47ca847d08f602f405f812109de116c3cc8425052606443dc8001081e00b410c4073854e01442c98072898309a47f14073816215242bd807306aa14f43988fed182202dc0fb82691c490ffe15385930982024214dc561053509161af86390df90436266810c80a3091402887070e222aac554824d985a0012122c05115461c5c3878aa9155630b400b410d821a3c72028c24500a2001461682ab0a7a0014616870709aa2b6422083ff0aa209342d989a8849b30b42898ad90f46023c126835303be2ae2126c24d07f309941fc43ff800a30b43fc87550aaa1a9455c405186c60ffc00c805087ff1c647cf84d507fe152c2988573030e002409287110a7a2b742db8ad70a1e05ec086c10d0791164e1898df68a27144c2878ade848b164c38a82448b27005c61687150b2516c63e990268b5b15bc78245898b8207a2275c6871359112e22584ea807307ac01c907282b7056c64d458786260b1a2bbc1270d5612aa2a7c1a917450476388811c8a6b110405d843288ff113c23f405d80ba179c2fb452d84d207dc29d80bb08823f8c3bc877709ca1f741e444fd888202ec43883c889d7110458744e78e66098211bc1f70b7908d60ae8123046a05e411c82370f2100761a7801c883f0a441a89045083d13464078fdf0b3a))) (q (q (ReplayFast.packedGroup 6 0x1e3c3338b3b10222e342a081250721064e05e8b5f032610fc566419394620c6405b82a7017a2d7c44486a90a8e3e24313819305de2cea18cc0bd07f22d7a0c9c2a7017a2d7c0c189c701462e5429085471f12189c1d18a85050a174205ec2a7097a2e3424d8acd069a0c2c5188d8d017a1d4418c833706761e4c3af8a85172a064c59d449b89360a9a25ec2a7097a2b3424dc3610812126a25ec2a71462204412e8b3a89371c245ca442384a604044e84391899e06ea180cf8d093622220b3c97b06020e444c88167133a028c382899e87230e44389899c872306140b3c1670602151444184230721059e0c2830102ce151c44141679332059c4cb4391931e265c1808f8d02ce189c4ca89990a86336c1c8875313261c943be442391d20c021c8c3010a8a0e420b3c30111121aa4474898f12f60d5442940eb81d63bd40b34249851600bc051824909ca09fc4fe424984fe139405184f3097a0a141328f8d0306189c21189a915b2185c2218543049113ce272828504fe028c52e44ef9a4a35240a58d5a89cb1c1425e44c38ac6303225ec27f05160a1452d8183134e028c5758ad70b6a12f43a08ab70eaa20440748f1d13f512f613f828b15ae0a140c180a315d6296c4d385b50e821d545f889fa884726a40498a5c860f0d5405b83070dc105360a68ded1c9a051c66c414d829a382409d8cee829b050409e8cce802f108c00b814d02963312211ccd31c9605246f341dd932617c44e44113897a27842f88a3281db108c5184069933a1e844e3406184fe01fc1ac833104fe058c0b086d5003e01ac12d806100da01a401085ed02be140c2838c79001a08ac3d881a30226061c79b8f570622077427284c30d5a03b2272c0e909e6170c79884e509de04ec09281271866286434489fe89e7140c37f44f1824a049c50b44ef987a1b3c61c44e597b61b3c5f044d58a862062266c2fd05221a3475344cb85c20bf4149404f812a147c224804e899316642cf867284f3336c1ae4253941209e41298184874702dc1aa902517f2130213cc3a304a6028c59185e91f1a189c44489af161e13ec58484c90e9e1d0c13c839f059e03ec58a808f0a0913262a18f951e3a2bc435b8b1a800300045ec44a980022dda246c00117a9122e0008a58890f00044fc448180022ba223fc001172511f60008b8088f7000455a447980022bba23ac001167111c60008b2c88cb00045a9445b80022e1a225c0011481111e0008bb0888b000454b444180022eda219c001131110be0008a2e881b000450a44018002281a1ffc00114450fae0008b7887c700045ae43d1800229821e7c001160d0f260008b128773000457d43a380022c7a1cec00116410e5e0008a6c870b000454f43818002279a1aec00115110c0e0008a82860300044cd42f780022712176c00117490b860008b4085b700045b342c980022b2a15ec00115c10aae0008ad4854f00045c842a5800228e2149c001161909f60008a4e84f332143208b2316120aa4531826386860f42129c001163e060c57e82530eca198c5548af104bb0c04091834f04da02dc1f5425380022c7c0c18afd0e122c8a128c7050f59093e7ff8564849b0184454424587b6085c1eb41a784f2069c3f681c11f55085e26e85a68373182c80441a7842e0d740fc815f1ede09e47d582db05923f0c0d384010b2a06e210bc20905b50806384871313b107060fc8ff51e2d06ee184830280b703fc28d84c908b215040ae805a836f214c41c86c1075d06b626987208357165425c419d86c239fa0cbc3df1cf2235a0cac195140a1a1c50541958d121ac20baccdd1d82037469a416d81ae369a0b5c3a3040904c625f80d901c232da08ec51d0e9e1d4c4138725207e3d147c2410d800206ea062cb890be217bc53f40bf898e0af205ec26d069a2024370402f800200ba059c7851c6a0e146294037806e25f2058c69700e101460fc827b1082376417640378176260a009c68b1691001623280bb016e28f2000c2a7000200dc002801308f900de0028013006e02cc2c286f700123a2418887110a7a2c3c57880c51e3900de05980050026014405882a9006e13c42238511099a17fa058c01300a222cc3aa87f90ea61dd43a78743016e0d5400280b30a7a02f481384c108f6189c37b800906fe112c35484cd016102f6009871114c502ce002801308b502c60e08550800b0004126800509de02c2002c013088a004c05980b9000a0144120855f0d5206ac074400581661104002823301920a2c28940b380260f3a058c0130e05024630a89f4810f04946bd405f8172039c0ba817a809f3bdc0b6403f80c604c2009c2a7009e004c15480b1017e013c2c2803f02ca021a01fcf670025008e6e686c31ba9004e05886cb007e004c04884790f5e1c4405888a7009e1bdc00483bb0d0a05ac05e8197046628ec1ff8a4305261a3c31b87f7004602cc13f825c80471aac09382fd099a0cf402f83c909ca138c1cb87e30fce1fac3f087850e4a1e5c40d8fb5085e04e4371819d073a008a02fc6ab067a1fe43fd87fd0f1e1f843c28723027212bc7da86e300be067401140c5899a1d443aa8f2f0ff211fc1cb4091807e1b2c027808781621c443d68863010e27543da85731fda2fc429886270ea606b43cd4013807e1b2c02780b1002611e43d780bd0dee002409981270192) (ReplayFast.packedGroup 6 0xe041ef81ff096905760ae812317e20d4c16b42358dca09345f882350e9e0b2420d848a8473114c0cd81b904560544086826501360324141835b1fda0aac0bc8001026608e2155c2651bea3fb437e800102660b4c6c3409b86b20ce404d8e8883eb113c22982fd0522041c1a0815104560434372819b04ca11f415283cd055614741ac81f5104a40fc20185ed0b760d720a8c453021a041c15681510d120a4a156c453020e1a2423c41518d0a08ac156811b88a6043422783cf020e06e420085431f2a1d3c3e2871f07a21d4439d815d07be1474372879d086e048c05c811b0dce066c0a88fed01d1054622b844f08a604341e7819b086e116424f83c9065a03ec2dd81510bda036c1fe42ad88a61a24083422b88a604341dc81070d120d04227847107c614742ee82db0336099433685ed0dd6209426a83fe8373114c0c3419b88a60d8c2278593086e189c319845b08020d6c316865f04ca032414185cf090e0a94217824d020e10340c385690d121b9c1a0819b1f0a14dc29f86ff01d205cc0dc80c305b2178402981011ae5066e14883090f9e1f443c28793055e0ab423b8101033603a4029822b0a9214bc22e81fa88b7164c2e781070dca05e41e6837908ea0f3c213c305076d0f3637282e10526132c1dbc291068208d21b1c45303110c6e1e683b685ef114c08642318a4608c473d42e581c219ba125c24b066509c6144862d06f909b6172827104da2952172ca7704d22afa0bcc17905c905be0a18d26818705c4273401d86c61c2438980bd003a11fc083810d1876204406183cf05ee01c4213845a803b1c4c05e8f410e1228cc3848713017a23a4567826d0a8e0d8c185825d167a20441be80710c4e2e1400e831b02dd138618187090e262a1c05e88e914a6198c4f0825d14d108fe72b864f1cbd08f6268837e847308fc270823d047238e2270cd7904763612225cb2f0246289211fce331c8208fc6bd4377800e31e41bb439b824e0fb405d89ec840b0db400b40538896014c50f8183130a081452285210736290c0ef8a130b2628140ca8218873708143828a44840b014c50f80a30895014e02987131485014e81682050f561ccc1cd8a2b00a61382102c44b11d227d418582050e12278c7a08a448737112c47489f504da112c51a8091019210f4130839b13c513863848a44897f0d1c1a2816682430a040904435886a1c02228c095017210f4072872d0e5e1d543a1825584aa1eca02fc54300bd027e143809e860f09a4183405186b20142215c31309ed06ae32e81aa83730a1c0dc43339eca0432175c32b0855097e204810c846b0d4411a400f866a0baa001c00f000507e600386a082db01c405180e8823303f41a981230232138412f41198612086408c86bf0b5504fe0fc83590665044e228850a81db044c0764017802e04fa098c131097e05b466e417589fa05d20a5c52b029613f627e8bd68297052c07080db20e1052e282814b0a59141666580df1945005e28280168a5b2f7c33444e99d2613a46c98d0a8a2b331c66580d9196504fe00b884b027e050c66445139546280457b826715e914462f28511027e052466a45119c2237a40a18cca8a1f194c32c8e008a0f28940928b728a0b04f40a281411999140e184825287eb0fd452644a3899e128a27ec0e101b6350a274c0d701a632a2068c0d101b2037c68543f1867635041f88d42895f17241eb44ad895e13a425644f981fa064a067c07f06da351c5e880cf1fad0aee13782ba89ef0a140d18c6689eb02547b044e79f423ec2252c45d1c89027e2a3809e892b2044074446589f23ab2220c4bd1a45006e3399015003510ce2528066873b37946f480d91ac90de61ef8378857b188c336417985460e740bc847b06b60aac24382830a863fec0948c6f05790e761248f5a867b077c083417d8d2605f2192c06d03610a0e1ca848701760a92126c38104d2121a114c17904d20e5c17f83d082f311ec17f82e4820f041c0c4408b81160cca083c17904fa043408342199e521632083c02f0bb205e41c0840d02f210040178c2d020e07fe04b842e820f3d1c0bc833d05fa00bc616843302be40541dd85ed0bf607fc61b8e6b020e121c40e81f704d215e4199876906d20dac62b8c5b1d3107fe21983bb0d0a40542f6833d05fa0a44017893501f60abc3c4876d0af2041c2434179805e06241ce8179020f061c80a860707763b741418359045230b42af86330482125419282190cee0b4c2df902f1eee0afc12d86a303fe09340834395816e02e4155417982f20e540004179985a110423a847b06aa02dc170818702f230ec3a984e7072d110614580c908ca0aac05b844088cb0a2c05c8441821a061c61d86f7001204cc4318d7b05ca09a41e8439d88ca04341ce835b05da150c09486a90dfe1524355844085af1d3c3a8879305ae3a543bf41f586a605743cc81f51cc50fb6092812714210cde19b83ed166d13ce34589d289cb35146948143195112f625e8149027e329225ecd190286328a24dcd391a3604fc69344238092011473d43f984a603f421143f386260b0a1c8c095012e059a1a6c30f1ee90cee76f8ee307e6352219bc3ed024628b2198c70501790c663828a24854f1c4c3848a5083f70cc40fd419386120eba05ec2a7017a2d7c0c189c711121aa40518b951462064c1298f090e82)) (q (ReplayFast.packedGroup 6 0x402c00d40ab9cfe006a052ce0903ba0f62040c55b003501b63b2801a80d7096c192825880a3060c00d404786c20fa2017c5d3083d008e6278156803700bc04d8189005e0a2c00d86330bba19c200dc01b00a21b9c3728487008e008c086802f03120a2c1c080c9050610040fb8345181e1a246d9806b081a0d4414887810c4e08f2035c02f03120a2c086840106120c446d3405180d609f2023c01b0046093200dc023021a062402381070dca08a4064802f03120a2c04d83951b52011c0838023021a05e400d805107a20e5c1ae827905fe06041a08291087a1d3c22280b3060501460c4802f05160d6c00d810d03ee31443968737030e0004297805106de32d4071808f03ce05dc6d680fb0db6055a035c18905ea061a011c023008f00bc0ef8188805b034416c40238312063c017828b010237d40118187019210ec052809b03b62342011c02f020e06240c78081005a0b841458df508ea10f417b8189021a05e405d802f0516061c064802300020de465c81cf015500b60178107031204340c7808102f2006c02886e506a200b40918395030e09a4000852f0ea6053c39980fb178e05dc04780e301ca109c08d402d805e0a840c4802f020e063c040828b1bea008e17b810d03121004373802f0516061c0648283054a10bc0008689087a374c65c829d03ce19dc01140018002060c0cc4001830600b40238001026601dc036826501aa036c070802f013617746bf8d2b00d619ca036c183005a011c08e8133000201dc017809b0bba38ec33980d701ba35ec693806b8456104c82f4047830600b4086804706220004099806b02de00bc14280770bba07b403680db01c234ac113867280db38ec06e8673035e349a035c02d062204cc0c18001050a07440c8809b00d638ec06b8671102e35ea035c0d501c235fc40b867080a30c241828478808f0a146fa404383060472016c04303060bd4086802d008e12a4312811d05ca36cc06b8ed4808f060c0b7402d89b200b2021c0c90abe0642016c183021a04740a1806d00ee0bd4188802d008e01443ec81e903e2010c80140518622047403b832d0a5604b406d80511f9e3f340d98c0680a3052c04d848d0c4213ba023c07700da050c0c1811d021a00b417a81a7019100b61888047014a03240168050808f14cc1888047025605dc3e680a100d6401c32b4047862205240218047200641cc32b82b882930c443ec81e88287060c017828b01360522036c183023a01b40a1432d823a0cb40b7c09b005d050e03b82f702921fc4196817102de0cbc33480db028634aa0b7c0dd01c205bc69c432d80ee144407080108487090c06a80d71bf9090e6b680e11ad101b60c1802f065a1c740c1810d00ee113c2ee853307b60f74036838d1ed6090a196c183023a05242278191830600ba0a4c07711a206440b885fd01ae03840a48d6885ef026c22a42f58dce060c19e802e82a30a1c0a842ed9c76194c71f42cf859e1d2c41883470a421b4c37542db82c6058400f429d9d520acc3394281905e1baa134c3530c85090609d8d2c845305e4114826907a20edc1cb419983be00ba089cf3f07ad006e0c4828b021a026c00d86e702261284254862509be3b9c76b80df01c203646ae8d0118be376a00dc01b0bb2041c7f2801b022609f422383eb05da0a2c2e88187017212a4312815f09be134c04080c91bb5006e04d81071fca044c00d827d088e03a41c283eb05da116414585d10172131c254862503320ef4120419984fa0bb405c8481019209a46d9401b86be026408984b1084a0b6c00d860d0c0e0664140829d0dfe13fc34184df08650b6e32e9015030d044e0898811020d044e08686e70a9212a4312818906b60a2c7c49005102205e425986ff0d520bd4064809b0bae0a0c6d98dd30ce609a408d860b07020e5c7ac8128801f0a4400740338066044a16ccd351d82034c6d341459a5e356c0a28d4885af14943f242d384a61c4c57f42c9816e065215ec0050e12129a15ccfc301121072156c23517650aae2708a72852708044dd42398e122da211ac70916dd08ae338832507ad07d60fa8b850be62a320ddc4d316c503f60928541099e13e407e8309094606ec18e87390d7a40820ffc4f3136107d62f885ef14f9022e05e8ba70bea2a2a019c08b0a15009e0f18027006633c20eec33b07ea0fc2034c06902ce17cc0ee41c3886a1bfa0dcc0ff020225fa0cdc9d301fa057658b80ff1361048614a854f0241054604d8672823b0a2c017411b852610f41e7409b88a606241458f5b0b26114c08386e7051604742ee809b089e37d408d855f0c66090441e8e710579046e08380c9050605e46d6811b0d9e0f3c63283d0823b113c14381c30102047208dc6e7023636b208ec45301360d8c22782f7050e177421b80c90506061c6d68c3b1bea0fec0bc8107023a1b0c367811b1b6a36cc14983cf0572134208ec40102371a2436186db1b6636d46d585e10b5a1364798409b8136114c2e781888137114c7f284530372041c0cd844f086e08ac0a8811b05c211d41ef811d08f6026c6218396823b114c08d82e1081a150c05c810d08f2113c23a8151020e099460885dd0239046e1158453021a041c373819b02ba0a4c7f6811b1ac20dfa0aec1510456114c08386e50336113c132843706820a4417e81f5047208d41ac815d085e) (ReplayFast.packedGroup 6 0x75c257409d825a096c2c581a51fa21aec0f340919afa36ec19b843d07d901d60c6839880af0c145948a0d10a62caa01dc09b025a04747b880378b26073c06481a70d52012c2f6828b00420144051812d03a2026c04e815d007613140a4810d02da00dc02b8053024a12dc7c3874f0ea2115c27188270e76142c20388d100ee055417c86d30ad212fc375405788b203fc0808f8712fd00de04880ff020200dc05b89a0807704b40e88051013a045c0e780c90096069c051828302ee1974317828b013606cc08e83d9007601d4264860b07a602b41c883a90936015c04880d90389027609681d100a2045c0e780c90096069c051828302ee1974145809b013a02d402b80050d0e024205ac1cf019204b40e88051022e028c04d828b009605dc32e81a7050602740ca814902da04941ce901d000e06fc2b4907303d502760648e031ae6036470a404b8bba012a03ac09b05ee0c7c7b8404b825a07440e7809b0ce60b5c0a4816d00ea012c06480cb09d20f1c0e5841903ba027408f8125066e27c45148bbb0176077c3128df2813b012c04d82d7019601d43358673039e032427483c70832072c03b814902da1314145862d025a07440698133007e0b44166825b026e00540b080f70b021aa41f3828703ae142c05a81070139034e6948e4901a635f2065c04b013619cc16b814902da1314145866b0c4e04b40e881cf0196096c09b86a905c203e408281250a820c2c2538f8702f611643a98b59042a2d8a082c30b05160a1c4ef40f9840e0c2c25380f9065a061c51340f99f0e0c1c32d40cb839e03240b6828b0266029618584a70d2e1b746c1409d9a3e05540ee873705561f84256809d03420a8c05283d90422347204ec7590eba032c7af8e29081e3aea025c09b0ce6012c04d86730516073c0a8866b17ea01d416b81490c5e18b409681d1020e40547fb810b013a01ec07c8567048a04cc0d882990cf60af406481050d8e1b746f14105819236fc361810483630324312843103530af46f940f980f6073c064809b004a0fbc81981ef03523a0c15e8df30da6028636e8de0813b028404e901503621f3407c802507de0e3c0eb85a90796189207cc56708ce0a7c12280f88217073c064812d1cce30dc2858fbf08d204dc33c8681058e10c415e8dc30d7a371203ac09b0ce601d480a804a80eb01d404d8673051619ac0e7828717ea20a4085831505c604da085c09b0ce601d4096866b05ae0524143828b1fee073c4148bf503c2032418781c302661be408282bd0392042c3618cbc83931b0c6b8410b82760832082c0c9057a35d46c4813b198501d604d867305ae0524262828b0cd618b4313812d03a2073c14381d5039207841979015019201d4082825b06be0c3c31285a903120adc7b54105820e057c17c816d025a0c540c480fb082e041415a810b069202ac7df8032821703241d08053057a09c43438a2713fa10b44f54075820e052400d8179075a0e3c1228315026601d4085432f8136012c33942d7813619cc145812d05ad00ee01d882300cd0a062908280865b287450d89df0afa27ba120c4bd0882090465642a5854a1b143b942a59bba1b7c6e2424b8a42147c5c241918496061a02dc43700b605fc1528191029605245cc8b9f03be28ec1a58b42854b11240bf8a2902fe016c21b819103be052c0a48b3316fa0d2c5bf429d82ca028c0c2417f887a0a9202dc303089205fc181843d086e2e9c51d89cd0dca0a74074805b17320c960a183198296076a14ec303087a2e9c0bf89cd068e28ec21b881101a22d0c0638b9882ff0c0c21e817f00a20a743848ba682ff112418140bf974e2e640bf89cd073e3c8405f4303817a110c3828b84849b117c33b824c86030c1c546419b80a2045a0aec19b02b90bfe70986551bf9066e1518101033502462418090827f032409f8313192104fe030813f0e3a32441889067034d0bde0ab8149023903f619f80fc85eb04b40e142e5824a0652170c38f02f10b7e22e80f285b31c14519402b81ca00aa0f1c1e7033a39ba013c0270b22078a16bcf7102390ae615c86df1a8d0ae66ac86dd1a8906a60d485db03dd0a9e50e84431449080e82c8202854b110c05e42a181c6058c789425589ea1f0c3e587550e96095214ec29d017a110c5ab429d889210f45b4427782ae09da144c2a70632289a141c59d0f1909f622e825884f309e413e8d5701b633ea13ec0e101be32c213ccd3f1daa0374674427782861292138cd171ba60374660405780ae1b4436d8de080370b5c00d425d9d96006a12dc27100350966325801a846308c400d424d84ee006a122c289003508f63f7801a82db05b400d409f813e006a115c465003508a6211801a842f085c00d42278602006a0fbc25d003507c6122801a833b067400d41ed8812006a0f3c46b0035077e331801a83b73aac00d41d19106006a0e7c8e9003506ce5df801a834f222400d41998976006a024c04900350646800801a831f39ec00d41899d02006a09bc1370035061e79b801a83073d9400d4181a01a006a0bccfeb0035028e051801a82ef3e3400d416f9e76006a0abc5450035053e26b801a8297137400d414989b6006a0a1c523003504b62a3801a8257113400d411d8aba006a08dc559003504362ab801a820f14a400d40e58a4e006a071c5250035034616f801a8167)))) (q (q (q (ReplayFast.packedGroup 6 0x20ac1b2404380420c2c18485030e0a2bfa01cc02101460c2401a80e90dbe1b1c01c80430e0a174402880a300ba26347b3824913d60ecc095805e80bb10dc2e880a3025a0df4313806b1ece0c041244043825a0df42e8843700a2028c313804300d63d9c12483071515010e21b85d114a2262c7b3843f049214844f485b700e500e601082f901460c2401a85d104ca0a540748051025a0df409b86df0da61b1c36e8039008629444c58f67087e092429089e9204a024c6328745059e02f43ed85ed01c63fe41b2811d082a1224521404385f21b7436386d30dbe00840518309006a00e42e8826500a21c144c68f670492010c4f5813d02820d0c049826301d61d1c327876d0af100e605180e9024a1744028812d06fa189c02180390a8204942e88051025a0df431381370d6a3d9c12484bf18220d54183874f10a60b9c0b38743104e2a4c22b84e319161bac0a1812120b202f42f68bc2807327647b3824900722a82021c0a100ba010c81b80b680bb1744028812d06fa04dc35a86af06be07940e6805d1ece10fc5dd85e706ee03241c583be816f014402180071f3a0b440a583da81430a5405181370d5e0c941094043825a0df409b86af177639840ac823e806b094c38280430069027e3898b6a8137118412c40998cee060203cc18301d100de09580e305ed00d601a802105a500d601b83250069010e0d386a902ee189c21b8a0b00862c742678b1100d7150405c8f1d1f0e1d4c2768f728087282c0bb862710222bcc1a98b110172150c3d987530e4a3e140958b0a806b0144129811702ba010c3128035010238542218b10806b00d4129404384a6057408b8b170c4a134c70c8035806a2bcc028819500962c4458b851b088602e416e8f6714c900d658b84d3032a0d4c028815d1622150c39040138d120c44028804b0d16291408c8012804f3f0c09f8c788003000404f806b050a027c0bb8627006a000402f8027049200e618383a301d2143417b4035813e00040218021017a1c144e44001813e000401a835b10ed00d601080bd013e017c0d3835b06de01ac050803902da00d409282e9013501ae01082d9017900e61ad836f017a034418983d9022e143c17f403582660cdc04d4027804202f43828a868003008405e805f004e000401a8cdf0c8a193c67381ab19c900d632c86510c8e33dc0d58cf88003009c01080bd013e017c0008177035600e432c865101b603546aa80351b9d00e604f802702ee06ac1ad81a70002008405e805f00d63b4403c89c91466026405680390c51026605b809e80f3027c02f86e91daa31fc407406b80420c0a01ac00d015a12147e74027804202f404f805f017601e401a830300be008405e80991d9e192476886211ef612e41038ed50b02167c2d080270cea3b1a01ac0bb0002196432886470caa036c7748eeb08c6354c31084b9006a087c2cf835b193a05241eb825700d502ee67186590caa33d205ac0110a22037c12040ab84861452052c3130335027e010809e81370bb432c86551cad017e04080a5013602f421b809f0156272405a8a330176188401c8a87015a09cc69e8d390c92134c2678d3b171603a41da8b8504ba047c02f40bb86b602de1b78f6706262cf408c8b0a816b099404d809f014a02ac4e481770c4e10dc142824900722a1c51980b706aa05a41d140ab81360cc2052c09b0143014404fc0bd0e260cc45b0409d825a15c425c805920b1026604c86450ca63b6204ccecf0c7e3b4a048c449012a329c320408b8aea3ef2033c1f5011501961d580b2809707fc34484ea801718c400586208077054c18e8f10807300e41c88093139100e61c88a86805f05dc0c2402d843603c45f14021804200dc04d802f005a0c542ee8099009604b412d859f00ce13140e7837d0cc204dc17486a90b3a181c04f816d03a2032415e80390ede302c13640399af60b946d9402f9ee20bda016c04b005a19840f3812d06fa1774010803703a239c40c2802f0c4a10c40e7803a805f0eec818808c805b177401080370096073c04d80c9005e07ac01c81af013e10c4016402f839e04b404d802f02922044115829a805f177404d802f0ce2008401b812d03a2073c819809100ca0bcc0f88c2d036102460e785dd0192008401b804b025a074412d86070b3a00ec048830b06e60282048c30b094d00ee06481a88043177401d8149006e012c09681d1039e03240b680210c121844306825b0266024404e8697094e360c36786c31b0e0a0c6c4409d819202740928d8d0e120d3c3aa80050f4a360c1c386c310a62a5204ec0c900a61c240028a19147a27f435581270a7e31346008c0513d61fa40e34091806e073c052402180760434048804b01360a1c017822f0bda00840d1803b029200dc096809d05ea3c3c2038ff70cf2260204ec12d065207ec33e80aa812300ec0a4816d039e03242ee84c5006e012c09681d1013a02445f581a5016a079c09b80ab0cc201941a4898105f203ec1d0876f057a36b43678db2816b012c04e8091034a04b40e88beb0b1600ec0a486bb061e0a541624091807605240b681cf019217742628037009604b40e8809b01ca064412f821d06660614317802f064e0d240998f3303ce17241eb81e1058603ec0b880a501a60e841cd8090813b177401d81490096026c2d08217013a0644317802f03ce) (ReplayFast.packedGroup 6 0x16603287130e0a01644dc4091839206c42c14067825a1c4c3828b7080c3057c1a581df0325016602880a3139d0016488829d034e05dc2e1862706b600140308093007202440b2814b039e02b4125806702d20e8c02c8d5b1a921b6c3688d5f18da358c56c817d101d01fe03f836d18e502460028165053a01841a180b3016e031406f80c7012102ce002829d00c20d0c3828b9b0176031c0c5406181661c14546405d80c2033201ac7130e120412002c86b006a059407e8001013e017438281a702ee1aa4313810315b200141b8826f0a820bbc0c5c0e910222d12081c1770206069a02ec09f006a00040b2805d19161d040d381770eaa071c081cc9104f606bc37d8fa10206062a0e3c06903521b8413480e90123204404840fd81fa028c04240fd830e17b401a80a300da2d5c15d8abc813f027c0e3805c806b059401a8184813f1c1404f403585520d6c142836f062600dc07480fd0069068e0d183f283a7189c0bb41cf82960702092c06d0552041c0408da8803f11740a183a5074e00940e7801e80430f94092401180420042096c02105590276010809c80eb04b403a400b8042002a039c02100e500d6010803480af008402b41d180420a220e7c12d04050406010810082ff00840bf41cd80420a9a02dc02100b507260108292838f008411c41c58042112a0e1c12d063500ce0968032838304b411e41bf80420fe20dec0210ef503b601080ec836f008426141b5804213c20d9c021044d06c60108200835f00840e041ad8042093a060c12d018106ae0108274835300842db41a5804239da0d0c12d1ff9064e0108388811b04b40464191825a083a0c6c12d20b105ee010861c82e3008431c4169804218820b1c0210f59057e0108b6e82bb008456e415b80422eaa0acc0211531055e0108a5082ab008450b4151804227ea0a3c021144904fe0108ac2827b00841294125825a142a090c02114f5047e0108a5a823b00845504119804227a2087c0211375043601089a6821700844c5410780420a3205ec021017904160108aea811304b47928088820719fc83a40f9804202f41378aba81cb04b422e814f01ca10e407c856f02060bea00cc171003102a601081e2808304b402084050151027604e8f4e8203053c13b4055871a0152033c02100cd03e60a7847281ef038c5e940f5829606d2078c0e508d903ae00489ca81bf00845cf40c580422e62059c021151502460108b4280d3008456b40658042273202ec021174d013e0a7827c8097053c12e403b82861242009c353035900460088143054627244ec898d0892012c074814f08ba00ec17b80fb00261a14114804903a60eac059404b899e069c0bb86a90c4e01ac4e7403b829e117413e823100ca0342009c98d002603a44e78543034e1adc3548129136d004e1848193099e049418b803a80230a8c08b862500ba0574008804f1392012c00989d8809f0044151805d02ba189408b868b067e03aa009c4491c2a02042698e1880230a8c02e815d0c4a045c5c58bb313a60c2428f80110432382c1888b4880230a8c0ae8b8b13a60c2408b8013009e0044164824880270a8c139826f00262a546488ade8023112404a80911bf637f468d807706220204332801080bb0174034852101be031434480010bde08647b38b4681bf0d04344828080d3017438289d080bb037c34681010546189408b805d1c3a3d9c310405d80ba037c7b3806880bb037c346834100ba125206fc68d02020d041518625022e037c12880eb80ba03a426981491c31037e28c868d02020d0426682fd0522000475282af0bde1e2c4c5873d0246134c0de40d98ba2072c17840d3857e0cca065cd590d9e3572044c0890a15021e05c8086817f01f403d801e803302b463c8157007a1edc22e82a1003102ee2a08125099e03fc28d81b7062e017478186c102b500a60a58028816f008405f40b385be202a050cd21027634aa042c02116d1017e096837c80ab052c1158f42807b00f46d880a68087015425b4039804200e40ab86df0086050c0a780d108ba02141da83c1047a02cc24884930b2e154c02f81630656142442782eb18f6416c00083230139017e22e814302ae017c82c8176810b1b7436986df0072010c068814f1dde02142478e17028e0f0c67e40858072010c36386df029e1b7477886ad0da63bbc3598143192a104411680f51dda0be422e80d102ae124c772805f02ee021415c83f7047a000202fc8110862043c0c240578b6e1c4c2534043804200e440886df0da60c141848057034e028c0bb80430292017a021c0430e0a094c21f8ab68087010c579407394321c1450b405f84661dec064878d1ce6376a02bc3050616008401c881102ae2cbc21887051662097c1b08a0d155a052411e8b2504ce2c9a021c43f157100e601080390086069c0518177013203a418283090c4e015c3828af3085610fc5388ab9060e286202bc1770c4e094c215843f14de2adc1838a1680870c2c01c84310086097c1a48f9f0d8e015a021c02106160c145988705165d00e602f803906be07b4021405f804200e41af825f052a04b41be81370d6a1abc36f86d30d8e0be4185805f030a0a540af810f0f461b342a7834d0e4e20a202fc28900be1c1411a8b730a0e116428c854109561f8c3b0901901f6084a02fcb7516e2116476d8f8680bb)) (q (ReplayFast.packedGroup 6 0xdc0288375046e02b415c400b800e052400e801302861174015807d04b2002417b80510d42070a003c001003a19dc00480070296002c01a80e90b5a022c15984cf00a205dc0e78171020603b411b80ad1ab500d6051800880570f0c0ed400b8002001c0a58009003a02641ab86771f3e0a5434d830d00560bc401f82d1002a0584230809b01ea01440d1800b008200c611b80ed09dd001e004801d01320d5c009800705e20c34015c1cb06dd001e004801d002602641ab803f000e018c16882e9002a058430287ff03ae3b22009d031002500760d3800880271894716802a801f000403b810b02ae0d1c00e40098002002400781470026052c01c8f9f03da077c0368a1d026a0c544f784a70c560a940788dc0801f00040e840098e26000418580131222042c0e88f9f202a0eec0f681df00da04f42f686850692058c0d58151066a003c1b3829101f61e943d389350f1e1dac047875f0af200240728118802700040e88001030a00c401a8053028e134c03689ef04de004c03680570085004e000803500da27bc0ef80131436014c28b814700e202c40998459143a015c064853f0c5630146008196806b00040098713030a00c403680530356134c01a80090352010e0648149202a00e46d58dbd020e08940698934806b01b40ef849d036a04cc02d81a9019235fc0408d80806300c40c2400f8002244438981ed03be01b40b183490356003a018c013077640548188e2d034a0dec04680a8805f035c70240138002004c02984d300020aa4036810703da051c4ef8273039a04d425381251b55004e38980011222042c000830b055207b480a81df00da0d242f68713023205440aa838702d61ea4047873b126a03ec39a8012805b12640184029825600a2011c03909c9007601c82b08023133c07f802306c900160ba8fc3026100060008077003900060088165030a0014000812b017a074c02f4005800a02e401c802f005a36ec192801102ca001405c8185006a200c6b64035800200440b28313037d00b60178039003a00040088165000a02e402d80e101ba00dc0e78185006a00b46d38043085235a409985d1037d010e0088165000a045c15f9023010e01e2016c01102ca061400280b906d60db460980431ad600b401e40438022059400280b9027635f41428376806b34241b684e8805f0074008816501921c74837802f006e073c7958115030a00d407080dd008609fc693813b1a35010e0088165004e061201ac01102ca00bc0c2871d20de073c08a80371e56007445f836d03fa036c01380a0805f00040088165017a017c313802e803b00e40008011000a114405e81c1098a073c01b80b90086056c07482b105520d0c0ac4001806a074c02c8061000200d400284430039018614e801080bf004400280b90a8613ec7c283170faa1d5c3d940598022001404a82550c7a19441ea403592220042009c03700110046009805100260014008803502fe02f40bb80590c4e0de40864035802605dc31381a70d52004400280b90a8600d402c810d19b60d543a987750982059c2158f67027a04a40b140598026069c3548011000a150c21f813d0252163c0b140358026028c01a843f039e189201ac01302ee069c05181bd039e1e32008c01302ee1c140028013006a028c00880011362099c21f89a8806b189c00284430026028c00ec1a70d5200140e08037098a01ac0744013803a06143828713000a110c05c8543002600d45988bf10ea61c94032800104ce235c5628627035900d60028811026e017c00486a90c4e133c035401383be1c4c0028013055200d4533806d04d62ab201ac3bb0d0a00145f887510e46110c01c80370382002426286ab00d618fc37140138e26004c0028b2500da099c55640138776004c34c814b062a0eec0098699000a2fc43a887930e2602e40f6806d026a144c19082a4802700145f8835307761a14389854300da00d407c8b59188216e400940358ea21c8c3a987250e26001422180390172150c1ef826711ae064455f863f0d52134c371401d803a043c02c8163000a2fc43a987250e6602e42a18067202a0eec01a806d02fe02f409f8f8504c2030431381210d5219dc1bd812905f604f40048f9f00c1019e01c8059038a00145f887510f261d4c39287330172150c032817f00020f7c7c281910c4e1aa40d68129027204fc09e823b1ace023c0c487a301f6004c0334065806e073c004834b00cd016600280b910220d7c09b805f001207b43548627099e01ac7c3805b08b2073c0334035806e073c0308008803b00e4002834f18521c243aa87a5070e00740b18035000a30a43a987250172150c408835f00be00240f6862705aa04747c280fb178e02f201ac1df0121007600e809100da07dc086401d824600e41a7800518521d543d283870ea21e4c38481f7003a047401a80af033a0a3c74b401d83ee00e41a7800518521d543d283870172150c80a83bb00da167408f8619003a180c0bf83df03221aa42a98129001204f41a58f9f02b90016002805900a2027c0f6835f06c201940c9808503ee01a2032c00500b2014404f81ed06c20d7c1a480390e262c9c2538abd024609a413787530ea21ccc39d806500b62d5c073808f012e24d453a80fb075e054c07580e503750196002805900a2027c0f6835f164e00dc0e786ef01d5) (ReplayFast.packedGroup 5 0x20c0534011800e0024026807f010213a2007c357048e01747434005800e0012001c0010012000c00981a7030219f40b684cf0132028c0078011022e050c0a581cf03b600ec0d980c30782040c11b80ca8027003c008800303f2045c0a581cf018600241888f670025000e4088002802b00e40674003801e004408b845d01a2053c0a18003000e00247a4825d03420ed4742835b011200dc0618039019e00ca008c0510011003e004805100120c4c004800f087e0044160801502963e7c0e780e90192133c005800d003602b200ac011058200240078e8f1fb2006c01e80190146005200cc01105823a3c00d803d0012003c21f81c10146006200dc009087e001c1c18f67050a162200cc12b1d1e001c00487bd0032044c0f987bf1f720dac2ba82b68023002421f800f000e060c21580111d1e00f47ec8013002a0064095801d02f22f0c07b801b008a03245e287ff06d6234200ec12b1d1e060c00381b7022601140cf838f01e601d200cc5db078a05bc0bc83e102f500560008007046e03b40b48d2f195e05046a440138002001c0e0823700450046000814b039e02b411b80ed02d21b62007c149006e003c7cf80d102120444008825d074e0eac16d804902021a4c34d801e80230024007845d028600dc00882b506da0da437d80328023003c068803700220f0424780130002052400c82370dad004e003838300110046000845d021200247cf8143000e0124160869b102201bc0f4835b013a0a14076400f800200dc2bf8149000e002402984d3002241bc00740118002002402984d3006e15fc0a48007022a1c74007c46f06da002e00380390a01001e0008009000e060c03e8011001e05240058013062600dc028842b0afe03b40b482371f3a0512009c00b0022066c004400b801e05240088009000e002c2c3831305960c9c00a400f80020044029807b00fa0b6c0048007030601e40288013001e161c189820b064e0bd2009c00900a200440038013022e193414b82c506b600560eb836e8027004405280088023001c0a1814b0022125c0ed401180f6001c00882d101de3d24024842107260ec401081988023052c0a181db0296001c00483c300760124230801100a2036478340118296050c0d381db03020f0c33e803a801f065400084d3000e060c007807700721c14008898c80170004004805100a6134c0038183032a06e470c40078002002c0038149003a19dc0048313006a004c34d805100420054084829701ea2f9c0d181690061008622e814300f601f416d80bf00560084012402b874a1ae4097804a8027007401a878d0b4a0024005800706260a0c44c80010292))) (q (q (ReplayFast.packedGroup 4 0xb4329810a803700040048005034e060433f80990146000c2c3819480230c4c0084019801e001c014400f801e000c02a400f8002002402984d3001e000c009836d03b2007c00882c30596166c14c80a30d39004e00080090006014400380ab01fe004a007c00900a2009a002c0051ece0022002c00f02860024002836d063200040048051010200e400c812b015a08dc6a240198002000c0048051099e05b4095804f015a08dc1e082b8800b0024188800900a2001c00c8081003631e401c8004803700e40ba40198012000c02880070a56005c01c881102da0ddc2678d4501b633b2007c00100120d5c0018051000e014c269800f003600741868605114a008401c80188043088463c401f8006001c00f80391991007e00180391c0e35ac040802e803b000402984d30012000c02880070072004400e8cc91c0e020470280dd01ae34740138d6a803b006c1b6800880373d6c004400f8012003c2e8803900120c4400d400f80720024007836d00370004029801109a6000c0038cc91c0e020470280dd01ae34747e18d6a8027042c38280a313190046000800900a206e2007c0010072014c269800900060c3414a800f0cf6069a007c0090006186c30285a5061a0a540288007030e1a44111800f002217dc009801989d2020428040139d36) (ReplayFast.packedGroup 3 0x2a006c00f0292000419280030026003401c8009000a05b405181a700e602640c081271c9e19fc33d8194801b003c0a58009000e0034007836d000a05240d38099003609e2009c00f000a0524099400f800200340028007001e04cc00980d100a600e42698ced1dc203746a24013801e00340048005000e0db43f888d0801f003400180070012081405a400d80020034029814303b60004006814b00a50036000800900060144007800d1f8602b40028665000e134c009836d044a007c45f814d01fe193c085400f8032003c071808f03b6052400080050012069c04c816d014604cc029805100e6049c00d8e611cb2)) (q (ReplayFast.packedGroup 2 0x1c0bb83c102e6011c0c680c908160052002c001001a020400480050006069c12681808003000402984d3001a0204004800b06da07040078011001a0204004800300a237fc06a80db1ade0824691400f8012134c00680810006001c0088ccc8017134c0068081001200140018051000e005c0e086650fe2) (ReplayFast.packedGroup 0 0x8003000a013c0c785a308ba003408d80810012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28028 : (runProg 6 (evenMask 217) (s28028,get4 s28028 0) p28028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h8 h12 h60 h64 h72 h76 h79 h80 h84 h94 h100 h103 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u124 := (R u60 Z3052 60)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28028 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1083 93),(R Z5236 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1954,Z6105,Z1954,Z1954⟩,⟨Z2768,Z7232,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4224 u79 79) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1234 84),Z5475,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2162,Z6554,Z2162,Z2162⟩,⟨(R u113 Z2939 113),Z7509,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z475 12),Z4506,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1419 12),(R Z5617 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2319 109),Z6866,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z750,(R Z5064 u79 79),Z750,Z750⟩,⟨Z1712,(R Z5791 u103 103),Z1712,Z1712⟩,⟨Z2522,Z7061,Z2522,Z2522⟩,Z3561⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨Z1133,(R Z5262 u79 79),Z1133,Z1133⟩,⟨Z1983,Z6150,Z1983,Z1983⟩,⟨Z2784,Z7308,Z2784,Z2784⟩⟩,⟨⟨Z291,Z4326,Z291,Z291⟩,⟨Z1304,Z5504,Z1304,Z1304⟩,⟨Z2197,Z6713,Z2197,Z2197⟩,⟨(R Z2995 u124 124),Z7533,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u12 Z513 12),Z4540,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1476 29),Z5645,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2339 45),Z6909,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3328⟩,⟨⟨(R Z907 u20 20),Z5102,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1789 u36 36),(R Z5826 u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2555 113),Z7096,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4136,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1169,(R Z5293 u79 79),Z1169,Z1169⟩,⟨(R u8 Z2039 8),Z6362,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2846,Z7339,Z2846,Z2846⟩⟩,⟨⟨Z320,Z4378,Z320,Z320⟩,⟨Z1353,Z5536,Z1353,Z1353⟩,⟨Z2238,Z6745,Z2238,Z2238⟩,⟨(R u60 Z3056 60),Z7635,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4627 u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1507 29),(R Z5682 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2395 45),Z6982,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3451⟩,⟨⟨(R u84 Z1016 84),Z5158,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u100 Z1856 100),Z5935,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2605 113),Z7124,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4183,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1199,Z5438,Z1199,Z1199⟩,⟨(R u109 Z2116 109),Z6462,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2870,Z7385,Z2870,Z2870⟩⟩,⟨⟨(R u8 Z372 8),Z4451,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1390,Z5572,Z1390,Z1390⟩,⟨(R u45 Z2297 45),Z6822,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3072 60),Z7705,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4676,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5723,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2505 49),Z7024,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3498⟩,⟨⟨(R u84 Z1032 84),(R Z5213 u79 79),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u109 Z1905 109),Z6018,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),Z7160,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1096,(R Z5243 u79 79),Z1096,Z1096⟩,⟨Z1962,Z6114,Z1962,Z1962⟩,⟨Z2772,Z7243,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z233 65),(R Z4232 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1242,(R Z5483 u103 103),Z1242,Z1242⟩,⟨Z2176,Z6582,Z2176,Z2176⟩,⟨(R u60 Z2959 60),Z7515,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z495,Z4519,Z495,Z495⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5621,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2326 109),Z6889,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z5068 u79 79),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R Z1736 u36 36),Z5798,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2526 49),Z7066,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1142 u94 94),(R (R Z5277 u79 79) u103 103),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1995,Z6186,Z1995,Z1995⟩,⟨Z2791,Z7312,Z2791,Z2791⟩⟩,⟨⟨(R Z295 u72 72),(R Z4338 u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1327,Z5517,Z1327,Z1327⟩,⟨Z2211,Z6720,Z2211,Z2211⟩,⟨Z2999,Z7542,Z2999,Z2999⟩⟩,⟨⟨Z531,(R Z4591 u103 103),Z531,Z531⟩,⟨(R u93 Z1490 93),Z5656,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),Z6921,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3339⟩,⟨⟨(R u84 Z924 84),Z5113,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1817 u103 103),Z5838,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2574,Z7110,Z2574,Z2574⟩,Z3616⟩⟩,⟨⟨⟨Z87,Z4148,Z87,Z87⟩,⟨Z1178,(R Z5299 u79 79),Z1178,Z1178⟩,⟨(R u8 Z2046 8),Z6402,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u64 Z2851 64),Z7345,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z4391 u103 103),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R Z1358 u94 94),Z5553,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u12 Z2246 12),Z6753,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u60 Z3060 60),Z7649,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4636 u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1553,Z5691,Z1553,Z1553⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6987,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3456⟩,⟨⟨(R u84 Z1020 84),Z5163,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u100 Z1860 100),Z5966,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2615 113),Z7138,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4199 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u8 Z1204 8),Z5445,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2133,Z6478,Z2133,Z2133⟩,⟨Z2882,Z7492,Z2882,Z2882⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4464,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1396,Z5579,Z1396,Z1396⟩,⟨(R u45 Z2302 45),Z6826,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 Z3169 64),Z7803,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4694,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u80 Z1638 80),(R Z5728 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2509 113),Z7041,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3527⟩,⟨⟨(R u84 Z1036 84),(R Z5218 u79 79),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1924,Z6038,Z1924,Z1924⟩,⟨(R u113 Z2726 113),Z7180,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,(R (R Z5250 u79 79) u103 103),Z1114,Z1114⟩,⟨Z1968,Z6122,Z1968,Z1968⟩,⟨Z2776,Z7265,Z2776,Z2776⟩⟩,⟨⟨(R u8 Z258 8),(R Z4239 u79 79),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u29 Z1255 29),Z5489,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2183,Z6610,Z2183,Z2183⟩,⟨Z2979,Z7519,Z2979,Z2979⟩⟩,⟨⟨Z505,(R Z4524 u103 103),Z505,Z505⟩,⟨(R u84 Z1444 84),(R Z5630 u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2331 45),Z6894,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5091,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 Z1751 100),Z5807,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2531 49),Z7085,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1147 u94 94),(R Z5281 u79 79),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2000,Z6214,Z2000,Z2000⟩,⟨Z2820,Z7318,Z2820,Z2820⟩⟩,⟨⟨(R Z299 u72 72),Z4351,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1333,(R Z5524 u103 103),Z1333,Z1333⟩,⟨Z2215,Z6728,Z2215,Z2215⟩,⟨Z3041,Z7547,Z3041,Z3041⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4602,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1496 93),Z5661,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2363 109),Z6951,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3394⟩,⟨⟨(R Z960 u20 20),Z5125,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u100 Z1848 100),Z5845,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2578 49),Z7114,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4159 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1187,(R Z5308 u79 79),Z1187,Z1187⟩,⟨Z2070,Z6426,Z2070,Z2070⟩,⟨(R u64 Z2855 64),Z7355,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u8 Z356 8),Z4404,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1368,(R Z5559 u103 103),Z1368,Z1368⟩,⟨(R u60 Z2254 60),Z6767,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7662,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4651,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1564 29),Z5698,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2457 u16 16),Z7009,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3463⟩,⟨⟨(R u84 Z1024 84),Z5174,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u100 Z1864 100),Z5986,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R Z2651 u20 20) u36 36),Z7148,(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4208 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u8 Z1215 8),Z5452,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2151,Z6499,Z2151,Z2151⟩,⟨(R Z2891 u128 128),Z7498,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4487,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,Z5594,Z1407,Z1407⟩,⟨(R u45 Z2308 45),Z6840,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R (R Z3207 u94 94) u125 125) u128 128),Z7821,(R (R (R Z3207 u94 94) u125 125) u128 128),(R (R (R Z3207 u94 94) u125 125) u128 128)⟩⟩,⟨⟨(R u80 Z708 80),Z4703,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5736,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),Z7047,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3536⟩,⟨⟨(R u84 Z1040 84),(R Z5226 u79 79),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1936,Z6058,Z1936,Z1936⟩,⟨Z2749,Z7203,Z2749,Z2749⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1120,(R Z5256 u79 79),Z1120,Z1120⟩,⟨Z1973,Z6134,Z1973,Z1973⟩,⟨Z2780,Z7275,Z2780,Z2780⟩⟩,⟨⟨Z267,(R Z4248 u79 79),Z267,Z267⟩,⟨(R u93 Z1287 93),Z5495,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2187,Z6654,Z2187,Z2187⟩,⟨Z2991,Z7524,Z2991,Z2991⟩⟩,⟨⟨(R Z509 u76 76),Z4535,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1469 29),Z5638,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2335 45),Z6901,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u64 (R Z3288 u63 63) 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5096,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1763,(R Z5819 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2551 113),Z7089,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4124 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1154,(R (R Z5287 u79 79) u103 103),Z1154,Z1154⟩,⟨Z2032,Z6270,Z2032,Z2032⟩,⟨(R Z2836 u103 103),Z7328,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u8 Z309 8),Z4356,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1343,Z5530,Z1343,Z1343⟩,⟨Z2225,Z6740,Z2225,Z2225⟩,⟨Z3045,Z7575,Z3045,Z3045⟩⟩,⟨⟨(R Z564 u79 79),Z4608,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1503 29),Z5675,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2383 45),Z6975,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3433⟩,⟨⟨(R u84 Z970 84),(R Z5140 u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u100 Z1852 100),Z5858,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2589 49),Z7119,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4171,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1195,Z5426,Z1195,Z1195⟩,⟨(R u45 Z2084 45),Z6450,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2860 64),Z7374,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u8 Z363 8),Z4414,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1383,(R Z5564 u103 103),Z1383,Z1383⟩,⟨(R u100 Z2270 100),Z6774,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u60 Z3068 60),Z7674,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z618,Z4660,Z618,Z618⟩,⟨(R u93 Z1581 93),Z5718,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2476 80),Z7016,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3488⟩,⟨⟨(R u84 Z1028 84),Z5188,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u100 Z1868 100),Z6002,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u84 Z2667 84),Z7154,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3708⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R Z4219 u79 79),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u84 Z1228 84),Z5458,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2158,Z6538,Z2158,Z2158⟩,⟨(R u113 Z2927 113),Z7503,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z455,Z4496,Z455,Z455⟩,⟨Z1413,Z5601,Z1413,Z1413⟩,⟨(R u109 Z2314 109),Z6859,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z745 u16 16),Z4716,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5745,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),Z7055,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3543⟩,⟨⟨(R u93 Z1070 93),(R Z5230 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1945,Z6074,Z1945,Z1945⟩,⟨Z2760,Z7209,Z2760,Z2760⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1088 93),(R Z5238 u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1956,Z6106,Z1956,Z1956⟩,⟨Z2769,Z7235,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z226 65),(R Z4226 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1236,Z5476,Z1236,Z1236⟩,⟨Z2165,Z6570,Z2165,Z2165⟩,⟨(R Z2942 u125 125),Z7512,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z478,Z4507,Z478,Z478⟩,⟨(R u60 Z1420 60),Z5618,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2321 109),Z6885,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u80 Z819 80),(R (R Z5065 u79 79) u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1729,(R Z5792 u103 103),Z1729,Z1729⟩,⟨(R u49 Z2523 49),Z7062,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1134,(R Z5263 u79 79),Z1134,Z1134⟩,⟨Z1984,Z6154,Z1984,Z1984⟩,⟨Z2785,Z7309,Z2785,Z2785⟩⟩,⟨⟨Z292,Z4328,Z292,Z292⟩,⟨Z1307,Z5510,Z1307,Z1307⟩,⟨Z2198,Z6714,Z2198,Z2198⟩,⟨(R Z2996 u124 124),Z7539,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u12 Z518 12),Z4546,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1477 29),Z5648,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2356 109),Z6910,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3333⟩,⟨⟨(R u84 Z920 84),Z5106,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1791,(R Z5828 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2556 113),Z7099,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4143,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1172,(R Z5294 u79 79),Z1172,Z1172⟩,⟨(R u8 Z2040 8),Z6366,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2847,Z7340,Z2847,Z2847⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4379,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R Z1354 u94 94),Z5538,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2241,Z6746,Z2241,Z2241⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7636,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4631 u103 103),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1508 29),(R Z5683 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2397 45),Z6984,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3452⟩,⟨⟨(R u84 Z1017 84),Z5159,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u100 Z1857 100),Z5954,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2612 113),Z7125,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4184,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1200,Z5439,Z1200,Z1200⟩,⟨(R u109 Z2121 109),Z6466,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2872,Z7489,Z2872,Z2872⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4452,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1393,Z5573,Z1393,Z1393⟩,⟨(R u45 Z2298 45),Z6823,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3076 60),Z7707,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4679,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1606,(R Z5725 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2506 113),Z7028,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3500⟩,⟨⟨(R u84 Z1033 84),(R Z5215 u79 79),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u109 Z1906 109),Z6022,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),Z7161,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1107,(R Z5245 u79 79),Z1107,Z1107⟩,⟨Z1963,Z6115,Z1963,Z1963⟩,⟨Z2773,Z7245,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z239 65),(R Z4235 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1245 84),(R Z5484 u103 103),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2177,Z6586,Z2177,Z2177⟩,⟨(R u60 Z2962 60),Z7516,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z502,Z4520,Z502,Z502⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5623,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6890,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(R u64 Z3278 64)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z5069 u79 79),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1737,Z5800,Z1737,Z1737⟩,⟨(R u49 Z2528 49),Z7082,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1143 u94 94),(R Z5278 u79 79),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1996,Z6187,Z1996,Z1996⟩,⟨Z2797,Z7313,Z2797,Z2797⟩⟩,⟨⟨(R Z296 u72 72),(R Z4340 u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1328,Z5519,Z1328,Z1328⟩,⟨Z2212,Z6723,Z2212,Z2212⟩,⟨(R u60 Z3009 60),Z7543,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z554,(R Z4592 u103 103),Z554,Z554⟩,⟨(R u93 Z1491 93),Z5657,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),Z6924,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3341⟩,⟨⟨Z934,Z5118,Z934,Z934⟩,⟨(R u100 Z1845 100),Z5839,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2575,Z7111,Z2575,Z2575⟩,Z3617⟩⟩,⟨⟨⟨Z88,Z4154,Z88,Z88⟩,⟨Z1181,(R Z5301 u79 79),Z1181,Z1181⟩,⟨(R u8 Z2050 8),Z6410,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2852,Z7346,Z2852,Z2852⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z4392 u103 103),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R Z1359 u94 94),Z5554,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u60 Z2248 60),Z6756,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3061 60),Z7657,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4642 u103 103),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1554 29),Z5693,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6989,Z2435,Z2435⟩,Z3458⟩,⟨⟨(R u84 Z1021 84),(R Z5166 u103 103),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u100 Z1861 100),Z5974,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u113 Z2616 113),Z7145,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4200 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1205,Z5448,Z1205,Z1205⟩,⟨Z2136,Z6482,Z2136,Z2136⟩,⟨(R Z2887 u128 128),Z7493,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4470,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1401,Z5582,Z1401,Z1401⟩,⟨(R u45 Z2303 45),Z6831,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3183,Z7804,Z3183,Z3183⟩⟩,⟨⟨(R Z694 u16 16),Z4695,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u80 Z1640 80),(R Z5730 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2510 113),Z7042,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3528⟩,⟨⟨(R u84 Z1037 84),(R Z5220 u79 79),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1925,Z6046,Z1925,Z1925⟩,⟨(R Z2731 u125 125),Z7181,(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3811,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1116,(R Z5251 u79 79),Z1116,Z1116⟩,⟨Z1969,Z6126,Z1969,Z1969⟩,⟨Z2777,Z7266,Z2777,Z2777⟩⟩,⟨⟨(R u8 Z261 8),(R Z4240 u79 79),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1278,Z5490,Z1278,Z1278⟩,⟨Z2184,Z6614,Z2184,Z2184⟩,⟨Z2982,Z7520,Z2982,Z2982⟩⟩,⟨⟨(R Z506 u76 76),Z4527,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u84 Z1450 84),Z5633,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2332 45),Z6895,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5093,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1752 100),Z5809,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2532 49),Z7086,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,(R Z5283 u79 79),Z1148,Z1148⟩,⟨Z2001,Z6222,Z2001,Z2001⟩,⟨(R u127 Z2822 127),Z7320,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z300,Z4352,Z300,Z300⟩,⟨Z1335,Z5526,Z1335,Z1335⟩,⟨Z2218,Z6731,Z2218,Z2218⟩,⟨(R u127 Z3042 127),Z7555,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4603,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),(R Z5672 u103 103),(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u109 Z2364 109),Z6952,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3395⟩,⟨⟨(R u84 Z967 84),Z5129,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u100 Z1849 100),Z5848,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2579 49),Z7115,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4160 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1190,Z5422,Z1190,Z1190⟩,⟨(R u100 Z2073 100),Z6430,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u64 Z2857 64),Z7363,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u8 Z357 8),Z4406,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1369,(R Z5560 u103 103),Z1369,Z1369⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6768,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7663,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4655,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1565 29),Z5700,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2468 80),Z7010,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3464⟩,⟨⟨(R u84 Z1025 84),Z5176,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u100 Z1865 100),Z5990,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u84 Z2661 84),Z7149,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4210 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u8 Z1217 8),Z5455,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2154,Z6506,Z2154,Z2154⟩,⟨(R Z2892 u128 128),Z7499,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z4491,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1408,Z5596,Z1408,Z1408⟩,⟨(R u45 Z2309 45),Z6856,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨(R u80 Z712 80),Z4704,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5739,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),Z7050,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3538⟩,⟨⟨(R u84 Z1041 84),(R (R Z5227 u79 79) u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1937,Z6062,Z1937,Z1937⟩,⟨Z2750,Z7204,Z2750,Z2750⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1124,(R Z5259 u79 79),Z1124,Z1124⟩,⟨Z1974,Z6138,Z1974,Z1974⟩,⟨Z2781,Z7280,Z2781,Z2781⟩⟩,⟨⟨Z281,Z4314,Z281,Z281⟩,⟨(R u93 Z1292 93),Z5497,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2188,Z6674,Z2188,Z2188⟩,⟨Z2992,Z7525,Z2992,Z2992⟩⟩,⟨⟨Z510,Z4536,Z510,Z510⟩,⟨(R u29 Z1470 29),Z5639,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2336 45),Z6905,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3319⟩,⟨⟨Z883,Z5097,Z883,Z883⟩,⟨Z1765,(R Z5821 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z7091,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4130,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1155,(R (R Z5288 u79 79) u103 103),Z1155,Z1155⟩,⟨Z2033,Z6274,Z2033,Z2033⟩,⟨Z2840,Z7335,Z2840,Z2840⟩⟩,⟨⟨(R u8 Z310 8),Z4362,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1347,Z5533,Z1347,Z1347⟩,⟨Z2235,Z6741,Z2235,Z2235⟩,⟨(R Z3049 u124 124),Z7578,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4615,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1504 29),Z5676,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2384 45),Z6976,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3434⟩,⟨⟨(R u84 Z971 84),Z5144,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u100 Z1853 100),Z5864,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2591 49),Z7120,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4172,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1196,Z5427,Z1196,Z1196⟩,⟨(R u45 Z2089 45),Z6451,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2863,Z7377,Z2863,Z2863⟩⟩,⟨⟨(R u8 Z365 8),Z4415,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1384,Z5567,Z1384,Z1384⟩,⟨(R u100 Z2273 100),Z6798,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7675,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4667,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5719,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u80 Z2479 80),Z7017,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3489⟩,⟨⟨(R u84 Z1029 84),(R Z5208 u79 79),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u100 Z1869 100),Z6006,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u100 (R u84 Z2670 84) 100),Z7155,(R u100 (R u84 Z2670 84) 100),(R u100 (R u84 Z2670 84) 100)⟩,Z3710⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),(R Z4220 u79 79),(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨Z1229,Z5460,Z1229,Z1229⟩,⟨Z2159,Z6542,Z2159,Z2159⟩,⟨(R u113 Z2928 113),Z7504,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z459,Z4498,Z459,Z459⟩,⟨Z1414,Z5603,Z1414,Z1414⟩,⟨(R u109 Z2315 109),Z6860,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R Z746 u16 16),(R Z5058 u79 79),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5748,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),Z7056,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3545⟩,⟨⟨(R u93 Z1076 93),(R Z5231 u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1946,Z6078,Z1946,Z1946⟩,⟨Z2762,Z7227,Z2762,Z2762⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1091,(R Z5240 u79 79),Z1091,Z1091⟩,⟨Z1957,Z6107,Z1957,Z1957⟩,⟨Z2770,Z7240,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z227 65),(R Z4227 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1238 84),Z5477,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2172,Z6578,Z2172,Z2172⟩,⟨Z2946,Z7513,Z2946,Z2946⟩⟩,⟨⟨Z491,Z4508,Z491,Z491⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5619,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2322 109),Z6887,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z5066 u79 79),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R Z1733 u36 36),(R Z5794 u103 103),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2524 49),Z7064,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1137,(R Z5264 u79 79),Z1137,Z1137⟩,⟨Z1989,Z6179,Z1989,Z1989⟩,⟨Z2786,Z7310,Z2786,Z2786⟩⟩,⟨⟨Z293,Z4334,Z293,Z293⟩,⟨Z1321,Z5512,Z1321,Z1321⟩,⟨Z2209,Z6715,Z2209,Z2209⟩,⟨Z2997,Z7540,Z2997,Z2997⟩⟩,⟨⟨(R u12 Z519 12),Z4547,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1483 29),Z5654,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2357 109),Z6912,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3335⟩,⟨⟨(R u84 Z921 84),Z5109,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u100 Z1799 100),(R Z5830 u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2557 113),Z7100,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4146,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1174,(R Z5296 u79 79),Z1174,Z1174⟩,⟨Z2044,Z6370,Z2044,Z2044⟩,⟨(R u64 Z2848 64),Z7341,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4380,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R Z1355 u94 94),Z5540,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2242,Z6748,Z2242,Z2242⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7640,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4632 u103 103),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1509 29),(R Z5685 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2409 109),Z6985,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3454⟩,⟨⟨(R u84 Z1018 84),Z5160,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u100 Z1858 100),Z5958,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2613 113),Z7126,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4194 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1201,Z5441,Z1201,Z1201⟩,⟨(R u109 Z2122 109),Z6470,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2878,Z7490,Z2878,Z2878⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4455,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1394,Z5575,Z1394,Z1394⟩,⟨(R u45 Z2299 45),Z6824,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7748,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z671,Z4680,Z671,Z671⟩,⟨(R u64 Z1624 64),(R Z5726 u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2507 113),Z7037,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3505⟩,⟨⟨(R u84 Z1034 84),(R Z5216 u79 79),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u109 Z1917 109),Z6030,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2719 113),Z7176,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3795,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1108,(R Z5247 u79 79),Z1108,Z1108⟩,⟨Z1966,Z6118,Z1966,Z1966⟩,⟨Z2774,Z7254,Z2774,Z2774⟩⟩,⟨⟨Z244,(R Z4236 u79 79),Z244,Z244⟩,⟨(R Z1251 u72 72),(R Z5486 u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2178,Z6602,Z2178,Z2178⟩,⟨Z2965,Z7517,Z2965,Z2965⟩⟩,⟨⟨Z503,(R Z4522 u103 103),Z503,Z503⟩,⟨Z1440,(R Z5627 u103 103),Z1440,Z1440⟩,⟨Z2329,Z6891,Z2329,Z2329⟩,(R u64 Z3279 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5071 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1749 100),Z5803,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2529 49),Z7083,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1145 u94 94),(R Z5279 u79 79),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1998,Z6194,Z1998,Z1998⟩,⟨(R u127 Z2815 127),Z7314,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z297 u72 72),Z4347,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1329,Z5521,Z1329,Z1329⟩,⟨Z2213,Z6724,Z2213,Z2213⟩,⟨(R u127 Z3037 127),Z7544,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z558,Z4595,Z558,Z558⟩,⟨(R u93 Z1493 93),Z5658,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),Z6925,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3392⟩,⟨⟨Z936,Z5120,Z936,Z936⟩,⟨(R u100 Z1846 100),Z5841,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2576 49),Z7112,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4155,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1184,(R Z5303 u79 79),Z1184,Z1184⟩,⟨(R u100 Z2067 100),Z6414,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2853,Z7348,Z2853,Z2853⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4394,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1360,Z5555,Z1360,Z1360⟩,⟨(R u12 Z2249 12),Z6757,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 Z3062 60),Z7660,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4643 u103 103),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1555 29),Z5694,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u64 Z2449 64),Z6993,(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3460⟩,⟨⟨(R u84 Z1022 84),(R Z5168 u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u100 Z1862 100),Z5978,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2617 113),Z7146,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4206 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1209 8),Z5449,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2138,Z6486,Z2138,Z2138⟩,⟨(R Z2888 u128 128),Z7494,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z406,(R Z4482 u103 103),Z406,Z406⟩,⟨Z1404,Z5587,Z1404,Z1404⟩,⟨(R u45 Z2306 45),Z6832,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7818,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4696,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u80 Z1649 80),Z5732,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2511 113),Z7045,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3531⟩,⟨⟨(R u84 Z1038 84),(R Z5223 u79 79),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1928,Z6050,Z1928,Z1928⟩,⟨Z2734,Z7183,Z2734,Z2734⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1117,(R Z5253 u79 79),Z1117,Z1117⟩,⟨Z1971,Z6127,Z1971,Z1971⟩,⟨Z2778,Z7269,Z2778,Z2778⟩⟩,⟨⟨(R u8 Z262 8),(R Z4246 u79 79),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1281 93),Z5492,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2185,Z6630,Z2185,Z2185⟩,⟨Z2989,Z7522,Z2989,Z2989⟩⟩,⟨⟨(R Z507 u76 76),Z4531,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5634,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2333 45),Z6897,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5094 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,Z5812,Z1755,Z1755⟩,⟨(R u113 Z2549 113),Z7087,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3888,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1149,(R (R Z5285 u79 79) u103 103),Z1149,Z1149⟩,⟨Z2003,Z6246,Z2003,Z2003⟩,⟨(R u127 Z2828 127),Z7323,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u8 Z303 8),Z4354,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1336,Z5527,Z1336,Z1336⟩,⟨Z2223,Z6736,Z2223,Z2223⟩,⟨(R u127 Z3043 127),Z7567,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4604,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1501 29),Z5673,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2365 109),Z6971,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3399⟩,⟨⟨(R u84 Z968 84),Z5134,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u100 Z1850 100),Z5853,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2587 49),Z7116,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4163,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1191,Z5424,Z1191,Z1191⟩,⟨(R (R Z2080 u72 72) u103 103),Z6434,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u64 Z2858 64),Z7370,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u8 Z359 8),Z4407,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1380,(R Z5561 u103 103),Z1380,Z1380⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6771,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3066 60),Z7664,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4656,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1567 29),Z5703,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2470 80),Z7011,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3465⟩,⟨⟨(R u84 Z1026 84),Z5179,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u100 Z1866 100),Z5994,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u100 (R u84 Z2664 84) 100),Z7150,(R u100 (R u84 Z2664 84) 100),(R u100 (R u84 Z2664 84) 100)⟩,Z3688⟩⟩,⟨⟨⟨Z139,(R Z4211 u79 79),Z139,Z139⟩,⟨(R u8 Z1221 8),(R Z5456 u103 103),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2156,Z6514,Z2156,Z2156⟩,⟨Z2893,Z7501,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z446 65),Z4492,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,Z5599,Z1409,Z1409⟩,⟨(R u45 Z2312 45),Z6857,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3209 u94 94) u125 125)⟩,⟨⟨Z715,Z4714,Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5741,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z7051,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3540⟩,⟨⟨Z1042,(R Z5228 u79 79),Z1042,Z1042⟩,⟨Z1940,Z6066,Z1940,Z1940⟩,⟨Z2754,Z7206,Z2754,Z2754⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,(R (R Z5260 u79 79) u103 103),Z1125,Z1125⟩,⟨Z1975,Z6142,Z1975,Z1975⟩,⟨Z2782,Z7284,Z2782,Z2782⟩⟩,⟨⟨Z282,Z4316,Z282,Z282⟩,⟨(R u93 Z1293 93),Z5499,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,Z6678,Z2189,Z2189⟩,⟨(R Z2993 u124 124),Z7531,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z511 u76 76),Z4538,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1473 29),Z5641,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2337 45),Z6906,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3320⟩,⟨⟨Z901,Z5098,Z901,Z901⟩,⟨Z1783,(R Z5823 u103 103),Z1783,Z1783⟩,⟨(R u113 Z2553 113),Z7092,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4132,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1158,(R (R Z5290 u79 79) u103 103),Z1158,Z1158⟩,⟨(R u8 Z2034 8),Z6282,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u64 Z2842 64),Z7336,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z314,Z4364,Z314,Z314⟩,⟨Z1348,(R Z5534 u103 103),Z1348,Z1348⟩,⟨Z2236,Z6742,Z2236,Z2236⟩,⟨(R u64 (R u60 Z3053 60) 64),Z7633,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R u12 Z568 12),Z4616,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1505 29),Z5678,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),Z6977,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3437⟩,⟨⟨Z979,Z5146,Z979,Z979⟩,⟨(R u100 Z1854 100),Z5883,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2602 113),Z7121,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4175,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1197,Z5429,Z1197,Z1197⟩,⟨(R u109 Z2110 109),Z6454,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2867,Z7379,Z2867,Z2867⟩⟩,⟨⟨(R u8 Z366 8),Z4416,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1385,Z5568,Z1385,Z1385⟩,⟨(R u100 Z2279 100),Z6818,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7689,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4668,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1590 93),Z5720,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2482 u128 128),Z7019,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3495⟩,⟨⟨(R u84 Z1030 84),(R Z5210 u79 79),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u100 Z1870 100),Z6010,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u100 (R u84 Z2673 84) 100),Z7156,(R u100 (R u84 Z2673 84) 100),(R u100 (R u84 Z2673 84) 100)⟩,Z3713⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4222 u79 79) u103 103),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1231,(R Z5473 u103 103),Z1231,Z1231⟩,⟨Z2160,Z6546,Z2160,Z2160⟩,⟨(R u113 Z2933 113),Z7505,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z471 12),Z4499,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1416 12),Z5604,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2317 109),Z6863,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R Z747 u16 16),(R Z5059 u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5789 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),Z7057,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3547⟩,⟨⟨(R u93 Z1077 93),(R Z5233 u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,Z6082,Z1948,Z1948⟩,⟨Z2763,Z7230,Z2763,Z2763⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,(R Z5242 u79 79),Z1095,Z1095⟩,⟨Z1960,Z6113,Z1960,Z1960⟩,⟨Z2771,Z7241,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z232 65),(R Z4231 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1240 84),Z5479,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2174,Z6579,Z2174,Z2174⟩,⟨(R u60 Z2958 60),Z7514,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z492,Z4518,Z492,Z492⟩,⟨(R u12 Z1425 12),Z5620,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2324 109),Z6888,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z5067 u79 79),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R Z1735 u36 36),Z5797,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2525 49),Z7065,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1140,(R Z5266 u79 79),Z1140,Z1140⟩,⟨Z1994,Z6182,Z1994,Z1994⟩,⟨Z2787,Z7311,Z2787,Z2787⟩⟩,⟨⟨(R Z294 u72 72),Z4336,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1322,Z5516,Z1322,Z1322⟩,⟨Z2210,Z6719,Z2210,Z2210⟩,⟨(R Z2998 u124 124),Z7541,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u12 Z522 12),Z4548,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1489 93),(R Z5655 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),Z6920,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3337⟩,⟨⟨(R u84 Z922 84),Z5111,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u100 Z1800 100),(R Z5833 u103 103),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2558 113),Z7107,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4147,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1177,(R Z5298 u79 79),Z1177,Z1177⟩,⟨(R u8 Z2045 8),Z6382,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u64 Z2849 64),Z7343,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4388,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1356 u94 94),Z5552,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u60 Z2245 60),Z6752,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7644,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4635 u103 103),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1510 29),Z5689,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6986,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3455⟩,⟨⟨(R u84 Z1019 84),Z5161,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u100 Z1859 100),Z5962,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2614 113),Z7131,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4196 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1203,Z5443,Z1203,Z1203⟩,⟨(R u109 Z2128 109),Z6474,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2879,Z7491,Z2879,Z2879⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4456,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1395,Z5577,Z1395,Z1395⟩,⟨(R u45 Z2300 45),Z6825,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3158,Z7800,Z3158,Z3158⟩⟩,⟨⟨(R Z692 u16 16),Z4687,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1627 u16 16),(R Z5727 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2508 113),Z7039,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3506⟩,⟨⟨(R u84 Z1035 84),(R Z5217 u79 79),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1920 u103 103),Z6034,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2720 113),Z7177,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1111,(R Z5249 u79 79),Z1111,Z1111⟩,⟨Z1967,Z6121,Z1967,Z1967⟩,⟨Z2775,Z7262,Z2775,Z2775⟩⟩,⟨⟨Z247,(R Z4238 u79 79),Z247,Z247⟩,⟨Z1254,Z5488,Z1254,Z1254⟩,⟨Z2182,Z6606,Z2182,Z2182⟩,⟨Z2978,Z7518,Z2978,Z2978⟩⟩,⟨⟨Z504,(R Z4523 u103 103),Z504,Z504⟩,⟨(R u84 Z1441 84),(R Z5628 u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2330 45),Z6893,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5088,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1750 100),Z5805,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2530 49),Z7084,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1146 u94 94),(R Z5280 u79 79),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1999,Z6202,Z1999,Z1999⟩,⟨(R u127 Z2818 127),Z7317,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z298,Z4350,Z298,Z298⟩,⟨Z1330,Z5523,Z1330,Z1330⟩,⟨Z2214,Z6726,Z2214,Z2214⟩,⟨(R u127 Z3038 127),Z7546,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4599,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1494 93),Z5659,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2362 109),Z6927,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3393⟩,⟨⟨(R Z959 u20 20),Z5123,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u100 Z1847 100),Z5843,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2577 49),Z7113,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4156,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1186,(R Z5305 u79 79),Z1186,Z1186⟩,⟨(R u100 Z2068 100),Z6418,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u64 Z2854 64),Z7350,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u8 Z354 8),Z4403,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1362,Z5557,Z1362,Z1362⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6759,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7661,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4644 u103 103),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1556 29),Z5696,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u64 Z2452 64),Z7001,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3462⟩,⟨⟨(R u84 Z1023 84),(R Z5170 u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u100 Z1863 100),Z5982,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2628,Z7147,Z2628,Z2628⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4207 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u8 Z1211 8),Z5450,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2145,Z6494,Z2145,Z2145⟩,⟨(R Z2890 u128 128),Z7495,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4483 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,Z5593,Z1406,Z1406⟩,⟨(R u45 Z2307 45),Z6834,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R (R Z3206 u94 94) u125 125) u128 128),Z7820,(R (R (R Z3206 u94 94) u125 125) u128 128),(R (R (R Z3206 u94 94) u125 125) u128 128)⟩⟩,⟨⟨Z696,Z4702,Z696,Z696⟩,⟨(R (R Z1654 u94 94) u128 128),Z5734,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u113 Z2512 113),Z7046,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3533⟩,⟨⟨(R u84 Z1039 84),(R Z5224 u79 79),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1931,Z6054,Z1931,Z1931⟩,⟨Z2748,Z7202,Z2748,Z2748⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1119,(R Z5254 u79 79),Z1119,Z1119⟩,⟨Z1972,Z6130,Z1972,Z1972⟩,⟨Z2779,Z7272,Z2779,Z2779⟩⟩,⟨⟨(R u8 Z263 8),(R Z4247 u79 79),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1286 93),Z5494,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2186,Z6634,Z2186,Z2186⟩,⟨Z2990,Z7523,Z2990,Z2990⟩⟩,⟨⟨(R Z508 u76 76),Z4534,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1468 29),Z5636,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),Z6898,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u64 Z3284 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5095,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,(R Z5818 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z7088,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4123 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1151,(R (R Z5286 u79 79) u103 103),Z1151,Z1151⟩,⟨Z2030,Z6254,Z2030,Z2030⟩,⟨(R u127 Z2831 127),Z7325,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u8 Z308 8),Z4355,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1337,Z5528,Z1337,Z1337⟩,⟨Z2224,Z6737,Z2224,Z2224⟩,⟨(R u127 Z3044 127),Z7570,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4607,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1502 29),Z5674,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,Z6974,Z2382,Z2382⟩,Z3432⟩,⟨⟨(R u84 Z969 84),Z5136,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u100 Z1851 100),Z5855,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2588 49),Z7118,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4167,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1193,Z5425,Z1193,Z1193⟩,⟨Z2083,Z6449,Z2083,Z2083⟩,⟨Z2859,Z7371,Z2859,Z2859⟩⟩,⟨⟨(R u8 Z360 8),Z4408,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1381,(R Z5562 u103 103),Z1381,Z1381⟩,⟨Z2269,Z6772,Z2269,Z2269⟩,⟨(R u60 Z3067 60),Z7670,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4659,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1580 93),(R Z5717 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2474 80),Z7013,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3467⟩,⟨⟨(R u84 Z1027 84),Z5181,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u100 Z1867 100),Z5998,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 Z2666 100),Z7152,(R u100 Z2666 100),(R u100 Z2666 100)⟩,Z3707⟩⟩,⟨⟨⟨Z141,(R Z4212 u79 79),Z141,Z141⟩,⟨(R Z1223 u20 20),Z5457,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2157,Z6534,Z2157,Z2157⟩,⟨(R u113 Z2921 113),Z7502,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4495,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,(R Z5600 u103 103),Z1412,Z1412⟩,⟨(R u109 Z2313 109),Z6858,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z722 u94 94),Z4715,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5743,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),Z7054,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3542⟩,⟨⟨(R u29 Z1044 29),(R Z5229 u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,Z6070,Z1943,Z1943⟩,⟨Z2758,Z7207,Z2758,Z2758⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1131,(R Z5261 u79 79),Z1131,Z1131⟩,⟨Z1976,Z6146,Z1976,Z1976⟩,⟨Z2783,Z7307,Z2783,Z2783⟩⟩,⟨⟨Z290,Z4322,Z290,Z290⟩,⟨(R u93 Z1299 93),Z5501,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2191,Z6682,Z2191,Z2191⟩,⟨(R Z2994 u124 124),Z7532,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z512,Z4539,Z512,Z512⟩,⟨(R u29 Z1474 29),Z5643,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2338 45),Z6907,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3325⟩,⟨⟨(R Z906 u20 20),Z5100,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1788 u36 36),(R Z5824 u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2554 113),Z7093,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4135,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,(R Z5292 u79 79),Z1167,Z1167⟩,⟨Z2038,Z6354,Z2038,Z2038⟩,⟨(R u64 Z2845 64),Z7337,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z317,Z4376,Z317,Z317⟩,⟨Z1349,Z5535,Z1349,Z1349⟩,⟨Z2237,Z6743,Z2237,Z2237⟩,⟨(R u60 Z3055 60),Z7634,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4623 u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1506 29),(R Z5681 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2393 45),Z6979,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3439⟩,⟨⟨Z988,(R Z5157 u103 103),Z988,Z988⟩,⟨(R u100 Z1855 100),Z5907,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2603 113),Z7122,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4176,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1198,Z5434,Z1198,Z1198⟩,⟨(R u109 Z2115 109),Z6458,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2869,Z7383,Z2869,Z2869⟩⟩,⟨⟨(R u8 Z369 8),(R Z4439 u103 103),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1388,Z5570,Z1388,Z1388⟩,⟨(R (R Z2291 u76 76) u124 124),Z6821,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7692,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4675,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5721,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2491 49),Z7022,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3496⟩,⟨⟨(R u84 Z1031 84),(R Z5211 u79 79),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 Z1873 45),Z6014,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2708 113),Z7159,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4223 u79 79) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1232 84),Z5474,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2161,Z6550,Z2161,Z2161⟩,⟨(R u113 Z2934 113),Z7506,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z472 12),Z4500,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u60 Z1417 60),Z5606,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2318 109),Z6864,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R Z748 u16 16),(R Z5060 u79 79),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5790 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z7060,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3560⟩,⟨⟨(R u93 Z1082 93),(R Z5235 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1949,Z6102,Z1949,Z1949⟩,⟨Z2764,Z7231,Z2764,Z2764⟩,Z3761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28028 ok28028)
