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
private def s38656 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1720444884563640414) (lf 1130534361642156102) (lf 57349)) (node (lf 6778429477) (lf 774706001822973982) (lf 7231952429390097743908) (lf 6778429477)) (node (lf 499765) (lf 8264852999531353325596) (lf 499765) (lf 499765)) (node (lf 1728715) (lf 8855401031261475225664) (lf 1728715) (lf 1728715))) (node (node (lf 11476787339) (lf 3457325) (lf 6789149491433807593480) (lf 11476787339)) (node (lf 103915728511117) (lf 819754099167117364) (lf 8707908129171172032550) (lf 103915728511117)) (node (lf 12027736550504451858498) (lf 8855211861385427648542) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990819) (lf 1130534357481406472) (lf 1990819) (lf 1990819))) (node (node (lf 86321931657363) (lf 3391835) (lf 7674674273965792755724) (lf 86321931657363)) (node (lf 131954281685166) (lf 116553870311491) (lf 9002902928456405270596) (lf 131954281685166)) (node (lf 59928551661581) (lf 810742496027377708) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194605) (lf 936833944576983060) (lf 7584194605) (lf 7584194605))) (node (node (lf 48932092846089) (lf 878288798956634136) (lf 7305793440084505690132) (lf 48932092846089)) (node (lf 105015642742935) (lf 774702703892070424) (lf 105015642742935) (lf 105015642742935)) (node (lf 134705007206597) (lf 9371954891426951331886) (lf 134705007206597) (lf 134705007206597)) (node (lf 16174948529) (lf 1062940781927301158) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 1597587) (lf 139654084690112) (lf 129752774836312) (lf 1597587)) (node (lf 8486322024707295297670) (lf 954849988058832926) (lf 9076689887159191650340) (lf 8486322024707295297670)) (node (lf 4228309023) (lf 7895990175650529263644) (lf 4228309023) (lf 4228309023)) (node (lf 761885) (lf 1080980466318344268) (lf 761885) (lf 761885))) (node (node (lf 2080497671) (lf 3359035) (lf 7231952413996934955016) (lf 2080497671)) (node (lf 61026049810471) (lf 864791194952532022) (lf 882802289893998640) (lf 61026049810471)) (node (lf 40136939708425) (lf 7822230222052832739358) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 882790748511567884) (lf 15638241445) (lf 15638241445))) (node (node (lf 47830836387863) (lf 3211625) (lf 6789068429939049660430) (lf 47830836387863)) (node (lf 31339638464533) (lf 1008922875703066708) (lf 8560226107782356140102) (lf 31339638464533)) (node (lf 13624729743) (lf 7822320301741961707564) (lf 13624729743) (lf 13624729743)) (node (lf 13503521126143666995246) (lf 1130511268676403222) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1286173) (lf 954846689523949592) (lf 7305658333195195957270) (lf 1286173)) (node (lf 4362543157) (lf 7084360455804573614104) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215151174) (lf 8855337974269622157364) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662517) (lf 1044931880975925296) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4765048839) (lf 3244303) (lf 1130537662861443182) (lf 4765048839)) (node (lf 7046733833) (lf 864785697394393132) (lf 6789194543922755797030) (lf 7046733833)) (node (lf 1581121) (lf 7379562406379015110684) (lf 1581121) (lf 1581121)) (node (lf 1827031) (lf 138002668584987) (lf 1827031) (lf 1827031))) (node (node (lf 3288457225) (lf 3162439) (lf 8560181037701221892104) (lf 3288457225)) (node (lf 8781505959783715651750) (lf 105564055633984) (lf 1071953475720118320) (lf 8781505959783715651750)) (node (lf 57730333745161) (lf 7896071241543333707806) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 1130485979371716622) (lf 6912794663) (lf 6912794663))) (node (node (lf 100615582834823) (lf 3309941) (lf 792711605648752654) (lf 100615582834823)) (node (lf 134702322458773) (lf 1080987066810892384) (lf 1107999865461997648) (lf 134702322458773)) (node (lf 62128917192777) (lf 7084360467899201519662) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 1130504672546062372) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 999886538786652302) (lf 878296495806578716) (lf 9076680872263355498518) (lf 999886538786652302)) (node (lf 516157) (lf 8265006119719660945432) (lf 516157) (lf 516157)) (node (lf 53332287348809) (lf 7896071254737473241142) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114783959) (lf 138001058037816) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 598025) (lf 3359007) (lf 6789077433839769534472) (lf 598025)) (node (lf 1417261) (lf 1144008871808360492) (lf 9076626837863919976486) (lf 1417261)) (node (lf 1663171) (lf 8855392004271011168284) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 828747552714588168) (lf 876647) (lf 876647))) (node (node (lf 1204243) (lf 3375445) (lf 9076473701182937939980) (lf 1204243)) (node (lf 401453) (lf 1080971125838446656) (lf 9076689898154307928120) (lf 401453)) (node (lf 1044949476249747592) (lf 8265096195010743402526) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13282160193960349040712) (lf 1130533258372415502) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1253401) (lf 3506557) (lf 9076861011850404134926) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 8855139800492854706200) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134419) (lf 8265006131814288850990) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107217) (lf 1130537657895387172) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6510092317) (lf 954852741669879836) (lf 7305658340891777351716) (lf 6510092317)) (node (lf 1564827) (lf 9371900836136794882072) (lf 1564827) (lf 1564827)) (node (lf 761883) (lf 900825483691229248) (lf 761883) (lf 761883)) (node (lf 2007225) (lf 1044942876092203076) (lf 2007225) (lf 2007225))))) (node (node (node (node (lf 548871) (lf 14093884494345342271550) (lf 138002668650576) (lf 548871)) (node (lf 1026919682631049378) (lf 810737553727979550) (lf 8560118002699601379364) (lf 1026919682631049378)) (node (lf 12953559221) (lf 6641602571436743295004) (lf 12953559221) (lf 12953559221)) (node (lf 1663131) (lf 9372026958916594040896) (lf 1663131) (lf 1663131))) (node (node (lf 5167489035) (lf 3457327) (lf 8560036922513145774088) (lf 5167489035)) (node (lf 130303739076749) (lf 900818886352986164) (lf 9076861025044543668262) (lf 130303739076749)) (node (lf 14430052551) (lf 7084333437505344225310) (lf 14430052551) (lf 14430052551)) (node (lf 7315726437) (lf 1130538755527983112) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108525670547) (lf 3318163) (lf 882782498684698636) (lf 117108525670547)) (node (lf 3557187603) (lf 123156241842252) (lf 8707800059272789360708) (lf 3557187603)) (node (lf 100344827939109294114947084) (lf 8855247897879028072492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873069) (lf 1130531059751780372) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 101715094446217) (lf 810731500307120152) (lf 891794095985967124) (lf 101715094446217)) (node (lf 9076653869361651925158) (lf 9371720692151699734552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990909030104334484) (lf 7896026217641687826484) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662547) (lf 1130537658029604902) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 135247849783323) (lf 2483134469)) (node (lf 7046750245) (lf 1008895937332641822) (lf 8781587017975575740452) (lf 7046750245)) (node (lf 8523341855) (lf 6715425576528734748700) (lf 8523341855) (lf 8523341855)) (node (lf 123160135106716) (lf 1144031961552699468) (lf 123160135106716) (lf 123160135106716))) (node (node (lf 10671480971) (lf 3350935) (lf 8560117987306438590472) (lf 10671480971)) (node (lf 91277957880799342247591950) (lf 107214598144054) (lf 7674737344151785357360) (lf 91277957880799342247591950)) (node (lf 57730333745223) (lf 9371756724247253647390) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 936833944040112140) (lf 16443547845) (lf 16443547845))) (node (node (lf 47832447049751) (lf 3195245) (lf 6493992582353198022670) (lf 47832447049751)) (node (lf 93089501971846011145191444) (lf 1080980466318344259) (lf 1044943972181147718) (lf 93089501971846011145191444)) (node (lf 999913480043151502) (lf 1008900880974053420) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132507192058031) (lf 1044920335768289302) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 85837127663780156267462668) (lf 1008889885857701912) (lf 7305703369191469744150) (lf 85837127663780156267462668)) (node (lf 11511056563710617616408) (lf 9371756720948718764056) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 103367511432038389123694614) (lf 1144013269854945332) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1103514964915290292) (lf 1130534360165761072) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13355786375) (lf 3457297) (lf 6493884492663606050824) (lf 13355786375)) (node (lf 7046897673) (lf 107213927055404) (lf 792724799788285990) (lf 7046897673)) (node (lf 12953575609) (lf 8265006121918684200988) (lf 12953575609) (lf 12953575609)) (node (lf 1826975) (lf 698136016694919176) (lf 1826975) (lf 1826975))) (node (node (lf 5436219407) (lf 3293511) (lf 8707800026287440527368) (lf 5436219407)) (node (lf 8781505959233624260750) (lf 954868679756505152) (lf 9003056039848619868208) (lf 8781505959233624260750)) (node (lf 128106595147973) (lf 900806791993557022) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 1130494775464869902) (lf 15638257831) (lf 15638257831))) (node (node (lf 118208171532435) (lf 3252619) (lf 828740402667782158) (lf 118208171532435)) (node (lf 9002839869819446395028) (lf 1144037459110920259) (lf 1062977062656868440) (lf 9002839869819446395028)) (node (lf 12396716473473078755400) (lf 8855247898978539700270) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856913457) (lf 1130512369127571492) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 253981) (lf 819744752848519196) (lf 936831191771381782) (lf 253981)) (node (lf 516139) (lf 7822320290746845429784) (lf 516139) (lf 516139)) (node (lf 53332287332377) (lf 8265042165009354391606) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577650871) (lf 1130533261190987832) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 109961364447366) (lf 3490079) (lf 8559964864919107715080) (lf 109961364447366)) (node (lf 59926672416781) (lf 864786790463569966) (lf 8560172046994641551398) (lf 59926672416781)) (node (lf 55531042086981) (lf 8855446047466539712540) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925349) (lf 891797947497889800) (lf 1925349) (lf 1925349))) (node (node (lf 14161191059) (lf 3539285) (lf 738667310608580620) (lf 14161191059)) (node (lf 7583703085) (lf 109964249628744) (lf 1044936275599753272) (lf 7583703085)) (node (lf 12175328511995280900106) (lf 8855401012569777553438) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16175145161) (lf 1130485979774369812) (lf 16175145161) (lf 16175145161))) (node (node (lf 3825410071) (lf 3408255) (lf 7674584206371291693076) (lf 3825410071)) (node (lf 93696104730988573316399126) (lf 6641539518842936737816) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48933972254741) (lf 7896107279136445759534) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194321) (lf 828753601303609382) (lf 16175194321) (lf 16175194321))) (node (node (lf 794689) (lf 963856087936163868) (lf 8707610890496253411364) (lf 794689)) (node (lf 2056371) (lf 8855446045267516456984) (lf 2056371) (lf 2056371)) (node (lf 680011) (lf 8855337980866691924032) (lf 680011) (lf 680011)) (node (lf 2089211) (lf 1130534361507938372) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1138823) (lf 2089201) (lf 1130533262801600592) (lf 1138823)) (node (lf 3691372583) (lf 864777994370547742) (lf 7674728330355460833316) (lf 3691372583)) (node (lf 12685058205) (lf 7822194192156302082076) (lf 12685058205) (lf 12685058205)) (node (lf 6510321741) (lf 1144024264971223112) (lf 6510321741) (lf 6510321741))) (node (node (lf 5167751181) (lf 3506485) (lf 7231916385199915925512) (lf 5167751181)) (node (lf 8707655931444491223180) (lf 963877534721294388) (lf 828759094365454384) (lf 8707655931444491223180)) (node (lf 127007083520135) (lf 7895990176750040891422) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852630117) (lf 738675560435449868) (lf 7852630117) (lf 7852630117))) (node (node (lf 117110136316053) (lf 3473761) (lf 9076689873965052117004) (lf 117110136316053)) (node (lf 12282388627) (lf 131948912148547) (lf 1098986069003272260) (lf 12282388627)) (node (lf 16040730827) (lf 8855256905078282829868) (lf 16040730827) (lf 16040730827)) (node (lf 1080994218402152620) (lf 1130537656821645332) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 101165338640520) (lf 864774695835664408) (lf 6493992586751244533782) (lf 101165338640520)) (node (lf 9076653868811560468630) (lf 7379481339386699038744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653250196) (lf 864790089602433076) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16309182643) (lf 882802294390292528) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1105927) (lf 3326211) (lf 1130534363923857512) (lf 1105927)) (node (lf 3825524745) (lf 1080950779504255006) (lf 1062939679261392932) (lf 3825524745)) (node (lf 17114341567) (lf 8855247889082935050268) (lf 17114341567) (lf 17114341567)) (node (lf 6510338079) (lf 8265105231896812109908) (lf 6510338079) (lf 6510338079))) (node (node (lf 11745222791) (lf 3522881) (lf 7305793433487435923464) (lf 11745222791)) (node (lf 105015240155303) (lf 1008906378532118582) (lf 9002902917461288992816) (lf 105015240155303)) (node (lf 57729796874309) (lf 7822239229252087496734) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 1044920335097200652) (lf 1892455) (lf 1892455))) (node (node (lf 84023517546404981246148614) (lf 3211631) (lf 7674584203072756809742) (lf 84023517546404981246148614)) (node (lf 101716973740197) (lf 1008923975214694486) (lf 9003056051943247773766) (lf 101716973740197)) (node (lf 1071978770662473870) (lf 9371900847131911159852) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140203773485231) (lf 1130534358420930582) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 990878240020267148) (lf 1080971123154092056) (lf 7305739397988488773654) (lf 990878240020267148)) (node (lf 106115288719513) (lf 7896026202248525037592) (lf 106115288719513) (lf 106115288719513)) (node (lf 999917328870719638) (lf 9371900851529957670964) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 69826975162423) (lf 1130538758212337712) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 11208417415) (lf 3162391) (lf 6124958618387998687240) (lf 11208417415)) (node (lf 3154468875) (lf 963877534184423468) (lf 7231952430489609371686) (lf 3154468875)) (node (lf 12953526449) (lf 8265042150715703230492) (lf 12953526449) (lf 12953526449)) (node (lf 6510288977) (lf 698140414741495816) (lf 6510288977) (lf 6510288977))) (node (node (lf 401421) (lf 3375437) (lf 1107960283043397640) (lf 401421)) (node (lf 62125695688749) (lf 963875879145463872) (lf 7305793459875714990136) (lf 62125695688749)) (node (lf 128106595147913) (lf 8855337962174994251806) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 1130511268139532302) (lf 16577781959) (lf 16577781959))) (node (node (lf 118209782210711) (lf 3449251) (lf 8560172033800502018062) (lf 118209782210711)) (node (lf 31339772698647) (lf 5829873772398985314328) (lf 1108015258624950360) (lf 31339772698647)) (node (lf 132506252353737) (lf 7896026214343152943150) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722499121) (lf 90170356072484) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 4362330137) (lf 864780749122306076) (lf 1098960780235833366) (lf 4362330137)) (node (lf 11584834534455200006170) (lf 954846689524023320) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 103971162662587912732344344) (lf 7896161326730020814902) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9372058511608756486326) (lf 1130538758749208632) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13423018121) (lf 3260711) (lf 6789140484234552836104) (lf 13423018121)) (node (lf 90673421238059478307651596) (lf 107214061273134) (lf 8560226090190170095654) (lf 90673421238059478307651596)) (node (lf 97926681079912863791333380) (lf 6641602572536254922782) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 74772696489992) (lf 1925351) (lf 1925351))) (node (node (lf 1220629) (lf 3473751) (lf 8707610877302113878028) (lf 1220629)) (node (lf 7583834161) (lf 963880284506996808) (lf 8707908139066776682552) (lf 7583834161)) (node (lf 59928820162635) (lf 9372026940224896368670) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040960235) (lf 1130494775867523092) (lf 16040960235) (lf 16040960235))) (node (node (lf 1677893641) (lf 3539327) (lf 7305703368091958116372) (lf 1677893641)) (node (lf 105015777091751) (lf 711652309108768792) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762089264516544363790356) (lf 1008901980485681198) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 891803996086911014) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 352291) (lf 1008913529384468508) (lf 7305703376888051138596) (lf 352291)) (node (lf 9224227824150015983770) (lf 6420178592157042720796) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810643) (lf 1008911876090331200) (lf 1810643) (lf 1810643)) (node (lf 208914994790492) (lf 1130517868967493702) (lf 208914994790492) (lf 208914994790492))))) (node (node (node (node (lf 1204363) (lf 17114603713) (lf 1130538760359821392) (lf 1204363)) (node (lf 819750800901554310) (lf 900827138461597726) (lf 891802892078989348) (lf 819750800901554310)) (node (lf 4362592303) (lf 6715398554930970476572) (lf 4362592303) (lf 4362592303)) (node (lf 761941) (lf 8265105225299742343240) (lf 761941) (lf 761941))) (node (node (lf 11543879818) (lf 3473719) (lf 8560081958509419560968) (lf 11543879818)) (node (lf 1433647) (lf 1080962877555081268) (lf 9002839867066505691184) (lf 1433647)) (node (lf 1646665) (lf 6715425577628246376478) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 792718755963994124) (lf 6778560549) (lf 6778560549))) (node (node (lf 954862087250813074) (lf 3195235) (lf 1107962482066653196) (lf 954862087250813074)) (node (lf 31339638579237) (lf 139651063988300) (lf 9076843027138708570180) (lf 31339638579237)) (node (lf 14027382927) (lf 7896071249239915102252) (lf 14027382927) (lf 14027382927)) (node (lf 1957999) (lf 1130494776001740822) (lf 1957999) (lf 1957999))) (node (node (lf 1286299) (lf 89620398833688) (lf 738672808166719510) (lf 1286299)) (node (lf 31339772813337) (lf 8264925054926368129048) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426915254343) (lf 8855301945472603127860) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852679221) (lf 936845489918836784) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1543626759) (lf 3482023) (lf 1099008061853302892) (lf 1543626759)) (node (lf 3288637449) (lf 1144021518340046878) (lf 9003056033251550101540) (lf 3288637449)) (node (lf 12819226783) (lf 819740899189112860) (lf 12819226783) (lf 12819226783)) (node (lf 15101321431) (lf 9372026969911710318676) (lf 15101321431) (lf 15101321431))) (node (node (lf 122893) (lf 3227973) (lf 8707745983091911983112) (lf 122893)) (node (lf 131403519221903) (lf 900825489529700416) (lf 8707800048277673082928) (lf 131403519221903)) (node (lf 57729259970569) (lf 9371765731446508404766) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 1071941932861472780) (lf 7047274535) (lf 7047274535))) (node (node (lf 118207768879251) (lf 3457393) (lf 8781388847497343172622) (lf 118207768879251)) (node (lf 101716973625493) (lf 1080981565829988419) (lf 9076897071433748742214) (lf 101716973625493)) (node (lf 5436448841) (lf 8855446056262632734764) (lf 5436448841) (lf 5436448841)) (node (lf 16040911023) (lf 1130494776941264932) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302559) (lf 734173611149213724) (lf 9076626829067826954262) (lf 1302559)) (node (lf 12953526453) (lf 7379562404179991855128) (lf 12953526453) (lf 12953526453)) (node (lf 9076798001593970114710) (lf 9371954894725486215220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783987) (lf 1130512370469748792) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1122313) (lf 3440925) (lf 5534689829625983565832) (lf 1122313)) (node (lf 15772000427) (lf 1008913530458210348) (lf 8560118003799113007142) (lf 15772000427)) (node (lf 614467) (lf 1008892084881031196) (lf 614467) (lf 614467)) (node (lf 123709958095056) (lf 747682759421771784) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 663561) (lf 3490125) (lf 6051171644292049518604) (lf 663561)) (node (lf 4362477615) (lf 1008911876090257472) (lf 891813887195267128) (lf 4362477615)) (node (lf 128107132035209) (lf 1008893184392658974) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 137998239465486) (lf 1908841) (lf 1908841))) (node (node (lf 7896026205551489900690) (lf 3391869) (lf 1044913185855569934) (lf 7896026205551489900690)) (node (lf 65424633258023) (lf 7379400274593406222360) (lf 9076897092324469669996) (lf 65424633258023)) (node (lf 14430150867) (lf 7379562416274619760686) (lf 14430150867) (lf 14430150867)) (node (lf 13577312605488242360368) (lf 1062939682415673380) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 6510092319) (lf 900827138327379996) (lf 9076897045045469675542) (lf 6510092319)) (node (lf 1548443) (lf 1143997876692156440) (lf 1548443) (lf 1548443)) (node (lf 12691792317210304249880) (lf 8265105215404137693238) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2023657) (lf 1130517868833275972) (lf 2023657) (lf 2023657)))) (node (node (node (lf 5033287691) (lf 3244331) (lf 8560027915313891016712) (lf 5033287691)) (node (lf 95119232770189) (lf 1008913530592428078) (lf 9076734924254977064998) (lf 95119232770189)) (node (lf 125357748953282) (lf 774706002426953758) (lf 125357748953282) (lf 125357748953282)) (node (lf 1990891) (lf 1130531058946473992) (lf 1990891) (lf 1990891))) (node (node (lf 83418980732527781374738436) (lf 3211609) (lf 8560081960708442816524) (lf 83418980732527781374738436)) (node (lf 132504104607917) (lf 1080973869248479299) (lf 7674737355146901635140) (lf 132504104607917)) (node (lf 59928820162629) (lf 8855220876281263800364) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194667) (lf 1130504671472320532) (lf 7584194667) (lf 7584194667))) (node (node (lf 48932092846101) (lf 702645109250031640) (lf 8707655917696434176020) (lf 48932092846101)) (node (lf 135802102669463) (lf 8855148807692109463576) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400518164) (lf 8265105211006091182126) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507057660081) (lf 91269867700262) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1400995) (lf 1144003926019784732) (lf 8707655926492527198244) (lf 1400995)) (node (lf 4362575901) (lf 7379409283991684235292) (lf 4362575901) (lf 4362575901)) (node (lf 1827027) (lf 8265096213702441074752) (lf 1827027) (lf 1827027)) (node (lf 1711431637323710524) (lf 1044943975603830854) (lf 1711431637323710524) (lf 1711431637323710524)))))) (node (node (node (node (node (lf 155653) (lf 1720444884563640382) (lf 1130537660177088582) (lf 155653)) (node (lf 88255274414894044026257412) (lf 878296495940796446) (lf 7305739405685070168100) (lf 88255274414894044026257412)) (node (lf 4094009373) (lf 8855148809891132719132) (lf 4094009373) (lf 4094009373)) (node (lf 2056403) (lf 9371909865326282195008) (lf 2056403) (lf 2056403))) (node (node (lf 13624270987) (lf 3506477) (lf 7231871349203642138632) (lf 13624270987)) (node (lf 130304812916909) (lf 878301994975412276) (lf 9003056034351061729318) (lf 130304812916909)) (node (lf 12027736542807803314182) (lf 9371720695450234617886) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1597603) (lf 1098963530357309448) (lf 1597603) (lf 1597603))) (node (node (lf 99516071190675) (lf 3440987) (lf 828739303156154380) (lf 99516071190675)) (node (lf 131954281685164) (lf 116561319460940) (lf 9076689904751377694788) (lf 131954281685164)) (node (lf 100344827939109294114947140) (lf 7822230229749414133804) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722466349) (lf 1130517865612050452) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84122774184073) (lf 783715955561054232) (lf 7674728321559367811092) (lf 84122774184073)) (node (lf 135802505322663) (lf 7895981166252251250712) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510330671253) (lf 7084369478396991160372) (lf 121510330671253) (lf 121510330671253)) (node (lf 8892402629997261095088) (lf 1130533259983028262) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 873787397950750854) (lf 3162371) (lf 138004547862616) (lf 873787397950750854)) (node (lf 3288653861) (lf 954870333990141982) (lf 936838888352776228) (lf 3288653861)) (node (lf 8523341879) (lf 8264925057125391384604) (lf 8523341879) (lf 8523341879)) (node (lf 15101305045) (lf 1144030862041055308) (lf 15101305045) (lf 15101305045))) (node (node (lf 3154370575) (lf 3391803) (lf 7305739390291907379208) (lf 3154370575)) (node (lf 61026049777679) (lf 864791188510081078) (lf 8560172052492199690288) (lf 61026049777679)) (node (lf 48933703852103) (lf 7896017198347805163550) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443613413) (lf 1130511268005314572) (lf 16443613413) (lf 16443613413))) (node (node (lf 47832447000599) (lf 3228009) (lf 7305577264003856629774) (lf 47832447000599)) (node (lf 64325255864357) (lf 1008922871206674499) (lf 8707800060372300988486) (lf 64325255864357)) (node (lf 14966907023) (lf 8265042159511796252716) (lf 14966907023) (lf 14966907023)) (node (lf 16175194347) (lf 1130512368188047382) (lf 16175194347) (lf 16175194347))) (node (node (lf 1946329101) (lf 954870333587488792) (lf 747680007421476886) (lf 1946329101)) (node (lf 35737953542169) (lf 810731500911099928) (lf 35737953542169) (lf 35737953542169)) (node (lf 103366625961301253300994070) (lf 954862082686812212) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443547861) (lf 1130531061630828592) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 9597689991) (lf 3260687) (lf 1130538762373087342) (lf 9597689991)) (node (lf 3825606665) (lf 864785690951942188) (lf 7231916401692590342182) (lf 3825606665)) (node (lf 4362543153) (lf 864776895462899740) (lf 4362543153) (lf 4362543153)) (node (lf 17114587351) (lf 16845045787) (lf 17114587351) (lf 17114587351))) (node (node (lf 5435940873) (lf 3211591) (lf 8707754990291166740488) (lf 5435940873)) (node (lf 8781442908838841073806) (lf 105558217089088) (lf 1098975073886994480) (lf 8781442908838841073806)) (node (lf 99135164195684672269221896) (lf 8265006123018195828766) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 738675560569667598) (lf 16040927463) (lf 16040927463))) (node (node (lf 118207768879239) (lf 3342709) (lf 8560081961807954444302) (lf 118207768879239)) (node (lf 6936804533563976614036) (lf 1080987063388209219) (lf 8707908152260916215888) (lf 6936804533563976614036)) (node (lf 6510223433) (lf 810743595539005486) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946257) (lf 882795697320525860) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 999903581552459926) (lf 783715955829489692) (lf 7674737329858134196246) (lf 999903581552459926)) (node (lf 499755) (lf 8855301930079440338968) (lf 499755) (lf 499755)) (node (lf 53332287348761) (lf 8265006136212335362102) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114783927) (lf 1044936279022436408) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4899151881) (lf 3408159) (lf 7231799291609604079624) (lf 4899151881)) (node (lf 24741897609229) (lf 1144021519279570988) (lf 7305793449980110340134) (lf 24741897609229)) (node (lf 1728707) (lf 8265105201110486532124) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 1130504670667014152) (lf 942183) (lf 942183))) (node (node (lf 1543675923) (lf 3391829) (lf 6493992581253686394892) (lf 1543675923)) (node (lf 7583703085) (lf 1144019869408149568) (lf 8560226100085774745656) (lf 7583703085)) (node (lf 1044949476249731208) (lf 8855392005370522796062) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175145191) (lf 1071941932995690510) (lf 16175145191) (lf 16175145191))) (node (node (lf 1677910037) (lf 3539325) (lf 675621313871790100) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 9371648634557661675544) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929188018558074372242) (lf 8855301942174068244526) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194345) (lf 1130538757407031332) (lf 16175194345) (lf 16175194345))) (node (node (lf 532505) (lf 954848888547205148) (lf 7674593222366639472676) (lf 532505)) (node (lf 2056383) (lf 8265105198911463276568) (lf 2056383) (lf 2056383)) (node (lf 778323) (lf 7822320312737077985344) (lf 778323) (lf 778323)) (node (lf 16443580601) (lf 1130531062973005892) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 155659) (lf 17114783983) (lf 1044949473161969744) (lf 155659)) (node (lf 125355869642914) (lf 810734798842003486) (lf 8707691955289546227748) (lf 125355869642914)) (node (lf 12953559213) (lf 6715389547731715719196) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956932425629850) (lf 954873077803089992) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 5167489029) (lf 3391797) (lf 8707610875103090622472) (lf 5167489029)) (node (lf 130304812884109) (lf 98961147322420) (lf 7231952435987167510576) (lf 130304812884109)) (node (lf 15503794375) (lf 7379481342685233922078) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 698136016963354636) (lf 7852597349) (lf 7852597349))) (node (node (lf 117110136283283) (lf 3375457) (lf 8560172032700990390284) (lf 117110136283283)) (node (lf 12282405043) (lf 123151745384515) (lf 9002947964452679057476) (lf 12282405043)) (node (lf 100344827939107644646129676) (lf 9371756731943835041836) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823917) (lf 1062934734143586324) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 84122707067016) (lf 819744752580083736) (lf 1062930883168370708) (lf 84122707067016)) (node (lf 9076653869361651925142) (lf 6641611576436974796824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364884) (lf 8264961099116549947444) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662515) (lf 1130538757541249062) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 138005219033176) (lf 4630618117)) (node (lf 3825606695) (lf 1008893184392585246) (lf 9002947946860493013028) (lf 3825606695)) (node (lf 12953575607) (lf 7084360458003596869660) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 1080987063388209228) (lf 1826911) (lf 1826911))) (node (node (lf 11745222795) (lf 3375425) (lf 8707691939896383438856) (lf 11745222795)) (node (lf 91277957943850287122169870) (lf 954870335600754742) (lf 891809489148756016) (lf 91277957943850287122169870)) (node (lf 48933166964745) (lf 7084369466302363254814) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547813) (lf 1130517865075179532) (lf 16443547813) (lf 16443547813))) (node (node (lf 84022336846697872777953286) (lf 3244397) (lf 6789140487533087719438) (lf 84022336846697872777953286)) (node (lf 93091568025198314593337380) (lf 1080980471888609364) (lf 1062958370959065158) (lf 93091568025198314593337380)) (node (lf 1071971074081079438) (lf 1080958476085723180) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17114734831) (lf 1130531059885998102) (lf 17114734831) (lf 17114734831))) (node (node (lf 103914386137229) (lf 1008913529116033048) (lf 792716003695263766) (lf 103914386137229)) (node (lf 106115288719541) (lf 7084369463003828371480) (lf 106115288719541) (lf 106115288719541)) (node (lf 118211661586583) (lf 7896161325630509187124) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 1098975076504469552) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10134610055) (lf 3522833) (lf 6789032397843495747592) (lf 10134610055)) (node (lf 10920940896786848202760) (lf 954857684640227372) (lf 8560081975002093977638) (lf 10920940896786848202760)) (node (lf 12953575601) (lf 8855301932278463594524) (lf 12953575601) (lf 12953575601)) (node (lf 17114587295) (lf 1130481580922486792) (lf 17114587295) (lf 17114587295))) (node (node (lf 106505) (lf 3457353) (lf 1044909887320686600) (lf 106505)) (node (lf 1450033) (lf 954870336271843392) (lf 8781713125362212110384) (lf 1450033)) (node (lf 110514274869385) (lf 7822320294045380313118) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 792718756098211854) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782145171) (lf 3277175) (lf 8560117990604973473806) (lf 118209782145171)) (node (lf 9002857884217955877012) (lf 1144037463741677664) (lf 1071984262045827160) (lf 9002857884217955877012)) (node (lf 15101206729) (lf 9371756733043346669614) (lf 15101206729) (lf 15101206729)) (node (lf 62129856716849) (lf 936838887815544859) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 4362330141) (lf 819740898585133084) (lf 9076734915458884042774) (lf 4362330141)) (node (lf 516123) (lf 7896107267041817853976) (lf 516123) (lf 516123)) (node (lf 48933972287513) (lf 9371846809433940754486) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204310421687) (lf 1071957876786708536) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13422895238) (lf 3522847) (lf 8707538817509052563464) (lf 13422895238)) (node (lf 59926403915789) (lf 900827139535339566) (lf 7674737338654227218470) (lf 59926403915789)) (node (lf 46734412128261) (lf 9371954881531346681884) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990885) (lf 1130512367248523272) (lf 1990885) (lf 1990885))) (node (node (lf 12013723795) (lf 3359063) (lf 8707601870102859120652) (lf 12013723795)) (node (lf 532529) (lf 954873077803057187) (lf 1062950674377670712) (lf 532529)) (node (lf 1925323) (lf 9371909846634584522782) (lf 1925323) (lf 1925323)) (node (lf 1080992019110461640) (lf 738675560972320788) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5972893719) (lf 3441023) (lf 6494001592850987663380) (lf 5972893719)) (node (lf 101717107957927) (lf 6715326495137909162008) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327403610133) (lf 8265042160611307880494) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175194289) (lf 1130504672680280102) (lf 16175194289) (lf 16175194289))) (node (node (lf 1335331) (lf 963877533110681628) (lf 9002758795676143108132) (lf 1335331)) (node (lf 1400987) (lf 9371954879332323426328) (lf 1400987) (lf 1400987)) (node (lf 614427) (lf 9371846814931498893376) (lf 614427) (lf 614427)) (node (lf 2056435) (lf 1130537660042870852) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1204359) (lf 2089185) (lf 1130534362313244752) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 878307491057238046) (lf 882795692824231972) (lf 88859811120685952352403462)) (node (lf 12684992669) (lf 8264916049926136627228) (lf 12684992669) (lf 12684992669)) (node (lf 794717) (lf 7896161336625625464904) (lf 794717) (lf 794717))) (node (node (lf 95118293049483) (lf 3522869) (lf 7305703361494888349704) (lf 95118293049483)) (node (lf 8707709976289488486540) (lf 1008905283517022260) (lf 8560118009296671146032) (lf 8707709976289488486540)) (node (lf 15503909063) (lf 8264925058224903012382) (lf 15503909063) (lf 15503909063)) (node (lf 7315693637) (lf 1130493675819008012) (lf 7315693637) (lf 7315693637))) (node (node (lf 117110136348821) (lf 3490145) (lf 936825694213242892) (lf 117110136348821)) (node (lf 16308953267) (lf 131954482479180) (lf 1107993268392230980) (lf 16308953267)) (node (lf 14027415695) (lf 7379562415175108132908) (lf 14027415695) (lf 14027415695)) (node (lf 131957302050988) (lf 738675561106538518) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 101165338624136) (lf 878307490654584856) (lf 6789140491931134230550) (lf 101165338624136)) (node (lf 1515577) (lf 783709903146827800) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 7822284277342989189172) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 1130511270421233712) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 1130537662458789992) (lf 1543577607)) (node (lf 7046897703) (lf 1080971123556745246) (lf 1107975676206186532) (lf 7046897703)) (node (lf 12819292335) (lf 9371756723147742019612) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 9371909876321398472788) (lf 8523604055) (lf 8523604055))) (node (node (lf 11745353871) (lf 3547567) (lf 7674728314962298044424) (lf 11745353871)) (node (lf 97318524477583) (lf 1008913531129298998) (lf 9076689893756261417008) (lf 97318524477583)) (node (lf 44535120437257) (lf 7896026205547059920926) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 1130531059214909452) (lf 7449944167) (lf 7449944167))) (node (node (lf 84023517546408279848181766) (lf 3285391) (lf 738668410120208398) (lf 84023517546408279848181766)) (node (lf 99517816152213) (lf 1008923970718318659) (lf 9076843028238220197958) (lf 99517816152213)) (node (lf 1712209) (lf 8265105209906579554348) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 1130537656955863062) (lf 16040943791) (lf 16040943791))) (node (node (lf 990895282651873428) (lf 1144003925751349272) (lf 828744800714293270) (lf 990895282651873428)) (node (lf 12953526455) (lf 8264961083723387158552) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553951382) (lf 8265105214304626065460) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826975031351) (lf 882806692436803640) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13355901063) (lf 3277079) (lf 6493893499862860808200) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 1008900880973791267) (lf 7305739406784581795878) (lf 90068884478223274941366282)) (node (lf 869299194305118384) (lf 9371846795140289593372) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12986944728738600517712) (lf 1130485978969063432) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 663565) (lf 3391821) (lf 8707908112678497615880) (lf 663565)) (node (lf 4362477615) (lf 963877535526600768) (lf 8560172056890246201400) (lf 4362477615)) (node (lf 128107132035269) (lf 9371846796239801221150) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 1130512367651176462) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782145159) (lf 3187075) (lf 8707745986390446866446) (lf 118209782145159)) (node (lf 65424767508519) (lf 6420169582758764707864) (lf 1108019656671527000) (lf 65424767508519)) (node (lf 131956429430984) (lf 8264961095818015064110) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129454063665) (lf 137999715860516) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6509813785) (lf 864776894858919964) (lf 8707908120375079010326) (lf 6509813785)) (node (lf 1564861) (lf 963853888912982040) (lf 1564861) (lf 1564861)) (node (lf 12691792317210438565912) (lf 8265096208204882935862) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2023669) (lf 891820488761327684) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1138699) (lf 3309863) (lf 7231862342004387381256) (lf 1138699)) (node (lf 90673421238059478307602444) (lf 963877534318641198) (lf 8707800042780114944038) (lf 90673421238059478307602444)) (node (lf 97926681115941660810297348) (lf 6715389548831227346974) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 85221278679048) (lf 1990887) (lf 1990887))) (node (node (lf 29139004497941) (lf 3490135) (lf 6789194529629104635916) (lf 29139004497941)) (node (lf 106114751783085) (lf 1008916274136809539) (lf 8781695115361749106744) (lf 106114751783085)) (node (lf 59928551710789) (lf 7084333445201925619756) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 792714901499109396) (lf 15906726091) (lf 15906726091))) (node (node (lf 3825410069) (lf 105564055560256) (lf 7674638249566820237332) (lf 3825410069)) (node (lf 135802505339063) (lf 7822131139562495524888) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632852) (lf 1080959575597350958) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856689) (lf 1130512369261789222) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 417827) (lf 1080953531236483100) (lf 7674638258362913259556) (lf 417827)) (node (lf 1548349) (lf 6641539521041959993372) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 1080969471202000960) (lf 1810635) (lf 1810635)) (node (lf 208914994790460) (lf 108857557303323) (lf 208914994790460) (lf 208914994790460))))) (node (node (node (node (lf 1335435) (lf 1974497) (lf 127553751547992) (lf 1335435)) (node (lf 1035927981531652258) (lf 86866519416862) (lf 8560181053094384680996) (lf 1035927981531652258)) (node (lf 4362592287) (lf 7084333436405832597532) (lf 4362592287) (lf 4362592287)) (node (lf 6241820701) (lf 8855446071655795523656) (lf 6241820701) (lf 6241820701))) (node (node (lf 94568470126730) (lf 3506487) (lf 8707655911099364409352) (lf 94568470126730)) (node (lf 26941189316623) (lf 1080962874132160564) (lf 9076626843361478115376) (lf 26941189316623)) (node (lf 44535120453701) (lf 7084360459103108497438) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 1130500272888872972) (lf 15906709733) (lf 15906709733))) (node (node (lf 954862087519248530) (lf 3228003) (lf 8781713105571002810380) (lf 954862087519248530)) (node (lf 64325255864371) (lf 963886874261880867) (lf 9076861041537218084932) (lf 64325255864371)) (node (lf 14966988943) (lf 8265006130714777223212) (lf 14966988943) (lf 14966988943)) (node (lf 69826572574823) (lf 792718756635082774) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1302683) (lf 83567984533528) (lf 8560027923010472411158) (lf 1302683)) (node (lf 4362543159) (lf 8855220865286147522584) (lf 4362543159) (lf 4362543159)) (node (lf 48934106488855) (lf 9371810779537410097204) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852433461) (lf 1130517867491098672) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 1130537662727225452) (lf 4764852231)) (node (lf 7046832165) (lf 783720904101576748) (lf 9076843009546522525732) (lf 7046832165)) (node (lf 17114325167) (lf 8264961085922410414108) (lf 17114325167) (lf 17114325167)) (node (lf 1843423) (lf 8855446079352376918102) (lf 1843423) (lf 1843423))) (node (node (lf 3288457229) (lf 3260741) (lf 9076680864566774104072) (lf 3288457229)) (node (lf 96218744414351) (lf 900825483422752832) (lf 9076734929752535203888) (lf 96218744414351)) (node (lf 57730333810761) (lf 7379562407478526738462) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986864231) (lf 1130534357749841932) (lf 7986864231) (lf 7986864231))) (node (node (lf 87421443301511) (lf 3482023) (lf 9076536752677232869390) (lf 87421443301511)) (node (lf 134702591025317) (lf 1080981571400237142) (lf 1044949469739286608) (lf 134702591025317)) (node (lf 62128917192781) (lf 9371954890327439704108) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718383) (lf 792723704772952100) (lf 17114718383) (lf 17114718383))) (node (node (lf 2080563215) (lf 711654507528044572) (lf 7305793441184017317910) (lf 2080563215)) (node (lf 12416622745) (lf 864774696439644184) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348821) (lf 7379562420672666271798) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880279) (lf 936849887965347896) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 73733) (lf 3473693) (lf 6493920521460625080328) (lf 73733)) (node (lf 11745452171) (lf 1080958479508570156) (lf 8707691956389057855526) (lf 11745452171)) (node (lf 680003) (lf 1080949679992700956) (lf 680003) (lf 680003)) (node (lf 843877) (lf 1130494775062216712) (lf 843877) (lf 843877))) (node (node (lf 5436219401) (lf 3539277) (lf 8707502790911056789516) (lf 5436219401)) (node (lf 62126769446959) (lf 1008913531800387648) (lf 8560181064089500958776) (lf 62126769446959)) (node (lf 1044949476249747652) (lf 1080950779504328734) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129454243913) (lf 1044920335231418382) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7896026202252887867526) (lf 3416479) (lf 1062927584633487374) (lf 7896026202252887867526)) (node (lf 34638307581975) (lf 702645109854011416) (lf 34638307581975) (lf 34638307581975)) (node (lf 16309199059) (lf 864786791067549742) (lf 16309199059) (lf 16309199059)) (node (lf 13577312604388730732592) (lf 1130533259848810532) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 237593) (lf 89620667269148) (lf 6494001601647080685604) (lf 237593)) (node (lf 2056381) (lf 7896161310237346398232) (lf 2056381) (lf 2056381)) (node (lf 778333) (lf 8855401025763917086774) (lf 778333) (lf 778333)) (node (lf 2023609) (lf 107758045659163) (lf 2023609) (lf 2023609)))) (node (node (node (lf 9597722763) (lf 3375405) (lf 8707601867903835865096) (lf 9597722763)) (node (lf 103915728511141) (lf 1080959579020197934) (lf 1044926379995103270) (lf 103915728511141)) (node (lf 1026937276696404162) (lf 7822194193255813709854) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925315) (lf 1062934733338279944) (lf 1925315) (lf 1925315))) (node (node (lf 83418980840616371656237074) (lf 3277145) (lf 8707655913298387664908) (lf 83418980840616371656237074)) (node (lf 105564995961004) (lf 1080973874818842696) (lf 891820484265033796) (lf 105564995961004)) (node (lf 44535388872717) (lf 6715425585324827770924) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742797) (lf 882786895388696596) (lf 7315742797) (lf 7315742797))) (node (node (lf 3825410057) (lf 878287699444989976) (lf 7305739396888977145876) (lf 3825410057)) (node (lf 100617327796375) (lf 9371657641756916432920) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319301) (lf 8855401021365870575662) (lf 134704470319301) (lf 134704470319301)) (node (lf 16175145169) (lf 137999850078246) (lf 16175145169) (lf 16175145169))) (node (node (lf 1466531) (lf 1144000075715338268) (lf 8781442902787499622436) (lf 1466531)) (node (lf 532541) (lf 711654508132024348) (lf 532541) (lf 532541)) (node (lf 1827019) (lf 8855392024062220468288) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 1130531063107223622) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 286725) (lf 1720444884563509310) (lf 1130538759688732742) (lf 286725)) (node (lf 125906229502117) (lf 783715955963707422) (lf 7674674287159932289060) (lf 125906229502117)) (node (lf 499757) (lf 9371657643955939688476) (lf 499757) (lf 499757)) (node (lf 1728667) (lf 8855446067257749012544) (lf 1728667) (lf 1728667))) (node (node (lf 7453250302387237781643) (lf 3359023) (lf 7674593206973476683784) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 864790095440904244) (lf 9076843010646034153510) (lf 130304007577741)) (node (lf 98531217821732469624815622) (lf 6641611579735509680158) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 1130537656016338952) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117108257235091) (lf 3473755) (lf 8707691942095406694412) (lf 117108257235091)) (node (lf 1466419) (lf 117653516156995) (lf 936856480538820676) (lf 1466419)) (node (lf 100344237589254090412032012) (lf 7896017206044386557996) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315497005) (lf 137998642118676) (lf 7315497005) (lf 7315497005))) (node (node (lf 101715094462613) (lf 878297595049787416) (lf 882786896731209748) (lf 101715094462613)) (node (lf 135801968320663) (lf 8264916047727113371672) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470204565) (lf 7379517383576880857140) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913395) (lf 1071947981182058534) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 138004682096728) (lf 4630585349)) (node (lf 3825524773) (lf 963859941058854942) (lf 8560226089090658467876) (lf 3825524773)) (node (lf 4228243487) (lf 8855220867485170778140) (lf 4228243487) (lf 4228243487)) (node (lf 15101304989) (lf 1008923970718318668) (lf 15101304989) (lf 15101304989))) (node (node (lf 9961448981879698046982) (lf 3506491) (lf 7674674271766769500168) (lf 9961448981879698046982)) (node (lf 91276186993368266130636814) (lf 878307492667850806) (lf 8707746005082144538672) (lf 91276186993368266130636814)) (node (lf 57729796874311) (lf 8264952079822667284510) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 891797947766325260) (lf 15906676933) (lf 15906676933))) (node (node (lf 47830836371475) (lf 3260777) (lf 6051207674188580175886) (lf 47830836371475)) (node (lf 64325255864341) (lf 1008922877850550356) (lf 9002947965552190685254) (lf 64325255864341)) (node (lf 16040648847) (lf 954857684640301100) (lf 16040648847) (lf 16040648847)) (node (lf 132507192090799) (lf 1130517865746268182) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 4093878293) (lf 963853888912908312) (lf 8560036930209727168534) (lf 4093878293)) (node (lf 3825639449) (lf 8264952076524132401176) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151126) (lf 1008905279020564532) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547829) (lf 1062946279485440048) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10134560903) (lf 3375377) (lf 1130538762775740532) (lf 10134560903)) (node (lf 7046897713) (lf 900827139401121836) (lf 7305703377987562766374) (lf 7046897713)) (node (lf 11806208975238779568176) (lf 7822284264148849655836) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14967038111) (lf 698134917183275016) (lf 14967038111) (lf 14967038111))) (node (node (lf 401423) (lf 3227975) (lf 936823495189987336) (lf 401423)) (node (lf 8781505959783715651726) (lf 107215269232704) (lf 1107982273275953200) (lf 8781505959783715651726)) (node (lf 99135754527527676485861384) (lf 8855301933377975222302) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 1130493675953225742) (lf 16577798375) (lf 16577798375))) (node (node (lf 118209782161559) (lf 3162487) (lf 8707655914397899292686) (lf 118209782161559)) (node (lf 9002857885867424759972) (lf 1080987068958376032) (lf 9003074071839315427408) (lf 9002857885867424759972)) (node (lf 7583965257) (lf 7822230230848925761582) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946225) (lf 1130511269615927332) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 999903581552459918) (lf 878297595318222876) (lf 8560181045397803286550) (lf 999903581552459918)) (node (lf 499739) (lf 9371810764144247308312) (lf 499739) (lf 499739)) (node (lf 48934106505241) (lf 8855301946572114755638) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577781975) (lf 1130531062167699512) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 110511187370119) (lf 3440927) (lf 7674521149379438624776) (lf 110511187370119)) (node (lf 26941055082509) (lf 878301994572759086) (lf 7674728331454972461094) (lf 26941055082509)) (node (lf 1613893) (lf 8855401011470265925660) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 882790748243132424) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10134659219) (lf 3424597) (lf 6789140486433576091660) (lf 10134659219)) (node (lf 4362477613) (lf 1144019866924638272) (lf 8707800052675719594040) (lf 4362477613)) (node (lf 1663051) (lf 9371900839435329765406) (lf 1663051) (lf 1663051)) (node (lf 15638257865) (lf 1130534357884059662) (lf 15638257865) (lf 15638257865))) (node (node (lf 48929945346069) (lf 3359103) (lf 6493992585651732906004) (lf 48929945346069)) (node (lf 93696104703966975552176150) (lf 6346391613663047041048) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1744981) (lf 9371810776238875213870) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 792724804284579878) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 794649) (lf 954870333855924252) (lf 747687704002871332) (lf 794649)) (node (lf 1466539) (lf 8855401009271242670104) (lf 1466539) (lf 1466539)) (node (lf 778315) (lf 7896107289032050409536) (lf 778315) (lf 778315)) (node (lf 1908921) (lf 1062957274601717828) (lf 1908921) (lf 1908921))))) (node (node (node (node (lf 286739) (lf 17114718399) (lf 1130531063778312272) (lf 286739)) (node (lf 125356406513826) (lf 878300893987373086) (lf 9002839860469435924516) (lf 125356406513826)) (node (lf 12953559197) (lf 7084324429206577840156) (lf 12953559197) (lf 12953559197)) (node (lf 1810525) (lf 1008916274136842312) (lf 1810525) (lf 1810525))) (node (node (lf 3020136461) (lf 3424565) (lf 9002758780282980319240) (lf 3020136461)) (node (lf 6936768500368374268044) (lf 954862087988478004) (lf 7305739412282139934768) (lf 6936768500368374268044)) (node (lf 13490512007) (lf 783713201681711134) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 1130481581190922252) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516339658901) (lf 3408225) (lf 8707745985290935238668) (lf 99516339658901)) (node (lf 12148170899) (lf 123158389325900) (lf 1044942872669519940) (lf 12148170899)) (node (lf 100344827939109294114897932) (lf 7822239236948668891180) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131957302051044) (lf 1130533258775068692) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 101165338640532) (lf 819738699561877528) (lf 9003074038853966594068) (lf 101165338640532)) (node (lf 9076626847213796245654) (lf 6715398552731947221016) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098995421161226388) (lf 9371765743541136310324) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880275) (lf 828759098861748272) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4630683653) (lf 3293443) (lf 1062977065811017832) (lf 4630683653)) (node (lf 3288653833) (lf 1008913529518686238) (lf 9076734923155465437220) (lf 3288653833)) (node (lf 12953575599) (lf 7822230220953321111580) (lf 12953575599) (lf 12953575599)) (node (lf 6510338135) (lf 1144037459110920268) (lf 6510338135) (lf 6510338135))) (node (node (lf 96217938911367) (lf 3408193) (lf 9002839845076273135624) (lf 96217938911367)) (node (lf 91277957943850287122137102) (lf 963877534855512118) (lf 8560181059691454447664) (lf 91277957943850287122137102)) (node (lf 57729259986953) (lf 7379517371482252951582) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 85221547114508) (lf 15369543845) (lf 15369543845))) (node (node (lf 84023517438318590189256710) (lf 3309933) (lf 7231862345302922264590) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337364) (lf 1144030862041055299) (lf 1098987168514900038) (lf 93091568025198314593337364)) (node (lf 1071978771065159822) (lf 8265096202707324796972) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 140203907735727) (lf 1062934734277804054) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 121506572181645) (lf 1080953530968047640) (lf 8707655918795945803798) (lf 121506572181645)) (node (lf 101717107974297) (lf 7379517368183718068248) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116066455) (lf 8265096207105371308084) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975260759) (lf 1130537658700693552) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 11208351879) (lf 3195157) (lf 7674476113383164837896) (lf 11208351879)) (node (lf 1400875) (lf 954870334929666092) (lf 8707655927592038826022) (lf 1400875)) (node (lf 12953559225) (lf 9371810766343270563868) (lf 12953559225) (lf 12953559225)) (node (lf 1843297) (lf 698139315229851656) (lf 1843297) (lf 1843297))) (node (node (lf 3288440841) (lf 3539273) (lf 1062924286098604040) (lf 3288440841)) (node (lf 35737416622125) (lf 963875879145439267) (lf 9003074054247129382960) (lf 35737416622125)) (node (lf 128107132035271) (lf 7896107270340352737310) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 1130500273023090702) (lf 16040911047) (lf 16040911047))) (node (node (lf 100615985488007) (lf 3309943) (lf 7305793436785970806798) (lf 100615985488007)) (node (lf 9002857885867424645268) (lf 1144046255204073539) (lf 1108013059601662040) (lf 9002857885867424645268)) (node (lf 16174948553) (lf 7084369475098456277038) (lf 16174948553) (lf 16174948553)) (node (lf 62129722695761) (lf 936838892849070116) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6509813789) (lf 878301993364799516) (lf 1044917583902081046) (lf 6509813789)) (node (lf 417835) (lf 8265042148516679974936) (lf 417835) (lf 417835)) (node (lf 53332287234073) (lf 1008906378532192310) (lf 53332287234073) (lf 53332287234073)) (node (lf 140204310323383) (lf 1130534360702631992) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 109961364447366) (lf 3326245) (lf 6125057697579801018376) (lf 109961364447366)) (node (lf 90673421238059478307651620) (lf 95668450983982) (lf 891803991590617126) (lf 90673421238059478307651620)) (node (lf 97926681115943860034904130) (lf 9372026939125384740892) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876163) (lf 936833943771676680) (lf 1876163) (lf 1876163))) (node (node (lf 14161207443) (lf 3408215) (lf 6494001588452941152268) (lf 14161207443)) (node (lf 7583834161) (lf 954873085252239432) (lf 1098979471933505592) (lf 7583834161)) (node (lf 1663115) (lf 8855446048566051340318) (lf 1663115) (lf 1663115)) (node (lf 7449976939) (lf 1130493676355878932) (lf 7449976939) (lf 7449976939))) (node (node (lf 48929945346057) (lf 3473791) (lf 6789194534027151147028) (lf 48929945346057)) (node (lf 101717107957911) (lf 7084261376612771282968) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135043605) (lf 8855337970971087274030) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507191877809) (lf 882796796832153638) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 303139) (lf 1008895937198424092) (lf 6789194542823244169252) (lf 303139)) (node (lf 2056363) (lf 9372026936926361485336) (lf 2056363) (lf 2056363)) (node (lf 12765570287955020955674) (lf 954868679756578880) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 2056427) (lf 1130538759554515012) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1335431) (lf 2089153) (lf 1098992668690514000) (lf 1335431)) (node (lf 100617059360903) (lf 900809546275553310) (lf 8560172045895129923620) (lf 100617059360903)) (node (lf 1564735) (lf 8855211860285916020764) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 8265096218100487585864) (lf 6510321693) (lf 6510321693))) (node (node (lf 94568470126730) (lf 3359031) (lf 7674638242969750470664) (lf 94568470126730)) (node (lf 8707709974640019669132) (lf 1008905279020490804) (lf 8707691961886615994416) (lf 8707709974640019669132)) (node (lf 14430036103) (lf 8855220868584682405918) (lf 14430036103) (lf 14430036103)) (node (lf 7852564549) (lf 747682759690207244) (lf 7852564549) (lf 7852564549))) (node (node (lf 810733705035423890) (lf 3514795) (lf 8707800028486463782924) (lf 810733705035423890)) (node (lf 8929043885775664726162) (lf 139648916504652) (lf 8707908145663846449220) (lf 8929043885775664726162)) (node (lf 14966988999) (lf 864785691555921964) (lf 14966988999) (lf 14966988999)) (node (lf 130307833233580) (lf 1130493676490096662) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 237595) (lf 900803493190197272) (lf 7305649325995941199894) (lf 237595)) (node (lf 35737953558581) (lf 7822203197156533583896) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106587159) (lf 7896071253637961613364) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007157) (lf 891809493645049904) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 1130538761970434152) (lf 2617319431)) (node (lf 7046750217) (lf 1144003926154002462) (lf 8707908128071660404772) (lf 7046750217)) (node (lf 12819292319) (lf 7084369465202851627036) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 8855446078252865290324) (lf 6376054815) (lf 6376054815))) (node (node (lf 783713206178758790) (lf 3178821) (lf 882780299661443080) (lf 783713206178758790)) (node (lf 131403519221927) (lf 1080963977066709046) (lf 936845485422542896) (lf 131403519221927)) (node (lf 57730333745221) (lf 8264961087021922041886) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 1062934733606715404) (lf 7986815079) (lf 7986815079))) (node (node (lf 87421443301523) (lf 3375473) (lf 8560027918612425900046) (lf 87421443301523)) (node (lf 134702322573477) (lf 1008923977362178134) (lf 8781713137456840015942) (lf 134702322573477)) (node (lf 53331750395977) (lf 8855401020266358947884) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718439) (lf 1130538756467507222) (lf 17114718439) (lf 17114718439))) (node (node (lf 990895282651873420) (lf 1143997876692082712) (lf 8560117995003019984918) (lf 990895282651873420)) (node (lf 12416639129) (lf 8855256894083166552088) (lf 12416639129) (lf 12416639129)) (node (lf 1108003719927611542) (lf 8855401024664405458996) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13798732086116386390070) (lf 1130511270958104632) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 13356032135) (lf 3326231) (lf 7674485120582419595272) (lf 13356032135)) (node (lf 11745468587) (lf 1008900885470511148) (lf 7674674288259443916838) (lf 11745468587)) (node (lf 565315) (lf 954848888547278876) (lf 565315) (lf 565315)) (node (lf 15101321425) (lf 738675560167014408) (lf 15101321425) (lf 15101321425))) (node (node (lf 5436219405) (lf 3440973) (lf 9076842994153359736840) (lf 5436219405)) (node (lf 401455) (lf 1008911876090232867) (lf 8707746009480191049784) (lf 401455)) (node (lf 114912455598217) (lf 954849988058906654) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 936833944174329870) (lf 15503777959) (lf 15503777959))) (node (node (lf 6715326495144419672198) (lf 3219847) (lf 891790797451083790) (lf 6715326495144419672198)) (node (lf 65424767508503) (lf 6715317487938654404632) (lf 9076861061328427384936) (lf 65424767508503)) (node (lf 1728595) (lf 8855256906177794457646) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 1044925283906158628) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 532511) (lf 878307490923020316) (lf 9076843001849941131286) (lf 532511)) (node (lf 1548467) (lf 1008889885857775640) (lf 1548467) (lf 1548467)) (node (lf 12691760790363645214744) (lf 8855392018564662329398) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577896681) (lf 1130512371275055172) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1006739467) (lf 3457321) (lf 7674584199774221926408) (lf 1006739467)) (node (lf 97318390292645) (lf 1008901984982138926) (lf 8781587019075087368230) (lf 97318390292645)) (node (lf 125908377215173) (lf 7084324430306089467934) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 137997836812296) (lf 1892547) (lf 1892547))) (node (node (lf 46732801155093) (lf 3539287) (lf 7674638245168773726220) (lf 46732801155093)) (node (lf 132503030849709) (lf 1008916280780783688) (lf 8781713129760258621496) (lf 132503030849709)) (node (lf 42336231399437) (lf 7895990184446622285868) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 792718756500865044) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5972893717) (lf 131954482479139) (lf 792714904183635988) (lf 5972893717)) (node (lf 101717107859607) (lf 7895918115857467949080) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974708232082422267924) (lf 8265096203806836424750) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175177937) (lf 936839992360697894) (lf 16175177937) (lf 16175177937))) (node (node (lf 1351843) (lf 1080949679992627228) (lf 792723700276658212) (lf 1351843)) (node (lf 4362575925) (lf 6715326497336932417564) (lf 4362575925) (lf 4362575925)) (node (lf 2056413) (lf 1144019866924712000) (lf 2056413) (lf 2056413)) (node (lf 208914994659388) (lf 108862053744710) (lf 208914994659388) (lf 208914994659388))))) (node (node (node (node (lf 1597579) (lf 1974465) (lf 138004279394392) (lf 1597579)) (node (lf 1035923583015338118) (lf 107212987531294) (lf 8707755005684329529380) (lf 1035923583015338118)) (node (lf 8523358271) (lf 783712102170083356) (lf 8523358271) (lf 8523358271)) (node (lf 761933) (lf 9371954905720602493000) (lf 761933) (lf 761933))) (node (node (lf 11544002701) (lf 3522871) (lf 8781442887394336833544) (lf 11544002701)) (node (lf 61026184060967) (lf 1080971125033140276) (lf 7305793455477668479024) (lf 61026184060967)) (node (lf 48933166964805) (lf 7379508364282998194206) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 828747552983023628) (lf 16443580645) (lf 16443580645))) (node (node (lf 1237015) (lf 3309923) (lf 9076861010750892507148) (lf 1237015)) (node (lf 64324987412517) (lf 963886874261880899) (lf 9076897070334237114436) (lf 64324987412517)) (node (lf 16040730767) (lf 8855301941074556616748) (lf 16040730767) (lf 16040730767)) (node (lf 69826572574767) (lf 1130500273559961622) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269907) (lf 107212584878104) (lf 9076536757075279380502) (lf 1269907)) (node (lf 35737953558553) (lf 9371729699350954491928) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426915254295) (lf 7822320306140008218676) (lf 65426915254295) (lf 65426915254295)) (node (lf 13724904574675183108148) (lf 96767425839152) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2617434119) (lf 3547567) (lf 1108015261108060268) (lf 2617434119)) (node (lf 3825508361) (lf 878297596391964716) (lf 9003074047650059616292) (lf 3825508361)) (node (lf 17114325151) (lf 8855256896282189807644) (lf 17114325151) (lf 17114325151)) (node (lf 17114603743) (lf 9371954913417183887446) (lf 17114603743) (lf 17114603743))) (node (node (lf 5435940877) (lf 3293509) (lf 7674737322161552801800) (lf 5435940877)) (node (lf 131403384938639) (lf 900827140743299136) (lf 1044931877553242160) (lf 131403384938639)) (node (lf 48933703852041) (lf 864777994974527518) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927751) (lf 1130537656284774412) (lf 7449927751) (lf 7449927751))) (node (node (lf 100615985504407) (lf 3539313) (lf 6789149494732342476814) (lf 100615985504407)) (node (lf 134702591025301) (lf 1144031961552699459) (lf 1062963868517204048) (lf 134702591025301)) (node (lf 6510223437) (lf 9372026947921477763116) (lf 6510223437) (lf 6510223437)) (node (lf 9372026984762366017710) (lf 1130500274499485732) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 86441664369572064459407374) (lf 878288799225069596) (lf 882787996242837526) (lf 86441664369572064459407374)) (node (lf 12953526425) (lf 7822284261949826400280) (lf 12953526425) (lf 12953526425)) (node (lf 48934106603593) (lf 864791189114060854) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577880247) (lf 1130517868027969592) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 204809) (lf 3490077) (lf 6789068426640514777096) (lf 204809)) (node (lf 15772016811) (lf 1080958476085649452) (lf 8781478932684030279718) (lf 15772016811)) (node (lf 1614019) (lf 1144000075715411996) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 792718755695558664) (lf 876645) (lf 876645))) (node (node (lf 663601) (lf 3178833) (lf 7305586270103599759372) (lf 663601)) (node (lf 7583703087) (lf 1080969474624847936) (lf 8707755016679445807160) (lf 7583703087)) (node (lf 936859236700815496) (lf 1144001175227039774) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7584161893) (lf 1130531059349127182) (lf 7584161893) (lf 7584161893))) (node (node (lf 7896026205551489900678) (lf 3441021) (lf 1071934784022446094) (lf 7896026205551489900678)) (node (lf 65424633159703) (lf 7895909108658213191704) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916691) (lf 7822284274044454305838) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107241) (lf 1071946881670430756) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 532509) (lf 85767007789084) (lf 6789149506826970382372) (lf 532509)) (node (lf 1564851) (lf 8265096191712208519192) (lf 1564851) (lf 1564851)) (node (lf 761939) (lf 8855446061760190873654) (lf 761939) (lf 761939)) (node (lf 16577798329) (lf 107762542116932) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 11476770955) (lf 3391789) (lf 9002749773083725561864) (lf 11476770955)) (node (lf 97318390243469) (lf 1080959575597277230) (lf 1062940778773020710) (lf 97318390243469)) (node (lf 125358554259650) (lf 7895981169550786134046) (lf 125358554259650) (lf 125358554259650)) (node (lf 1925283) (lf 1130533257969762312) (lf 1925283) (lf 1925283))) (node (node (lf 83418980840614172431630340) (lf 3293529) (lf 9076590794773249785868) (lf 83418980840614172431630340)) (node (lf 131953275027628) (lf 1144024264971190339) (lf 8560181070686570725444) (lf 131953275027628)) (node (lf 59928820162573) (lf 7084360466799689891884) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584194661) (lf 1130511268542185492) (lf 7584194661) (lf 7584194661))) (node (node (lf 5972893705) (lf 734173610880778264) (lf 828743701202665492) (lf 5972893705)) (node (lf 135801968418983) (lf 6420241640352802766872) (lf 135801968418983) (lf 135801968418983)) (node (lf 117112149942421) (lf 9371909855430677545006) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175145137) (lf 1044926383417786406) (lf 16175145137) (lf 16175145137))) (node (node (lf 1351717) (lf 1144021518205829148) (lf 9002803831672416895012) (lf 1351717)) (node (lf 4094074925) (lf 7822131141761518780444) (lf 4094074925) (lf 4094074925)) (node (lf 2056415) (lf 9371900858127027437632) (lf 2056415) (lf 2056415)) (node (lf 69826975227999) (lf 1062958374113345606) (lf 69826975227999) (lf 69826975227999)))))) (node (node (node (node (node (lf 155655) (lf 1720444884026638398) (lf 114359611883600) (lf 155655)) (node (lf 98967590576290) (lf 878297595452440606) (lf 828752497295687716) (lf 98967590576290)) (node (lf 499741) (lf 6420241642551826022428) (lf 499741) (lf 499741)) (node (lf 2056395) (lf 9371954901322555981888) (lf 2056395) (lf 2056395))) (node (node (lf 1155085) (lf 3408175) (lf 747672310840082440) (lf 1155085)) (node (lf 103915460010125) (lf 864790088998453300) (lf 8781713119864653971494) (lf 103915460010125)) (node (lf 12027736550504384708614) (lf 6715398556030482104350) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876069) (lf 1107970729612066824) (lf 1876069) (lf 1876069))) (node (node (lf 99516339626131) (lf 3490139) (lf 7305793435686459179020) (lf 99516339626131)) (node (lf 3691421747) (lf 117660831105100) (lf 8560226106682844512324) (lf 3691421747)) (node (lf 100344827885064449117683724) (lf 8264952087519248678956) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 110016382146554406048989228) (lf 1044920335634071572) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 101715094462601) (lf 810737553325326360) (lf 8560172037099036901396) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 8855211858086892765208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364932) (lf 7822239241346715402292) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577896691) (lf 1130534359494672422) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1409392645) (lf 3195139) (lf 138005084799064) (lf 1409392645)) (node (lf 2617548809) (lf 963877533244899358) (lf 8707800041680603316260) (lf 2617548809)) (node (lf 8523341871) (lf 9371729701549977747484) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 1080981565829988428) (lf 14832803997) (lf 14832803997))) (node (node (lf 96217938911371) (lf 3522875) (lf 828737104132898824) (lf 96217938911371)) (node (lf 91277957943850287122169894) (lf 100060658950198) (lf 9002893910262034235440) (lf 91277957943850287122169894)) (node (lf 44535120453641) (lf 8855247890182446678046) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 1130512367516958732) (lf 15906676901) (lf 15906676901))) (node (node (lf 47830836371463) (lf 3309929) (lf 6125057700878335901710) (lf 47830836371463)) (node (lf 64324987297813) (lf 1080980469741125716) (lf 9076734941847163109446) (lf 64324987297813)) (node (lf 1071978771065159878) (lf 963864884029259820) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16175194343) (lf 137998776336406) (lf 16175194343) (lf 16175194343))) (node (node (lf 6241361941) (lf 1008895936929988632) (lf 9076545764274534137878) (lf 6241361941)) (node (lf 4362543129) (lf 8855247886883911794712) (lf 4362543129) (lf 4362543129)) (node (lf 103367511405016791359471638) (lf 1080962874132234292) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16443416757) (lf 1130533260654116912) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11208302727) (lf 3408145) (lf 6124949611188743929864) (lf 11208302727)) (node (lf 7046832137) (lf 94568939356204) (lf 7674638259462424887334) (lf 7046832137)) (node (lf 106115691389105) (lf 7896071240443822080028) (lf 106115691389105) (lf 106115691389105)) (node (lf 2089183) (lf 1130480481410842632) (lf 2089183) (lf 2089183))) (node (node (lf 663567) (lf 3260743) (lf 8560226073697495678984) (lf 663567)) (node (lf 8781505959783715618958) (lf 954868685058244672) (lf 8707908134668730171440) (lf 8781505959783715618958)) (node (lf 114912455614661) (lf 9371810767442782191646) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 747682759824424974) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615985488019) (lf 3211639) (lf 9002803819577788989454) (lf 100615985488019)) (node (lf 9002857885867424759956) (lf 1144037461594194016) (lf 9076861048134287851600) (lf 9002857885867424759956)) (node (lf 7584096337) (lf 8264952088618760306734) (lf 7584096337) (lf 7584096337)) (node (lf 62129856913489) (lf 891802896575283236) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 8191210140077751713934) (lf 810737553593761820) (lf 9002902903167637831702) (lf 8191210140077751713934)) (node (lf 516147) (lf 900803493458673688) (lf 516147) (lf 516147)) (node (lf 53332287332425) (lf 9371810780636921724982) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577781943) (lf 1062950677531951160) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10201669766) (lf 3473695) (lf 675614716802023432) (lf 10201669766)) (node (lf 59926672416805) (lf 864786796906020910) (lf 882796792335859750) (lf 59926672416805)) (node (lf 46734412161093) (lf 9371909845535072895004) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 1130511267736879112) (lf 1892581) (lf 1892581))) (node (node (lf 12013707411) (lf 3490133) (lf 7674584201973245181964) (lf 12013707411)) (node (lf 62126769446957) (lf 1144021520621748288) (lf 8781587028970692018232) (lf 62126769446957)) (node (lf 5167996939) (lf 8265105202209998159902) (lf 5167996939) (lf 5167996939)) (node (lf 16175145189) (lf 1130537656418992142) (lf 16175145189) (lf 16175145189))) (node (node (lf 1677910025) (lf 3383707) (lf 7305649324896429572116) (lf 1677910025)) (node (lf 93696104730989123407757334) (lf 6420178589958019465240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327403610181) (lf 7822320302841473335342) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192074417) (lf 1130500274633703462) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6510092313) (lf 963859940924637212) (lf 8560036937906308562980) (lf 6510092313)) (node (lf 1466523) (lf 9371909843336049639448) (lf 1466523) (lf 1466523)) (node (lf 778267) (lf 8265042170506912530496) (lf 778267) (lf 778267)) (node (lf 135256306679992) (lf 1130533261996294212) (lf 135256306679992) (lf 135256306679992))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9408965512754617893054) (lf 1062963871671484496) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 864780749256523806) (lf 7305793448880598712356) (lf 1368103)) (node (lf 12685058221) (lf 774704902915325980) (lf 12685058221) (lf 12685058221)) (node (lf 6510321749) (lf 1080973869248512072) (lf 6510321749) (lf 6510321749))) (node (node (lf 5167620109) (lf 3473717) (lf 6789194527430081380360) (lf 5167620109)) (node (lf 8707709976289488486564) (lf 963869282075697204) (lf 7674674293757002055728) (lf 8707709976289488486564)) (node (lf 118210990497927) (lf 7822203200455068467230) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 1130484879725854732) (lf 7047258149) (lf 7047258149))) (node (node (lf 117108525703317) (lf 3440993) (lf 891789697939456012) (lf 117108525703317)) (node (lf 16308936883) (lf 131952334995532) (lf 1062957271447437380) (lf 16308936883)) (node (lf 14027415751) (lf 8264961094718503436332) (lf 14027415751) (lf 14027415751)) (node (lf 1080994218402152620) (lf 1130534358286712852) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 828746454143238280) (lf 864780748853870616) (lf 9076861015148939018260) (lf 828746454143238280)) (node (lf 9076653869361651826838) (lf 7084333434206809341976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 7379562419573154644020) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880243) (lf 1130504673351368752) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 1130533264412213352) (lf 4630814725)) (node (lf 7046832167) (lf 1080953531370700830) (lf 1044925280483475492) (lf 7046832167)) (node (lf 12953575583) (lf 8264952078723155656732) (lf 12953575583) (lf 12953575583)) (node (lf 8523620447) (lf 1144046255204073548) (lf 8523620447) (lf 8523620447))) (node (node (lf 10671480967) (lf 3473729) (lf 9076626821371245559816) (lf 10671480967)) (node (lf 97318524510375) (lf 1008906383028650038) (lf 8707755012281399296048) (lf 97318524510375)) (node (lf 48933703852101) (lf 819741998700740638) (lf 48933703852101) (lf 48933703852101)) (node (lf 9003074085041038983332) (lf 137998105247756) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 84023517546408279848181778) (lf 3162479) (lf 7305649321597894688782) (lf 84023517546408279848181778)) (node (lf 93091568025196665124454420) (lf 1144030866671910996) (lf 8707908146763358076998) (lf 93091568025196665124454420)) (node (lf 1071978771065127054) (lf 8855392013067104190508) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175194287) (lf 1130533258909286422) (lf 16175194287) (lf 16175194287))) (node (node (lf 846763051944411276) (lf 1080947480969371672) (lf 9076590800270807924758) (lf 846763051944411276)) (node (lf 12416639157) (lf 819738700165857304) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951430) (lf 8855392017465150701620) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975260727) (lf 1107982275759226928) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 13355835527) (lf 3277077) (lf 8707493781512778776584) (lf 13355835527)) (node (lf 3154485291) (lf 963864884029186092) (lf 9002803832771928522790) (lf 3154485291)) (node (lf 12953559217) (lf 7896107269240841109532) (lf 12953559217) (lf 12953559217)) (node (lf 6510338137) (lf 1130484879457419272) (lf 6510338137) (lf 6510338137))) (node (node (lf 5435924489) (lf 3293515) (lf 1071931485487562760) (lf 5435924489)) (node (lf 3288719405) (lf 963875884313002048) (lf 9076861030542101807152) (lf 3288719405)) (node (lf 114912455614601) (lf 8265042151815214858270) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 828747553117241358) (lf 16040911015) (lf 16040911015))) (node (node (lf 118208171532423) (lf 3342711) (lf 882783598196326414) (lf 118208171532423)) (node (lf 1499191) (lf 1144046259834699888) (lf 1071986461069115480) (lf 1499191)) (node (lf 16175079633) (lf 7822239238048180518958) (lf 16175079633) (lf 16175079633)) (node (lf 62129722695729) (lf 1130517866685792292) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 253977) (lf 864776894657355804) (lf 1062931982679998486) (lf 253977)) (node (lf 417819) (lf 9371846792941266337816) (lf 417819) (lf 417819)) (node (lf 12691792317210438565960) (lf 1080963973643862070) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204310192311) (lf 1130537659237564472) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 109961364447366) (lf 3162407) (lf 6493992579054663139336) (lf 109961364447366)) (node (lf 90673421184014633310388236) (lf 95662612439086) (lf 8560181054193896308774) (lf 90673421184014633310388236)) (node (lf 97926090784102505085681668) (lf 6420241643651337650206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876131) (lf 1130517864806744072) (lf 1876131) (lf 1876131))) (node (node (lf 7748434236364146507923) (lf 3424599) (lf 6789149493632830849036) (lf 7748434236364146507923)) (node (lf 925745) (lf 963880282359513160) (lf 1107986671322464312) (lf 925745)) (node (lf 44535388921925) (lf 9371954882630858309662) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960523) (lf 747682760227078164) (lf 7449960523) (lf 7449960523))) (node (node (lf 48932092846103) (lf 3506559) (lf 7231916391796985692180) (lf 48932092846103)) (node (lf 135802102669491) (lf 7379409281792660979736) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632900) (lf 963865983540887598) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175177961) (lf 1130511269750145062) (lf 16175177961) (lf 16175177961))) (node (node (lf 319523) (lf 1008892084880957468) (lf 7231916400593078714404) (lf 319523)) (node (lf 2056347) (lf 6346391615862070296604) (lf 2056347) (lf 2056347)) (node (lf 1827037) (lf 963875879145537600) (lf 1827037) (lf 1827037)) (node (lf 7852630077) (lf 936857579513495579) (lf 7852630077) (lf 7852630077))))) (node (node (node (node (lf 1597575) (lf 17114734785) (lf 1130537660848177232) (lf 1597575)) (node (lf 127005875364007) (lf 900806791725080606) (lf 7674737337554715590692) (lf 127005875364007)) (node (lf 4362592311) (lf 9371720694350722990108) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 8855392028460266979400) (lf 6241820749) (lf 6241820749))) (node (node (lf 10470137994) (lf 3424567) (lf 792708307113869320) (lf 10470137994)) (node (lf 8707709976289488437388) (lf 1008913530995081268) (lf 8781478938181588418608) (lf 8707709976289488437388)) (node (lf 8486466154191170060422) (lf 9371729702649489375262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 1130494775330652172) (lf 7852564517) (lf 7852564517))) (node (node (lf 954848893111279762) (lf 3162467) (lf 1062926485121859596) (lf 954848893111279762)) (node (lf 1482805) (lf 139646433067075) (lf 9003056050843736145988) (lf 1482805)) (node (lf 16040730823) (lf 7822284272944942678060) (lf 16040730823) (lf 16040730823)) (node (lf 131957302001836) (lf 747682760361295894) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 253979) (lf 900827138058944536) (lf 7674584207470803320854) (lf 253979)) (node (lf 3825655861) (lf 7895990173451506008088) (lf 3825655861) (lf 3825655861)) (node (lf 52232775720983) (lf 8265006135112823734324) (lf 52232775720983) (lf 52232775720983)) (node (lf 7852679253) (lf 1130512369932877872) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 1130534364192292972) (lf 4764803079)) (node (lf 3825606693) (lf 1144001175226966046) (lf 8781695104366632828964) (lf 3825606693)) (node (lf 17114325175) (lf 7379517370382741323804) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 9371954912317672259668) (lf 8523603999) (lf 8523603999))) (node (node (lf 1006739465) (lf 3195205) (lf 8560172030501967134728) (lf 1006739465)) (node (lf 105015240155279) (lf 1080971125167358006) (lf 8560226095687728234544) (lf 105015240155279)) (node (lf 48933166948361) (lf 8855256897381701435422) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 1130533258238197772) (lf 7047274567) (lf 7047274567))) (node (node (lf 100615582834835) (lf 3408241) (lf 8707601871202370748430) (lf 100615582834835)) (node (lf 103916265447589) (lf 1080981569252753494) (lf 9076861042636729712710) (lf 103916265447589)) (node (lf 62127843418185) (lf 9371909854331165917228) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773452463) (lf 747687708499165220) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8117414155484147122316) (lf 1144021517937393688) (lf 8707691947592964833302) (lf 8117414155484147122316)) (node (lf 106115288703129) (lf 9371765728147973521432) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108007568553853078) (lf 8855446060660679245876) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13798700558169410289718) (lf 891813891691561016) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 7305658333200028598407) (lf 3391773) (lf 639585919782993928) (lf 7305658333200028598407)) (node (lf 11611234443) (lf 1008900880973979692) (lf 828753596807315494) (lf 11611234443)) (node (lf 581699) (lf 963856087936237596) (lf 581699) (lf 581699)) (node (lf 15101305041) (lf 1130493675550572552) (lf 15101305041) (lf 15101305041))) (node (node (lf 401417) (lf 3457357) (lf 9076861008551869251592) (lf 401417)) (node (lf 7583703087) (lf 1008911880586788928) (lf 7674737348549831868472) (lf 7583703087)) (node (lf 128106595131529) (lf 963857187447865374) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 1130517865209397262) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7895918115861830975622) (lf 3375485) (lf 8560181040999756775438) (lf 7895918115861830975622)) (node (lf 30239992635415) (lf 7084252369413516525592) (lf 9076870070726705397868) (lf 30239992635415)) (node (lf 5839167571) (lf 9371765740242601426990) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510795824) (lf 1130531060825522212) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 794655) (lf 900809546141335580) (lf 9076861016248450646038) (lf 794655)) (node (lf 1548459) (lf 1080947480969445400) (lf 1548459) (lf 1548459)) (node (lf 12691792317210438467608) (lf 9371900852629469298742) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577896633) (lf 936856485035114564) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2885804043) (lf 3522857) (lf 738665111585325064) (lf 2885804043)) (node (lf 97318390292621) (lf 1008901980485607470) (lf 9002947947960004640806) (lf 97318390292621)) (node (lf 116561655931074) (lf 7379472335485979164702) (lf 116561655931074) (lf 116561655931074)) (node (lf 1892515) (lf 1044920334828765192) (lf 1892515) (lf 1892515))) (node (node (lf 46732801187861) (lf 3178841) (lf 792710506137124876) (lf 46732801187861)) (node (lf 132504104607919) (lf 1080973869248479267) (lf 9076861034940148318264) (lf 132504104607919)) (node (lf 59928551710733) (lf 8264925065921484406828) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 1130500273425743892) (lf 1941613) (lf 1941613))) (node (node (lf 48929945329673) (lf 734172511369134104) (lf 8560081965106489327636) (lf 48929945329673)) (node (lf 135802102669479) (lf 8264852997332330070040) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726246480931749908) (lf 9371900848231422787630) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175177905) (lf 1130517866820010022) (lf 16175177905) (lf 16175177905))) (node (node (lf 1368227) (lf 1080971123422527516) (lf 8560081973902582349860) (lf 1368227)) (node (lf 4362575917) (lf 7084261378811794538524) (lf 4362575917) (lf 4362575917)) (node (lf 1810587) (lf 7896161332227578953792) (lf 1810587) (lf 1810587)) (node (lf 208914457788476) (lf 138001997561926) (lf 208914457788476) (lf 208914457788476))))) (node (node (node (node (lf 1335443) (lf 1843393) (lf 129749620555803) (lf 1335443)) (node (lf 1035927981061849222) (lf 954852741804097566) (lf 9002902910864219226148) (lf 1035927981061849222)) (node (lf 4228309039) (lf 7822203199355556839452) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 1008922871206674508) (lf 6241755165) (lf 6241755165))) (node (node (lf 1171471) (lf 3277113) (lf 9002803816279254106120) (lf 1171471)) (node (lf 61026184060943) (lf 1144013269854871604) (lf 7674728336952530599984) (lf 61026184060943)) (node (lf 57729259987013) (lf 810734799445983262) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 1130504670935449612) (lf 15638241477) (lf 15638241477))) (node (node (lf 30238650343447) (lf 3178857) (lf 6051198666989325418510) (lf 30238650343447)) (node (lf 64324987412501) (lf 963886881576763476) (lf 936857580050448454) (lf 64324987412501)) (node (lf 16040681671) (lf 9371810775139363586092) (lf 16040681671) (lf 16040681671)) (node (lf 69826438324271) (lf 1130504671606538262) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1269899) (lf 954852741401444376) (lf 6789149499130388987926) (lf 1269899)) (node (lf 3825655833) (lf 6715425574329711493144) (lf 3825655833) (lf 3825655833)) (node (lf 65426780905495) (lf 8265042163909842763828) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662549) (lf 138000521166896) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4764917767) (lf 3162383) (lf 1130538762238869612) (lf 4764917767)) (node (lf 7046897701) (lf 810742501865848876) (lf 9076861023945032040484) (lf 7046897701)) (node (lf 9371810785588483047582) (lf 9371765730346996776988) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321375) (lf 9372026976508780085344) (lf 15101321375) (lf 15101321375))) (node (node (lf 122889) (lf 3342661) (lf 891787498916200456) (lf 122889)) (node (lf 7010555477762724118670) (lf 105558217064483) (lf 1062946276331159600) (lf 7010555477762724118670)) (node (lf 57729796874249) (lf 7822284265248361283614) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798663) (lf 1130538755796418572) (lf 7986798663) (lf 7986798663))) (node (node (lf 118208171548823) (lf 3195253) (lf 6789194530728616263694) (lf 118208171548823)) (node (lf 103915996881045) (lf 1144031966183538774) (lf 1098992666073038928) (lf 103915996881045)) (node (lf 7583965261) (lf 6715425586424339398702) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 828752501791981604) (lf 1974385) (lf 1974385))) (node (node (lf 855771350710796430) (lf 774708756574732316) (lf 8560172038198548529174) (lf 855771350710796430)) (node (lf 864792845495992472) (lf 7896071238244798824472) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 48934106603545) (lf 7822284278442500816950) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783975) (lf 101165472350264) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4899151881) (lf 3522845) (lf 666607517547266056) (lf 4899151881)) (node (lf 8633859947400709554314) (lf 1080971124496269356) (lf 9002839861568947552294) (lf 8633859947400709554314)) (node (lf 1630403) (lf 8265096193911231774748) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 1130500272620437512) (lf 942181) (lf 942181))) (node (node (lf 10035389090457404407816) (lf 3244369) (lf 675616915825278988) (lf 10035389090457404407816)) (node (lf 4362477613) (lf 1080969471201927232) (lf 9002902921859335503928) (lf 4362477613)) (node (lf 1044945627757707400) (lf 7896161313535881281566) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584161865) (lf 1062934733740933134) (lf 7584161865) (lf 7584161865))) (node (node (lf 7896026205551422750854) (lf 3473789) (lf 8707908115977032499214) (lf 7896026205551422750854)) (node (lf 93694038668630720082395158) (lf 8264843990133075312664) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309215443) (lf 7896071250339426730030) (lf 16309215443) (lf 16309215443)) (node (lf 16175194349) (lf 1130534359360454692) (lf 16175194349) (lf 16175194349))) (node (node (lf 794653) (lf 107212853313564) (lf 7231871364596804927524) (lf 794653)) (node (lf 1564843) (lf 8855392002071987912728) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 9371954895824997842998) (lf 761931) (lf 761931)) (node (lf 2007273) (lf 138001863344196) (lf 2007273) (lf 2007273)))) (node (node (node (lf 13624254603) (lf 3440941) (lf 6494001586253917896712) (lf 13624254603)) (node (lf 130304007577765) (lf 1080971124630487086) (lf 1107976775717814310) (lf 130304007577765)) (node (lf 1630279) (lf 8264916051025648255006) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 1071941932593037320) (lf 1990851) (lf 1990851))) (node (node (lf 83418980840616371656237060) (lf 3359067) (lf 7231952416195958210572) (lf 83418980840616371656237060)) (node (lf 1080969475564880044) (lf 1144024269602144328) (lf 8707755023276515573828) (lf 1080969475564880044)) (node (lf 59929625468997) (lf 7379508371979579588652) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584194637) (lf 1130512368053829652) (lf 7584194637) (lf 7584194637))) (node (node (lf 5973155865) (lf 711652308504789016) (lf 8707691946493453205524) (lf 5973155865)) (node (lf 135801968418967) (lf 7084324427007554584600) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470319253) (lf 8855446057362144362542) (lf 134704470319253) (lf 134704470319253)) (node (lf 132506789224625) (lf 1130531060959739942) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3557138469) (lf 774708756708950046) (lf 9076590807967389319204) (lf 3557138469)) (node (lf 4094074909) (lf 7895918118056491204636) (lf 4094074909) (lf 4094074909)) (node (lf 1826971) (lf 8265105220901695832128) (lf 1826971) (lf 1826971)) (node (lf 69826975227967) (lf 1130533262130511942) (lf 69826975227967) (lf 69826975227967)))))))
set_option maxRecDepth 524288 in
private def p38656 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a249138285013152fe05f9130a97b242449354bba83a247aa5cc4550d2a159c23954b78ace48aa2dbc45f099611ea2dac5b50bf216daa5ac4cb00d552ce2ac85b2a96315a423954af871e52bc098537b88ba4dea096c457090a04b4a57c34d118d52b60b6859b17950e3e35f859f09090e361c683dd071d52ae01c81bb025921064a48840869b24cc4294349869a0f541a454a98c8212242d754a78c46529631c8658a76701549d954a3827e19142d954a1821e189c2c5549f87f6101467e549d80ce0576008809882b3057400981588f6b1ad434587850dc2247c4a989450f69081e0fa8206a9370e941cb83a117551c5e31186588e271c5c3348712a9331874048940f0e0a09c4a4bc95f110324ec44054958a5e149c04180b4a927093c15554918afa182aa47c6f10e7952361ec83d30c7e07121b9c0a900450dbe1b9836f07e1522e0489114844310d421c8220a90b52145e181d516f152263809368a90f521c4c781d512f9521e0e781e3141d52160e781e31989520e2198386a90303940ab547f8cce19a439e547da5c64b9c3a092e4a8f751ec0e781e5192551ee5cc947983ae2d9aa37c5fd0a514dde9bb82aa90fb51bc43e526b8d6e1ae4935547781ca0462a3ac07b016951ce320860aa8e301ec04c542387a2508c4ab546f92b625a2a36c10928a551aea358be903ae2de2a35c1cf03ca33b2a34c1f728cf1b4c1105409a812076c5b081c916f11436216850ca8c717bca3154658c761964a31c5f30a4d11f622e862308f951860f2898e838719240e15457a80e515aa2fc625282551764b888a787a222cc453545b86c651664b5889792a2225aa2bd45516be07245bb5455839e076c60054538c4e4d6aa28d44f28a207a40eb8b6ca8a3513c5bb81d51781513e0e781e503c6330aa26c81b10261cf49ddc439277506d60cc81b4901b2034216873ca80b5014a25c1e903ca077c5ab54498c7e1962a23d44703c607540ee8b50a88f511c5ab81c916d9511e0e781db17ed511603d8096a887067c0cc8096a883230c49fc955127d50fe0fc8257004550f62168452904b20944608482a877005434254398d82120e22b8482a86f0c2c1f8543583ee1b3c342482f90e620bc4648486a86718ec29454318d9e011c10e542f84aa0afaa16cfcf06423c42a15c56f28532574472c95111c9509e34287eb0f1a182aa12cc69039233b2a11c9671141508620c8444a83f184c3f8447188aa11c2240c457090150764a988c0a83707740ed8bc2a1eb032c06c80d721e9506602180490a51505e2a387548f131fac3c4541588aa1a342588470a82718ec32c47898f12182aa08c255010202d29bec43526f9503e20287050fed177e0cd81c28a1b095417982c48a0f141c2ef850ca81b183c2e38652a817187437f9368a8132d840e78c02a80f07940ef81d716a15016a028b5f03ba2f02a02c1db03c63122a01c1f50d560cec106406f808a01ba414c5190b61209e0078829104d500603f8098a7ff4d8448553a185e64e829ebc00900024f5a9fec43b101d4fee35086eaa7f307dc10e458183ee16029fbc1f70daa08722c0c375043d15ee2bd85810c154fd6364821ea7e707dc364821c86270c4c1f853f18f4e1f9a9f7c45f099a1b1c24b48fb86160e22415c82b11f617529f6c0e502b5203e3f4880e913f24cc44f53eb85664fa60fb8218a7cf117423e53e588ba4f8e0fa802292831a9423e4893800e0004449484d92aa2132497c953125d16ae41789408a2b143c28a85ab0c154f867728ee30c154f7e3568478a7bb242445e53db8efe0c02449c0fd112617525e4c569179121b607383f0906720cc4364085833e02129ecc2b1055e0fc29ebc5d5275611ca9eac92527a724cc47d53d18a32145c16253cf8fd2088436786d3101d4f36369821ea79707dc11053c981d605529e3c0e502a92176312885ca78b02cc16253c3882606ca9e0c10900454efe0828022a77b02cc12a82c48367189c0d953bb8c92066c05981c4a77307dc36a8220a76f189c0878590a75f06649d753a99266213a495c9491255224e9d4884c907b20f444953b592aa22da9d9c6d5043d4ec64958949117123ae4b388ea91e7256c43e48ef922a23ca41bc83711dd226e479891511354ebe20681b4a75b17549d5c8b72753255447c4859911a254442c53a7916e255449053a592721d5a9c6c88d12a225724b2c2550581256641d8960906b25643808835126e1d6a49cc96512ce24d241cc8391271100e201938ca7474d844ab53a18816114a9cfc3b726bd4e761c8939b87ca0b229ccc1f903f60fc29cbc255052521be437895311694dfe20b937e90af256c42b5395a70a1112445c95b11154e4e23084630c154e462ab85a4a6cf4d9c3ad538f8e0209c29c6c62127171c043fb538986164e1e12a840f07e14e169b288aca7072fe45b78c9d27031044086935a96b3078c0ee8b58a6ff0c1c1b1537d833604f40e1537b8d5211ea9bcc971088a22c641e88b0922f209448b8664a6ef4dcc4035375828206429b9c96d111324ec4445371855624d4442c96711094dbe0728022a6db066c0e2536b8ab2162a9b4c7570fee4d9e49b936592b62562430c96710c14d8e4b78869922a21a29b0c96712c94d7e2048452a6bb25944b388aa90bb104c0da483b907621720d9c199021e06ca9adc1990365) (ReplayFast.packedGroup 6 0x478ca569169242e41d448c9197030e54e248cc47909521adc22b859b090a23044638953126623dc42985d5123215ac1ae952aaa7341d4a9bc04500cd54d6a56916908f2485c83a804729ae48b491184a90b32532c460895311ee17542b595338fc248aaa98c64327f952b6a56951fa3c611e4a72c233240952b690b8479240a488c25491690d6e115c83a81f7008e547c8cb80e30b3652b4242922d118e1b4ca72551fa0ea011c90b8479244612a48b493cd245a1664a6588c112a623dc2ea85650ad615a491592112a231aa49f354f588f24814a7594ed8466478aa72c93310a6539448c54eba0ea53060238066a95f011c03553cd83ee0e149e654ad88ae52ba935c827118541d623c9075046a478c0fb8249240a547c8f98f4d24d6546c02a86d52766465c10e8371056644c491184c102da52b4a6081bf037612245b754c1a95a41d423c8249240a08d48f1926b00aa535c91692232a36465c0b6859d2a3e47cc0fb86d5043a0acc89893b306e23d34a8854ada0ea11e41249205046a478c93581f7076a4eca935d4ad24d611e483a823523c607dc12492052a3e47cca6b85b506ea5302935c47920ea08d48f1804d24d653d2a56d4ad2a3e47cc23c9075046a478c02881f7049248141ba94eb043152b623c9075046a478ca7694acaa1707dc1bb86d3043552b68cb847920ea485c256823523c607dc12492052a3e47cc36c94d7245a167c91184e1295a0ed410c82b10566542aa97c1f7043e08741b593d8a9af07dca6b552d921a238e4ad88e2a963115434694b08d771aec8f1552ba45a1f5c915552188ae5482a94c7890c1603b42b155278032046aa48c0e90c15160e2c1949088e7115423954c18b02086436782b30a55519e02881f7070a519a935d51f23e611e4a60926aaa4b1adc241551b83ee546aa91c0ab004554862cd8484aa3f035c83a551d83ee0ddc9d9551b86ea4ecaa8ac07f0c15535e36994d6a44b1bcc305494f8de21c324a3c73b27f911e691287e508f124660718165026116460c4806c8a47148c305452f88be014c2d6849688f314bc2c8849908f22156024806a905f48ac9029169069216341928d8688f311e48f19205046241d223cc52f0b22126423c805500d511e683a852f244a164424c845f244612dc908869f08f11aee1a793f4801b1aec37687b7128e253c4aa88a912322154332800d026114be912921708ae14bc018951b20ea0114023919723c61b0441792050fba1f8c911922d2456166c1ae9514aa331d9c375482fa42e14bca8d9075008e478c36081ef008644c402291970062115c91283512a321b0c3629229245a0a8c2cf882eaa3314bca8d9075008e478c022919706a2485c36081ef008644c401884570b2212649129223093a166ca8c921123e61a7c375876724520a8c41755158f0a1edca8a894aaa37485c2c884ab2445546629780470456478a494c955125114be2979216905f20bc109452f8b22488c24c84ab00d641d2295c52b0bf614baa8bc6950ada1e72a8ac933118e121aa7dc2690d261404a7854bf801604aa450c96711420f422c8c59129f6012483a804f297d03f62b4802d01f953ee91285910fca53eaa89c40f069553ee90b845700624814a7d8045008e010c8cb91e322620d44360922302de166c24288c71266214c0dd8132a9f7481483a94fb20ea53b602694be8cb7196c24154af8b3e0d54a574591a44a53b483a94b70b21543622a81790cbd52de268806a8b2353b483a92250fca019c902921702c201ac26b9223242216440c191692a26115c0fb86c9043e0d3c1c2922d0d7e166432f4591a42e01ac26b9211244605849029197007e166c2c894b70d7e1f6491654b788ae1214460950d12a648b447b87d5296e17522c8c34f06a21642a89d1e30fb2544a9fac1f7276525363e4838c91fb060c0364591a3c607dc9fa458d8b1a17c42c8465f8ad200b42ea88f911fa255448488b7129a11cc32f87b6aa2748b436080410b320d4ca65950d919224244a687b70f0a5432a88c1bf03762dd2a87c40b051954363ef922aaa17465c7a69131037e06ec66655098f9216d2a83c02b01c615a40d180f888f7117423d55058c4e06c2a81c6010bf616baa6cc8b712aa0104a6c5501805a15a40718473026222d4a7fc95310a153b6a769224a9fb18042d754fb8462478aa7cc45d08f153de14c8720a9db1f9490282310486478ca7691f2a9eb44c405b90e6a9e722dc2b4895511f21762a78c6ed0e0d070e0e19474a7e70acc9f954ef8cea19dc01154eda7e653ae15994bea9d31af424154e7828a06423dcc7b90d0953961a7821ea9c700dca6554e18c8e203a1c1c37d07060fc2a6fc4c90dd553764aa89190cc9536e0fb821e8b5716ac45e494592a62512a6cc8c32871535e1bb821ea9ab11540128472a7db06149f654d384ba0fc2a68c0252971533e0dd9130a99b1b242c054cb88ae1afc2cc8484a9930ad49f9526ba4d6532483a8049242e12a491154c9817e12b4898804f242d49ae01894c920ea012402280470086485c8cb91e324d644c422b80c523e608cc90292230b361214464890910e6249ca62c6e108a25312a64c0bf2262013411a91e2a98f10f432585dea98b07bc39f83010532084c1ae87db24590a06140827707e1530e9da88c2a97b2324a5e86e0904b209445a54c18022)) (q (ReplayFast.packedGroup 6 0x13eca0a4f4b81ca24724b3c5f90c0214a24adc63f26d9255631281b092a7031c06990d892a30114035494b929647dc11591e6929708cc12291da9293504c31d81a4928f14ac4a0c2b512771b3c9fc49338c9210f49b6491d82ae056c21a891b8c924db248ac1c918a1244e36a84969213031c06e9128920f1b1c24b4905a82618eca7a490382ca5402480d3932a5104b601f812c91ff05d4a8348e7880a526246fc1f7279d2366202938e91af1b0ca8c48d38e8a53ea1c7c457071d080e0f2945483db07b410141a9832a06a2236c45508d911be22a846e919f0e549bf41bd832e06f2109c1ef0425121622b8484890f115c24348b3896a52c244ec8b3113921de459887690d722cc435485f9166217a425c8b31095210e48a88429197245448948c9922a239a454c91511b120c6454883089d32424274400f9212003a460c909119122f649d88d6916f24ec4654875927621d2424c93b109122364a8888c905b256c41643d192b60f42452c95b11a5213e4b3884e912b259c44a48a39266252a129c94904a521e64a488de8ccb2474332485d923619922f6c9030bd9214648285ec909f23fc2f64843920e17b2416c9010bd913a646784e887a3228c1e8425390f2094a007c82d001d20c6418800e907f0664a82482f807653a2411c62528911e4e25594e28f0f07dca1846f5808250e235dc42d2741197e22e89408b0301442c045978d924fea2cac19910b903be0ce80ee8ac71fac3c9425f83f2097a10dc1f7043506be0cc81ae836306640d841b7833206da106c1f5041908260fa8208841707d4105447788ba11da297c7ed0de9125e22f8496862b07ec18a447988c6158a0e0c19b0381071e0cd81c6837f066c0df438580a24f321adc647128d0d5e368852e85630144a664297809a4fca141c0552771088622e93de843f00ec0209126843b0f941ef83888433008c33a821c8013002414b40738ab216ba004c073242e087c02091e303ee00ec8989075001201147a684790306061c9119169240a09149e691f3245a0a4415985990d9e08640a2813d292a51d42f7863b21ce06c40d18bff03ae318a0e2c135004501ce0398161052d01ce004807320ea011422f81c50daa125c0fb93b3028a01b20e2d1e300e641d4004847929ca04ae0c3806e80e7117c83a8009008a3d3403991e303ee1b5409580e50306008c24494810442192405481c4825741d4911807323c61b5409584790996484424c91690ad252c445b895511f217542c98283244648448b48569001241d423c86b50d6648b4914887328ce0e1439d882f0f0e1f42141c479296222f448489270daa07dc3469075001201147a68f4f0dc24ecc10e951b06f6481412291f3056a4f641419228852f41d4a9b800882571aec039d075001201140338479001241d40c394e4801311e4004920520ea465c095803f242e01cc01c91310daa0a4412291f28523011c0fb82b30439069e14883d7052d06962f9852c825741d400482b100e61264a5740f981e20632004d223232e05ac23c919701f201cc83a803f242e21cc916859d001201c424c84cb24221a349eb85672a650026039907503ee465c07c803f242e4ecc1a78047001221cc916859d031245a403584790d6a41d424c84cb0cbe484207cd19702d641d4039804700ce01cc83a81f7043e4ecc1a7804710e648b48cb859d08f206248b4883f296a4842039d197244605ac83a919723c601cca8f4077a9724eac2ec407380e600f4a62821e80e711e401e821f20ea210c265921108aa126491181ef1e9606248b480e30ad252c401688bd116a22ec48489531266249c4118851109e003ca8380f900e6439c0d081a7034a025403b91310256489c142822f23e504ae01e821f08f21ae423c90750996484434684990a4a48a403cc7410dc101de01e81bb295601e403b812b0b2e16541ab835b10a717b41e888a5120d210e83a803d10aa087a41fc4550d1a12d4a8042b188f24814a769075043e012422f81f70daa23049d9821d056a0acc15884970c8214b430087c90b650ac646081f7043e1b5483a8049043a0acc89882b105324ecc1a79223232e48140b7845f0996484441f922d07161674188802300e606ec09988531266210c052483f88f21a340fb821f0daa41d4024821d056a48a435982b322620abc14c93b3069e488c8cb816f1e9e3d341c182830dc2247c4a981bb107d0a0e23c873f0e82489c141844f060520fe41f8851297e0292a62c04900cd23064609204a96300b4a58421f843e465c83a8045298954ae2f794f58be614a210fd22302d6087aa75c6a529f1533e180938706054e262199388914b245445254c5843e48ae0b0806692331d243704873808e535a10fc91908f241d44398189240a53b483a891910e60624902821f118348ac8f9421fa0ea011c0fb8479242e1adc22b9223095224644398183232e166c24288c71266214c46086d3043e08741a782b3299e04ca460d075244611e490b84a9123221cc0c191970b361adc22b84851182254c47b85d7118e24cc4298189240a48b41aa81d7026548ae122847890e753ac23c9217244612a483a89190d6e115ca7a9539232e166c24288c9118224244a98873124e23dc2ea85652a5647cc033801302320cf4915868b298954ae1178478a9d753ac8f154ad86d60fc248cd2232a6a) (q (ReplayFast.packedGroup 6 0x4d1a15dc043057a4d5c8ce911d00d6126403d91d726a2002c81f903d007e166c35e84851182249c916935522721b249fc82bb01325114209828ea45b010c00592cf048a08bc11d92f7251248fc15e940326ae4d643a49498a33b002c06892cea333002c06292cea2774d5494491398d921a8489ad4db27f208349c4820aa23f1ab410650758816114c37ac3df0525002e37a9289008e002c47fc49900d5210626c877f0dd50e0e26a806a80170e0c8b086f525121e1c9ab8841266e20bc46193b5008e002c8c7806b11fe136426a935526a222cc98d49478d5a082a47fc84107061bd44a3928890831bd4944878726ae011c005918f00d6132c26884cf26364d449aa93470d661d1c34694ec8deb4d44420800b231e23fc9aa9075008a44b498d802d0ad2447c26c84d1268e4cdc37a88c3276a11cc23786870d3213ec91f911d224b09f4105511f92a241d647f935523ae41d44819336a0eb002c8c7935102ca038c420838322c21b04512c59b037604b247fd3511082002c8c783830d7208cc11492f7247e500c9ac856b11fe4cdc49d91d702ca2316a90859b105720ac463407581c601d401388c4927701140c3806691ff012403584cf1275231622b926b2a41210624c935110824d5425488c490834d4424c884126361274462c855266d210624c93b280174d4400591d7014b01140c18066807319042d7400b823a0e0c8b081bb11fe4d1c83a93370b6a166c005935509b252bc038928903124bdc1c6835121ce32ca005d075266e166c08e85b511fe4d1c1c19161037605ac01c84a90d6e548409688c5118e2304070800b10824f4c493911f09aa4c6c3469125226a439c0528a2516ea289c673829900ca0bf401180b9223a077c0498bfea26b19342eb51258e7e1b8288fd0e7199941d647f934712a701247624903809252da47fc383018e45821c1c04311fe4c6c89693550706449488e48ff808644cc24c907525ee240c94480670312061c8c7935123ae447c461895311764ea447f911d07064d5426893370d8254824a9d07525ee010c0338189231e4d442b4802d22661264459847326aa1a644a9923ea23f41d497b804300ce061c8eb93510312463c8998499276a213488f88ff2239240e83a92f722661264021829705220acc9aa86d527d21a3499b834f06ea475c4818066a25f19242ef4903807e11540c4918f26a2166c4815075a2661264021903f207a44bc91f895326aa0e0c83a8233223a4a2414882b30cce1b549f4820b041a4cdc185827b04ea0fc41c0842b23ae0c0401f854d09064f3c9a34953a26613643509347041609f44a95133808601aa897c23f044a4d5414b9288a25b135c035512580d613540699346a23f00b42b484730d3251c413e923ea0eb1ac435c829125113b16267806a870701ec1c1923f04fa02621c1c04300ce40f411f822925ee4a240c382b30705254e069911c9277458406393468cbb062403342bd857a24ea2a4d1990b3646721c1d3e928ea10d40e1421f801241d424c821f008e48b47618ec52a7244bc26884cb0daa44cc89a912d0d1a447c89294c127ea4fe414c8953121219444a082af227250e43598747031a1b8432e8549124a13e49e99137299a0a142ce809d070644ea88fc4cb225a134489a913309325304328911eaa73087c004847f0a561e1c4845521807e5482a9ac78529721edc45188baaa670ec4229511f82c244cc0c19431223d464e2cd9192aa531d4c3a391faaa3f0c2c1a155198da64fe2a83c0ef0045541649086e0aa031e9c3d293e6a9f717fc3048528a9eb1a6c4a74947808e251aa79c58527cd46560bf919291bb19c4386465d8d66197243cd22123290e0e0d583828cbb237443c892f12461c8432e86e0a9db22cca74d3a70dc1538e3d38586a71f4eec5cc512789f2505210fd075271e13449169127225e087c36094e2a9cb15a40b285d4a9c741d4268912f2266126400494e3224a166ca6694b50909538e00490752266194426b912d09a244bc24c804500ce05840c1911f0cb700b42b485d911f223dc9da941d0cb611caa66c65102d6175aa62c29905f94e3e9c7922d226552fe21b83f0a9630a6439f82fca8ab1144181538fa8aa48b48939135225e4e8410f90750932002432894b1224a05ac2cd938ea96b4f4c46354b1808a019c0c3823322554dfea65859926fd52ae352870ca9331a2c37054958d121d343705455801251540639126a8ab41d42658049093200249169135226644b4119912b00ce50e60c49439223d0cf619e8586a87319440ba9431a9e622ca9fdc6230b114fce3268820a7bf192c9b653cfa9863d360158f4ca79b1a5423953b9a3ea16748ff53b38d3e53e29d0c6b90d82486a9cec40d26b5489e21781bea0eb2154916912f12a24494899859b20ea489a919c02d297146762cf9232a33346642cc919ca71f12149bfc8c727a6175a91bc07f012d47ce18680eea0eb002491691f30092241c83a522d818e0022914c31101dd252e4a5920923ba08bc8f648258d6e2092910c59b0b3a48823c3c2b50f0d489e0048651120a3862911d4f908ee1aa42c552178c7e0702908c91f0dc148162c2937aa3e744bc2519132a3c7012448351978c96071a8b4cf471e92182a898c4332739439e32481c0a1b30d441a9919ca0eb44cc25d91349e9f1d4c3a592369e9b) (ReplayFast.packedGroup 6 0x101438e954f279a176c3fb936912ae031c44282aaa79b1c74403955912da031c9e655c185960b44229842d191556f612782d104e14e0e50a955503ba05840f48bf9199e18949c183a12b7956fe382861d0ff156f663b82e51026334c1fb841d088a22b49b28cc92b771874a0755b98c4a562aadbd49704e555fe1838de38f36553250ad57f2aaa55fc6f18161142a07740f48bf9199e104c9e186251992332c9ad93830c2e03c43cd83f5072656ccaa68963078e22c417584448ae723942b955b5842a520a384c70b0e121a1250cc41d10092856abf8de3142a2862aa8c3a1284128566f18a151026334a50ad57f142a07746f19551199e0584abf8bf927861894665938307ea332430b82cb083a56cc4b188b107421112aa8c1e92afd2856abf8de3142a28660f48cce942b378c50a881b19a128560b0957f1bc6286450a873f2b6a2fe420993c31992332c30b82f103d214fc66786252b324e0c1fa955126d21c6438e8c8b04aa02c416180472ac956d60ee957f9bc655fc5fc95b503be333aa99c42b2a6556d66f1881f197555fe6f1957f197556ce200879b0fe955fe6f1957f16de0794ad8c81f199d56be47785a4aaaf55643ab85e52aae24daacfd547199555fe1de86bb19163324abf8c9d0802102cacf82cb05f2334429f940b0e3a2054669559f8802114c2188cd3103a334429f82dd2b2f1c74a05557f876e0434ab8c19312a206326f1c1cf2ae255fc0ea8bb92b2a567c9e18de308262af455c86252b324d6c0868d8f2b5e37940a1819100921e6ca848dbb072e565aad7c79b0802378430b86351036204c3fa8de91bd6255c2149361100e201438c871d0f6635646dd8255016210cc10a82c8ab5b159c2d242ed87420bb422255ab8e3a201aad4c30b068d568e421896091d34e543fa483d907a23a2abfc1d52afd568622293850fed226e44d8362aaff55fcab881cf17720eec6c795a30f365682ad3d53b0a055696a2c8804ab470e4c1dd8d8f2b2e56866f193c32b3d565e18395970c325532acfc1c918815676088858a927324e43aa55998c4a5662acdc6ff0a0556662ca935b01260404011559781e203dc620841326b61894acac1d71bcd564e183954d880255343fa55918d5253e2ac7c6cf04355636312935aaaff55c40e781d52afd562e31d95898a9e1962abfd57f1771561e39782c0ab0b18f432c55838aba03baac0c227249555fe1da8dbaaafb0ef42295573aaf20a32ab8d571103e2054ab9557ba6ce1fc2ab9c1d71c3955c640f8e1b2ae21aecab9491583ae2452abcc6a7041955de16b82a6aaeb04341a355738c6e10a40eb8d6b0e3a0b74706853f2ab555c61de9560aadf15642d84e1b903e386aab6c4930d090d8610883609c37075c40e8e1aaad704441a35569809a008aab3c71d2ab155960288190a79f11e49e754df8cd6537aab1c53f281555860e7881f03ae2f32aafc9611196194aaaec053278d556e37f9559a74a201aaabc8a50a1155560ea81e316dd554e31f937caaa3334437f8cc8aa9f109c2148c8aaa9b4e34196554b8ab2161aaa4c3df051d551e089935aaa8b210c4b7554391ca15baaa0c4670b7a4c4aa9fc7b3100914862908502aa7b03dc0d448ef91de25baa9dc8a912c154e64af88bd0a1154be14682590e1953b60d19184a9bf19e4386535f88560eac9af54cda1d608f488254998c4a4ebaa39c625036950e621994ad05914f6e2b485d927a600b445d913aa7b3060ca4053ad82f215a401693ad08e5478e26891e2a79f046c0cc81ad0c154f3644482aaa6df012c9b753a781d2008a429c55710a5039e0738314a72f15b49e642bd809a0af29acc8a110f609c29abc7650dd54d5645089570fe508263558208a6a3112c1f853478d3e537a97bc6ad08f54b3e322936c8f171e2c18a52898d5a44d291fd3f92712536a8b0c6ab0682083288ec8ed0b41435e35693e6a07f0cec1064669a74e11c2291c69f09a653e2290c8bd10a1111e290852286d71a8419bc33904190a1e36386ea84bf0c2c1c5400b84be447400590d7207e40f40679347016e45841439355046a0924123824125124bdc967923f009a0acc9f493f906d60dc4333820d04160cdc13a83f0850f002c86b903f207a0a1c96782972512089c118923f25ee1a84106820b04f609d419883f1056e111c9ed42878016435c81f903d045a08e4944923f009a44e212fc00b21ae097c91f8227251208e4967824126aa0a5c8b0800b017e435a12fc00b21ae19a497b825f251208d411682868cd3002c86b824304920a1e967935504fa466212fc00b21ae40fc81e825f259e091c9aa9139009a03048b0425f850e09f410582070cce19a4198952f27b2004410d825f06e20fc2143c337050d4cde2b9931b91ca17b2935c6ab041948ce1858433071548b62f785b2a3af103c9cb519d827203ba8ccc6a10415463e2ac9472807b17e432c400b801600f289dc56908e5002e022800b259e40fc81e918f247e24ec97b8245045644ea8c7c23b044608dc9aa928905624bda15dd3a3100d0a1e1438206807b00f48cc9160807b475c9a8800b259e010c035806709320aec944803d233a4cdc2cd86c1090a230c46093b5124e08ac97b8189231e088c916923f26aa500c26b935924664c6a8cec00b259e134411793548577010c035800b259e0aec99b84cf01ba)))) (q (q (ReplayFast.packedGroup 6 0x117c7c88f9509be00fc41581890ad23bd2577c19d033e2bbc5788022abff061cafc49a39f3a00a47d0829b033a066c4d1815702aa0de4302819b1f3252a407949a39f3a06740cf8f1b13461174aff802303ee3d924d1c19d0bee18140cf8f91067a3bd42c4856902ca268c4cf8022867b06740cc85f70c0a045c19e8114abff00a47d0819d033e4f94afec2291e753e6624c84b529d63e422c8c2411e7500a614d819d033e00a4011867b0d361dbc38640299f3a53bc14d869b2bfa39740148f9509a21dbc3754029a9de0a6c34d80290932128c7cc4029abfa397474c81f51e7600a40fb8f6505361a6caff88b5044a3e342c88f9129721f8c7d545918bee181426b87e308f616442c555ff83ee3d9402086c103ea3cec0ce819b283a5484a6584851e363ebc2c9815f06f208947c655fd83ea3cec0fb82271ec953be0ce819f29dd19c633887149f333e643b886eaabf3032c72e55f7893a40829eec19b01e53a9605d8e48948f03547364a3d81b63aa251dc6ff1a1124b63d083468ecb24b49ee847085370f641f582932bf61d941ec83eb052606741f0819f1d4a57dc523829b058207dc011845d147657e4afe8eb90e8a297c51e877b1d6157f60cc808f138128eeafb81991382023c75a429babee0a6a10cc1f704310a6e51d95f30c1206742ff819f053607dc011845f0a6157deafe95f71d6957f613282691eb10a6eafe829f05363e12afec6090bfe17dc3028ec7053a4f82af9c19f033602d2752c3d907d60a4c7d295f31d311d961ec83eb05261d947d28e991d4a57ce79d826b033a067c52384fd0a023e647c8845d004607dc3378f6529f213541138e5c9d4b0f641f582932bf51d961ec83eb052657ccb0083e11d4a0afc752819d033e57fc1348a3b05ae57ecafa96030046296c3b295fcac0718242ff845f14be1d9429455fb833a067cafd5601abe60f641f582931d4a1474afe95ff9d2a088c1178e9123323ac2afec19d033e09a452395f909fa4f947ba8223001157ee10581f50cda008a523c19d033e291c5248022abf357e427e84f91d4157e675485011fad57d6afa823b045e3cdaafacf5504463df2af9c3d907d60a4c752819d033e3e04af9802303ea57d2af9c3d907d60a4c7528f812be657d61118f589d4b06740cf81f7004619b47528eb52bea082c7ac55f588ba3f9433686cf04ca292427d900f047640b43b282390dd6136473d4ea59d4a099c52495f92bea08ec75855f588ba099c52495f91d4213e4afa8ea8abf3099c22e850109fa3f5c11d8fe12beb1d9437f8a5e9d4b19b422e95f504d22924280820b1e8528f61ec83eb05263ad436c8e990f063a9451e55f584163a4251ece99045e3a5251dc19d033e28f451d80229d4b06740cf81f70046117475095f51d4a57de1338e90abeb07dc0ce819f004657ce336820a9d4b117c752849f0a9a2912415c5991056532a944c6d500aa4a2250ac1e9142957c6231845f0b6157be35286a30b0d57b60fc81f7057d020e313808300f6182c1ed81b4abd705240a78022abd3096c16255e7886a19140a885deabcb18b43178e02abc710d409e81beabc3191409f81c0abbf191409f85deab2b10d40a681be84e718042fd85b284df09cc1e1826eaaab027c2984a1583be075c5fb491583be2742079ca152aaa245450a80f3039e2ee2a9cc61d2a7256fa50ac91501e628540ea9594abbb04341a455dba0f648d411a91e8abb319e43d442c78c82125429842c3858e0f7c16155d78c8204e42d955d3821e20faab0c4112ac1571e3e0835aa81f1844aaf940e942b24540798a152b8e574c31294131a26572c6c795d72b763782aebcd1307fa257c440854f1bd21c041748de1012207fc13955d5ab461fdaae9c1d501e5574608e809f0379573e0878588ab9b050c0c855cb8c4a4e02ae4c96b1009571e0e481d51881386e04f8948922b03cc48a8e1aab8b1b4c10d55c3810e06ba70ac24f059e239a706c79b065932b62b080ee922b32b40798a15103e245420681b30e7e075c6918e150e02101417486191c1a20543fb8e1d12ae257c9b088812b6e09cc38c81ff1b3e04340d7935b0bde17cc2a994710a5938360488e0c999718dc21487b31995474e02693e8a2bf474c0dd915e8ae715cc4ae55c18e3a56de2148637100d56c62768084aac304340d754538dfe14ecaac538d8d4e082a9c1c61d0fed334e12793588f1b1e3423c4cd1a92e1fda667c2d12acd332e094880926c606f2656d56101e5322e450887b04d92fe602893e881e703cc6689383103a32ea447d38d065503ce50a8c77270632ec6458cd307261c0420283b3077a32b45b7830705c607fc0798329111e2234440895d199e09ca079c0f101e603d45fc8ccb081a514aacfc5090bca194aaa7c40d293303c40d74cd387723272667c7f70806021c3098bf92932333a645ca1518ee4e0c65d959f2a9e5704229842d0862322c669554fa70632ec50a8c7708123274171954eab3f0b2c50a8c770e0210149c18cbb2a9e327420495b10fee100c30686192b3e2fe2ad8c95f107222049c18cbb142a31dc1658701080a56c41398c770e021cfc2028cc90e2614fca05875b0e321b6411f881f0aa651f2aa7c701080a07fcaa7895f110209ccad8c0911991553e3fb86132b614f36380840508060234adb4c8b942a31dc645824f0e02) (q (ReplayFast.packedGroup 6 0x40e4a6888b5283a1e4c81e8117041a1f741a3411785363f5c8079021099a3ff426c8e7b093240fc7f2903929a222d4a0e8793207a22ec9e985670c0a17dc2c3836b022e3f1c0b082310baa3e042cd95f29d5307d481f8fe505363f5c807819d0bfe17dc302819f200e39ec26790211ffa582c81c85870ace583408b80650306008c79695f11d5158367eb900f0536401c73d90212c1640fc7f284cf1ffa1adc34681f5093206741ec83e7033e066c785802d227622d4a0e95211e5a0114011866d041a0d1c0c383af02a9582e14d8fd7201e401c73d84cf1ffa408481f8fe50d1a1264a018fc722c23c2c9d682330b32166c7c0903d2be70e1479650078db257cc7fe845f2c16401aaf9d03f00b21b6414d847f09bd52de02693dd856657ca81fd4b71fae403c14d84c71ffa135473d803709a640b435b9021093206742ff85f70c0a067c9ee8f5927ca1ab4b068f0b200e092402680511f8e3b7c79685b1207e166c03a90390b1615ac58d560da7ba3d643568fd7201e0a6c26a8e7b09a640b4124820d06723f1a9eecfd7201e0a6c26a8e7b09a63ad6120902c85370a6c9ee8eb51dbe013c021960c9d6b510c05c8eb4ac1b58447fe48d791ae14c214dc29b205a58347f293dd096a4082b06c29b205a067c0ce93e51eb2117401181f704523e0214dc29b00d639ea14dc29b2c1a3e0411682271f4a3d6413e95faac1b5834b09c45f2c1558367eb900f0a463f940cd960d1ff957de2508482853757dc7fe8fd7201e117c14d877f07d60f649f182950aa6207c18155f7833603ccafb96119cf612ac81055f7a25a57dc7f2560f8c1217fc14b94c90a61583625080f2ac1706740cf81f700aa008ab04c6090bfe067c0cd80b50572149a7ebcfd7296f510c75a4fd79fae033c73d4fd7817a3b7c2998609010e17fc0218fd705360ae41598f810a4e117c9f18f59045252dc81653e3833a067c9f1560780a254361ba93e8a7ef40fc10690158672162a803cf81046a40b27ebc19f0336010c05a4fd3845200227ddc621080e1fda7d7c761009239b27b2c05527ed22be44088ae9dab3b547b282471ef93b5611682351f41393600a80170d863932523c6f10d9e0f841f3869b148e50d43de838a9d2b1a6c3754d518f8216ba659ccb301463542745c0291d163a6406580b91cba010c7654e8b81ae03440628e4500863a2a736ce951cda127c25a8ff49d2b3f4c7f084a91fb939b67368ff893cb19b433780228ec31a9426a94f880532794014876103ea07dcafa476193ca1d84014819d0332067c0cd80230cda019c1758e9513aa07245094ea98b362c7a74ad4ef07b20f849cf9533041a536cafa4e6d893a406a4f2c9e50ec20a6c30483eb0bfe0f8434d877109b21bac36186c90d8e0b04af9853093cb27947368ea91d2a00a415e80bb1da939b601480d50052279474a82bd1cd93c0611d80089d2b27940fb8609033a17fc0cf80231d0f117c2934e83833a067c22e80229cdb032474549e59cda279401480d51d2a088c7484e7f8cfa1c52736c9e50ec200a414d80d51d2a1a9c1158067041a0eec74e49e59eea3aa4014819d033217dc302819f045e088c115900b00123eec0fa93e506d6500c0118fd71e0240542c7856d03462792523c1f71c9928f63ee85b28ec31d840148a3d148d393634d83e70c0a1bc434287e30fba158a51ec761147a00a2577c75d0e191d865778faf0ec200a414d83eb07b21a6c3b89007051a39b472294ef2c0e39a473f86bd033e06749f28e6500560fac1f080bb1ce63924af982c129b60d3c72687d91d0d393637584990b3254d474187e322c23984a868e4cac0f133437556038d36237437555ff8c1217fc29855fd8472090c79f500785361dc43894ea5875e0d1a3b0c29b0de21d8475290070d361c3aafcd5f9095612847ee55f99fa612dc7fa500795de3ebe0148eb1019a39da7d5c4df01e53e6628e82be9d4b0a6c378876107b20fac1468ea18d4e1c32577cea115de00a47528a47948e3912752c4c1097e401a750c029048e3a847c880289d432bbc014819d033e4f947508e451cca127c73485191d493a860cf819d27ca00a425c80cd1d4119e633c87149cdb035c0144aef9cda2bbc0658eac9cdb39cc577c029033a067c5778e6d1cca4f947c8c23b1ca939b61238028947b032c51e4aef8052091c5774117833a066408b4aef848a1a347228e61005608ec1178e551cb22bbc45994b91c9a45847414aefa9ae3a1c35a88b5276a507449086e10e921d4c73f8e6d0d9e160472895210a2e39a24d1c6f1286900a674c95f900523e844d18f8d15de07d411f8f3a95df00a47d08f9d13463a647c683d907c2114c0cc819b288e06740cc85f70c0a067c011845d0cda3e4411f8f3b041a2bbc77a8589034615a44f24aef88be3e5422e8f910bfe060c8b081111e3657c47d5859b0ace2c7a4d1cf9d00523e8474c829b033a06640cf89a31f322bbc7d795ff1e36580cb03887303123d9477a81a32bfa008c22f89eb0b363e52afec1f52bf9581eafc8e98ac0b117422f84deac073a640148fa113460a6c7ce8f992bfe17fc30285b103362bc624480f295df3e840ce85ff0c0a067c0cd87ab15de0ed40af85af08be580a577c7ab1f4206742ff8605033e3c6c2d9859d15de2bc4b01c02303ea07dcb00cf3b04523d92578c16108ba) (ReplayFast.packedGroup 6 0x291e017869908e528f602280e50306056a512c15f03191dc63b8870c8c131a6c3864591802e50ea1f3c7e508a50f860bb8bc88183131ca754075822e0f841f380750b2239340148ed5009a03022c8c6090b223e82304c24704723d52060c0c100eb0f9c03a8e8b1cba39dc7268f9081830f9c304824701823b6a304c3e71f4209043048f3a87cf0f9c304ce4d1d1517fe24684dc87cf01d41f38e5d1caa01d411b87e51cc10f9e1f38f3b0fca57f21f3c23d04721f947c643e1822e289451e83e7148e39b430494b70bee17fc30293e11c920f82523c6c912820ad400b8051148e086a724c0b71d710f9e2ff87190ec252dc30483e71c8b133429643e7a96e18242ff87190a610f863f28a3d0ec201d4a5b860507c23944028838529525324b0786090bfe4fbc29643e1947a1b24a5b86090bfe0f849fa821b056a14c21f0c11d07c20f9c3ec838a947b01d45ed87e51cb1289608b8bdb144a01d45788a3d00ea3914a5b8e489c8b01d472282851d31391605c8e44947b01d45788a3d1cf6013474a80b71cda3ac273dc07515e228f40cc93dd1d2a02dc7588285013928f6120807515e228f422e81f7033a067c011804d1d2a02dc7368e90947b09047a884c115e2584c0cd8faa944b01d45ed8a3d144a39ea51ece61147a39da72cce831caa39641128e609d331ddca2a4e6d8332067c74c4af19cda2bc473b45ab8b56545a74acedb04823b0a741ce83047a08c479b4e839ed2089c79f4e7b9f86090479f4a2584922892736ce6d1efa089c7aa4e6d846a090479b4af19cb208a472a4a3d847e092472a4a259cee08f47aa40759cf601d4754819b01e61d840fb80471d06584c7364773828a06323b0c7730d923a5203ac19b1d5203cc74e8e7b17b601d45128a3d050e2bc47b88f79094612747ba87611ed92bc62ff8e7b17b63a7403a8a25147a3aa4143819b01e60b2c30485f70c0a08948b48af10946127400487611e853aa674e8e7b17b601d42ff85f71d52289451e84d909a2196475a822500123c1c0329609018e3b0a75ac5f70bfe19647ba8f0700ca58240638ec69d53584c73d8787008e4f74aff4e9d9cf601d475496130eee1e1c30485ff1d3a0acc2984e9d808e067c0cd80b505fa3a747674ea99cf62f6c03a86090bfe067c0cd8a251f863aa47678043016a0ae48968fb31d6a136426885269d6b066c1438fb701e612747df4e9d850a02e474e4ea980ea39ec0cc819f01723a7474cc285012939eea218e8a9c9b1a9c144820a839b07340e581d913e107364ea81cd15b5196e0cc819b0cb52bc67ce8bdb1ea128f67aa82251ef92896512823f04663cda512cf3f04523da2096c4db00d501d603a8af1025a07dc0ce8199033e066ca77802329b60ec432dc65b142607744de465b839207544ea43eb8d920cf61da94da825b01d40c385ff0c0a04b419e8a3d23c50cf6578812d08be3b149f1833d033a17fc2fb819f0cb2008c14d86511de90a6e0cc819b02cb27b40e48a28825b2bc40ce819f025a1f9414d876127ca58240b2429b95e201d409687e500d6279476f8499033e066c05a818902c20fac0cc83e109b614742a682c10e222f6c1798a150cb60cf414d8eca867b0cf47a8465b9d523db214dc29b1efa50c4777429b9cf6010432d412d95e218242ff812d0a521364035412d95e201d40c3818902c20a6c24c94fb0ec204b45ed8f2d005104b630485ff0bee18145128f131d863d548b48eeb1ea23cdc07181bb0b361ae40964a258c0a17dc2c485ff0b623a6419e8e4d1efa3c5c7b88eef0d6e038c5124e4d83363ad473d82291d523ca42b481bb0b36337a14dc075030e17fc30285b115e206740cf819b1c9a03cc736876127ca087c75a833d09460a6a578c07503360194079804300922bc47d794fa9c9b066c7be8f711ef212a40794af18bfe182472640758c1217fc03a8af100ce010c0238049008a3c5c78d822f1e153cb614495fa95e301d40ce819b17b63cb4789804502ae05541bc87e51eaa3d1c0048f591ea212ec5784f598bfe18142d74f478bfe181403884cf0b5d3cb603380750c1217fc02180470092011478b82291e173ca4726ce4d0a610a1e3b9869b050d3c1e0cd819928ad3bd614d800893cb06740cf89e49dbf06740cf867b0cfa008a765ceb51ee13a6676d82291d8d0cf680d82291ef10a6e7ba8229201501d603a80670c1217fca0c4165abea58047d040758ec204742ff85f70c0a01c4033849909b2133c0188043008e16c419e858905363b7c3538bdb04160a2403a8fe11e0e3fe40b2901a80eb07bc35c822f1d963a647ce8f9500ea3bd276fc6050bee16242ff811d0b6239ec7548eb502ca3d44114901a9d6b3fe41148f469d533d0c1148fe09cf73c1c1148eea97b709fc9c6429b8c0a17dc2c485ff023a16c47bc8f711eda3bbc0b2c59b0ad205945ed41179fae403c14d8499207e3f9408b8f59005e1a647548e7b09b2133c810902d1ffa1adc11f8fc712763cb4a9088c3276a44ec785818906793aa67548059207e045c7ac829b09be089c11c8f811f4a0a5c05f8ede9d53045c7ac829b1fae403c2668eb4822f045c8b0829b09323aa48168fd7201e40842668ffd09b239ec01b81171e1605dc81f8fe50ad21f54415800a822f3f5c807829b1d5240b426c8e7b099a3ff481f8fe520421a8424c83d907ce))) (q (ReplayFast.packedGroup 6 0x534e3f694d2ad031ccc39c8684acff05340a38022acfb02cc761967bac8a014415f55e9858657a410a80229f4b1fac7d25645ac8a0b12b3cc5610c1556ce32493932b6559de1078386aceb1c7481b556d8a5a14ac275956cace72c245868022ace318cc3d98e9d0b7e155c09195aea6bb4d7474e566facd6082c1a155478f2a551ab36d5bb292e5992b35c3430d560d1aadfc6492b7d59a6029815a9edb0c2c7b65667868a0fc40fe824d04d95996048870504dd598e127965aacbb59743fb42a7884e2214153566180960552085c10b068d4f2e36493ca8557109c38e82aaacbf10bc9b6565d8bb6201ab2dc4051d9e525c3935659883e109c6ef56578c924df2b2ac42f273d492e11f924aaca74204836823f2111594640e82fcac9f180c2fa85888cd31404334564d8c964e4aaabc53f05ba109c38e9556ac974fd4298413b8276439aac0d64123ee560484c5641ac8208d412091da924724ac491564984fa0d0ab23c043008e0afab22c73929b60afaadac1412b69590e17582d51ac15906837822920fd58fe367873c9c8b391429845fb8bf658f60498084ac7708ac84156398f4e4f9ab1bc37321cd158e2af87bb0f42158a803c709200e1a12b1ac7db1f0158ce1858386ac63119c982562f8a7e1422b16c2d5042241fab15c6492c53177c025936cac4f255cb12d3611d39070e0cd81c3037d588e1b981beac43587473182451cf1587e2f785f30a61587672f8f8f04923e8ab0dcf8f1ece08c472f56198912190429355d78dfe14fcaac940b0eae18ac1e1893526da2214aeb561786660fc2b08c13d2c223972b0ac5391bcd55d632485df2aea4db2b08c38b0da64fe402681beac1f08441cf9080ac1b0c2c3e18388ac1701140ad4365912e0d92b04c3f100965042a8cc0472a31580616282bf0d9e57fe02394daa5834b0495e8741257d3f5e21d8fd6abf718cc794538788724e1a394c70b0e514f1621c93c4a72316fc9c84f798c4e3de2ac7d58f2bf51ebe3d787b12423245c9084e958ab23a52afec6450dd2153424484e100ce0114057896792ce16c2ae2d5c505064fa402885b4abf70a0c8e9852aab570c2ca5b93890fd656aaafbc2a5079a0d7aafad5f102b557ce1d3839b176557c618680e50685575e04f82aa8f9f1f3c407472b8e56203a9e2c72f27890d66441853906b156fe1ee830d2b670dcc9b655ab86164e2421987ed1ea1567609f818cab331e9c08883489faf1cdc3988fd6aaeb04d41b9425d84ba401aab4c48909b9551e0fe834491bf10f432588deaa7f0f7c14a55318086012c0c555238286123c2da551792be3b3a07fc53901f7119c283400381fe000c07d54fb83f63ff2a79c39b155d53be09f8ec2a9a30e347b29508a9931fb412c83f0a96f103c10287a506890d6623388a90a0d0a9e1ac82a6a9431ba43f341c582760712a34c701049e09b2a2ac2050f4a0d22a21c1352b050dce0578372a8771564a505431a6ca1fdaa0cc0b12a454fbe0ce830d270d4f8615283cd06d145a60569168a27f44fc8e99240a7bf1e142d553dd852a1ddc14653d98c964df29d8d3b10e0d4e5e20c841b19254e36af585de91bf237c02693dea7070b641788d7ea68f1b3c02893f8a32f0f941eb8344a2d3029c011513b8cde19b41f283d704b60d1c0818022a07f18643fc4563861e158a2d5c5ab1db540f61058344a073295452c8684a05b2d045a28684a0431c04694500f8c3a188462c500b8f8254c2803c4eb0a5d3ff618680229fcb0e6c5594fd7881e4e1c9cc830f0d091f367658df88f971f343e54fc7820e008a7d9c2c11f660b127e1c09903693efe20d841719693eae20c8faa9f6f013c26f4fb3809a536a7d7d47103693eae20b8d529f4b0c3c1f84fa188ba117c26d4f9d87e24e6412c86849d0f11847434331881e0cc27cac91f283a20ba7c8c01902b53e3602393e886630a3c19883f09f03192c21e880e9efb18649c54f79822606da7bac7370d091f2e3e586849d5b189c75647278e0a1c9a7b8c7c306b53db621a83f09d9710447654f698dfe14fc9b38f598dfe4e0a7aac1110b193d4634287bd042e0e223cbc79729b93d1e0d3829504aa0c023dec7bd0f8e1a12393c09104e11c8e39187270d093d0e208935a9e7f19042964729881e0bd41028255051d1c9639287290d09333e2138cce979313045e44f3789b252ba1f0c4b707c1020e0cc80829e5b12d4a184ea58f4e3a92794c4272b553a563138e949cdb18b473640798d6601e278dc0372bed3c5e2b095d69e271564ae74f0b882255d277ac02d2275094e0f8825289d311642744ea98c6e3aa274ec4231d393bbe30c95b29dd71b1c9a34edf896e534276dc02d272d3b5602293d89d9f1014adf4ecb8c4e551a1c7c03f071d3b1e217895a9d8b10340d94ec38c923a6275cc6a929e53ad626b93b2922701544894eb1885e577a756d35b036a01ec9e04ea58616044c7524ea98852201274ec6332a7d3a6621c80b3038d3a560898e918f4e162a745c4132b313a0e3e1838a8bcf3abc756860a86b34d8440388030bce0d644504e7b81e610f472c4e6d8b764e42730c7a72b39397609e8435070d39669b680f29cab0b04162807b2ad1394602694688f7f14b4a3a804f0a4d1ee63df87b886cf10f48cb436586ce0f1c1b24e49878a21425e4c68d29d2534203cc68900f1) (q (ReplayFast.packedGroup 6 0x414a21500f8c26403a752c4111d491cce055968e84bb1ccc12e4e55ad1a3952aeac3fb2ba953ee2088fc729f60d2ab54c4231a99538e3e485aea74f1e9cb5494e3274e16326abc41d0832105c6ab579b8cda19ec38a5799a16a12c48655797880a1fd24bec1e712f95cfe0ec973eaa130514a8441cd8c9a0732bcac7d10fcd56666558e9d198d0c361dd959883c3040c18641cd839a284c0f089bcac7758ec928822d214158ee121963aaf274244921823125155e4631786310c5a33aabc7c5fd0c0e14b2bc6c77b0ec614aabc5c6410b615cbe2fc972eaf13014c24b57878daa1a1279fcf3f092d5e161c285aeaf0709041139270af03428424f90a2a5a74b4c25092da9f2b3e5403c54bb80f252ec78d50078d0a0964803577faeca5d9e85a976721955df63338496aef74eec17d577987ba4db2bbbc3dd07a60d12a7ed4fd0a615dd600c8098aed707d4bb5572583d25c92bb9c40f288a0a4ab10c2351ecd5876b10961caee317f43038526a87b1024a1e410b881e042c1a281fb2b7d042e20780af015207d41b994fb02153de62088f78aedf12e49824f6d83363db2b10d6210486091c7e256abad560a32bb6cfc726b55d96bb2930d09424ca2bb5c1f9051d5da6bb290b52ecf127c85f5765895a12e497d573d85d65cf2bb1c6a70e295d86a3881aeaebf1bdc03a430d8ac20c32baed75d181a0b64603575d85ca0b3c60d55a5ab4a0da2badcc4d011e37d2bacd759177a170c6fb57598b9216ec5df46158c2a18443078c54a097412c84780d5214943d6308860f1605413682690f501a6037482446798cd619e2babc10d0776064abaac41129f60d1c1a281f51f8d519ea339087044641daa33c239045a47928ced4670b5d39fe3378e7e861b0c348ce46718cce19c2ba2c3392e890d064a385890682161aba9c1e903be31027cec40f1f395d4698f933b095a4312ba7c6a508f5594e048808d17f552fe3f4830b297d48260ef8c34a3cf479cba7920904520904b29574fa3ce09241199652a41341c411a91dca3cf479c9048225047a594a904d259044e42a28f3d20923ce08c483c527b82060dca917d22f24f608a41209086a4f741dc11a91e4a45f48bc865822724f55d36186810301dd5d2e09f85b0ae93012c0269632ae8f023c606574385d65d0aba2c221067616327fed3991ffa0fc2ba1c2d505c233caba0c2eb05aa3222b9fc1d3131d5cf61708c74ae77385465e5739943a56ec50157379c2a31d21b0c41f06c15cd63269450ae6717c4077573185a60b7c637572f8c0214c2b96c0612c595cae31685a09f2300447c855398e0a1014a9c572996fe5c9e5c78e1517755c960f28992ae47004c08d56af8c6a04a40de479f8f3e5aba43ed5bd10fa3ca2b90c4012e395c7e794971da7463d62b8dd3a30fed5c6635195d9abb21c32b8bcd972e2b07546525713828208541c657118802558a789c6271e255c3e31381b4a2975b448a58684acc35c0cb30570d945a075456d570b8c4e1622826d0f5209a034484a570993da077456b570793e2077456d5705830e177ab05d6b12c155c0e00c80130169452e2c8801d016944ae89e912b0452452aa9ecc2f03ba365aa2cce0503ba31a23c7c78f062904ce21187b3026651641b0461b87fe186ca9e5701832a065c60056ff8be252a2b7ed6fd03ba075460056fd989207246615379a6f23a729c2c3fb072a3bbc9c29420adf74dcc154556b8f4e55aab7cd49704dd5bde64981c918455bd6094945aade7050c0218190a71b19149c656f187ba59bab77d3bb06015bb6217912eadd708a486356e9884604cab73c64529654d560ff8d3884c70ff4131832306324d52b72ce5d0566578ab71c3f506595b860a88ec2adbf351c1ca8d5280af125402b56dd87f61fdab6dc7bb0f8a1c22b6cc627231d04ee1b9813b00455b5e2b080ef07d2182aa13c6d1284d5b5621084291bbd5b4e3cd8ce08ff310043fc56a78c825a9c79f48f38032046218ed3650fe623cc1e8831d04d95a5e380840526ca5a5c2f087f6ad2f093c20288f307a20c64a345021ad2e1bfc8105697ad2e34e2b68c01b002a02d2b3bc3cd060a59dc15256cf8f86203ab66c39906c51cd632386850f961cd440747918f22158418a56cb860e0caa0d2c5ef03495b262198964abdb10e405995ecaa831eccaa056c78032025a404c79b0c3203d4aa641338c662022097c133000e04bab62c48909c15b0e2008f58aafb10bcabe56c18dfe555ab5fc12328b55af6188838aad771ecc46756b98ab61f423e7c4370f9d5ade3638684ad6b083c04f82bea8b7108c3d9945b1d390abe10a82be855b1a84106421d855e0872154c2ad07920aa2a68c7c9028a5342706c0f71c19378e31080f71bc55aceb598d8b0742370ab59c3970736365ab58c01300cd5abe3d18684ad5b133c2d856ab8036025ab54c46308ba161a7bac7311ee95a9e29884890aa509c61fb8270ad4b1bcc29856a3833e0fc2b50ce9d17c55a7e208969d821a59bab4dc5072a7656eaaf9d5f31b860e7c5e0564bac960b22b4cc15d00d55a5e3828e2aad2b1194285469d8d421a741a456938dbe15143ad49678c82259ab48c05105855a3e12d95b0ad1b07e40fb82c0abd35064af4568b89d6463ab44c40505d21c0446c9687a92e1fcab42c6a70e1d20263d98808ad070c2c3d287a11ea1) (ReplayFast.packedGroup 6 0x180c3d585af0faa16642cf8f27045a090c7bd82b11f811f561778b3a8ee3016c1a682bf0d4204bc3f687eb0dca164415687711f263fb43ee82431f691dc618b80590ee21f543ee88d7070a586c121822d1ed5235e46b82431f3e3eb478e81810d2a159cbe048d79f9e3f0478f86950ace05b4be047719f621dc4a6d83af04863f423b8cfb1045a3e2a2f3cedf116a507478d4483825e3fa4812903720860094349879311864ed4a5c8ef520824584787405b8efe5a14165834d057e1a8436c853308fe04bc3f687eb0bfa17d41f4860303ea1b943428591003a082c156827d274e120c2f3805b0ee21bfc02e899d0eb20eec49a93612b6e2874ba58b072dd257ec55496e514e11dc681b8eb70a3a02dc77045e78fd22c6459786ff1fce408c2b485671e1a458481d448388fe181c2fe85f50c062c4c3ec85af1676120c2cc90231fbe165e28085e689073fb400585011d7d016e35e8719006e120c46193b50fb211fc2fe86030b5e181c2fe8e450a960a5c010801d0b2e1bf437f8b072ce62c0c2dd805b08e23f7a2cbcf8304621f947e4434d857e1a8423f812f0c0e17f447f834d0efe14c42a98597016603ca2cbc81f06010d3635088ff00b204bc1f683e30ef6165c16087711ada0bbc1a6477180b20b541a6c7e52c350afe35082bf0ee20d3473e47718d4211fc30385fd09b223fcbd4434d9cce1a4c1a687710fb23a223b8ce851cce1a8423f812f0fda1fac2fe85f50c0607d43d585871cea16bc2b385991c262c7c3728684869b399c09791611c9e39d43f187d51cc63a242cc93ac857f1fb43b8412f869a0afcbec86c50d92447c24c92f7025e60042fe83e307d2180c46b836b02220e242d78cb317623a24255902a9763405473a8e631cb616640bf8353176140562558fc104623dea659ce6b1ee608c47dc48ff8d864d5a46bc5f50c063a421a6c34d025e600473c8ffb09565faa1a6d801025e0d3473584a91ce90d3625684c11fed0afe09798012fcd04bec00812f055a447c15f97df1ff50afe097911f055a23fc023834d11ae0afc7f148d7893e127480e434db00204bc88f82ad040e23fc021827d069a127c76e80b91d650d36bef8fe2825f23fc02185fd3002181c2948499025e01c215fcf6f045e3e4a097c8ff008617f400b98010fda181c3f581f5025e0afc7fd86a12e821a1215fc8ff3002011c7b98233057d04be47f8047025e12a415f82331ef50afec0084990bea180cbef97e525ee500c80a412f91fe010c02280470062600415f88d71dba3dfc7958cb3053204bc1dd8fc4825f1b040b08351042621c41a681bb025e4072659cf2b1efe3b741f185fd038e1fb43f483e90c06605c3b6873d06021b2c1db8391206a16e47e2859f06a632cac0bc5fd0c0e14c246bc8ff0086600424c86070bfa1a8446b42bf91fe010c2fe8045008e60043039817057e5d063618530857f0f8c1f682bf0bfa071c76e8fa31e5660641db81bb2e8160667bf822b1f89605e1f183ed11fe010c02382bf002e1fb43f581f50d0a1a841028fa3273e5d0ac09c4bb09463feac06d80d30263fdc24d9008b02712bc24e8ff0b01b3f547ec84a31fbd600624c980110aa6032c05c3ed07b6081c10686a705256006c0998033002602c7f1581584623f12c09d801093213041108fdeb0231bb43a08706b01f5a147c9580db002399cc05c499044160261198e62b00f396c1178e5eb003600425a84b90932215473a5801b0061264c00980590aa39e2c01c1f50d425adac00c4b720395f2e8198fe3206a3c243c297caafff009489357878fda1fac22f9786affb166424046fb8df60014a6e57fb893e3b6abfcce6f097639d2a6ac68d09725352b5bc7ed0fd6117cb5b57f784fa51c2b42c7792d095fd61198f82afe7140423857f18a323b72b42c7ed2d095f8e36697d92fc55fbe3f6873f0e8239f4b42c27f2d095fb628b8e80afd740742568e74afd30d7478f57e7afce39d47fb84a11fbd5f9ebf38e6709563f52bf3c49d096e39aabf2cfc109523ee2b7eca152df95f8e28b8fd8afc31f142d757dfafbe127c2548fdeafbf3fdc25a8fd4afbb3ddc0208ff0afb7060ca3b57d98fda1fac0fa845d0d5a1a12348c6910ace13e423657d78d6e1ae47b957d58d1a1a2c7f557d38d525e92be8c40d035d5f3e2b386950f390cce2cc86bf0f6d039e19980e6af9b1b0c3b186eaaf970c942d557c98672081abe3c9130a1e463a7ebc7e91fad5f162ef80f2af8718fc21785de825f166c09757c1918a166c33185d50f3a24fc47c57bf808a23f2a79d4f315ad5ef613e894691a705b42cd85d48ecb1404015876511a55eee853816b20c107b601781eca41b4a642b3928aa40348349008567240d5ee64b493651f754d569aa8db6a15b42842b390aca427128490957b7881a5c3abdacd2f0e0a3882bd9c1d72f63077c6015345a67a4d142b39308af5f5c8c03557adaf5a41ec855822521155eb6bd6823d046247a2bd6d20b044e496abd5c17d02fe42aabd4d1330a615e9e0eb8c7a80ef159c03b538d885e4e321d9c42b0766114abd2c62326d54896af7870d0fda4892b5fc3072d7d5e8e2a59412af4310e432589330bbe04d48b4579fa7762852bcec39508895176127945d1e515abe777879b0ae53cfe21481bc8a573cfc295560d875e5832ae7c6272b9d5a3e21096aea887))))) (q (q (q (ReplayFast.packedGroup 6 0x15a42808e0a800f399c1c98e850ace0d3472983850fcd00060f7805b025e00043559161280649ac1058317066603f434680071df208cc1228ef11dee5a143c3827d1e1a3c3c7478079005619a207ec12f00b607bc0009161280649ac18b83330d6e3ed475f8233048a3dbc7c987871fd201e448f941d2a423c841c297fd1fd9001e097805b03de00048b0940324d60c5c19986b7116622d4a0e80070fa65ff47e84007825e016c0f7800122c2500c9358317066622cc45a941d11764ea40bc80fd000e5492199cfe31e123f142b4816f0fa640d20b7c1790b32224c415400183de016c09787eb07b617d43f483e90c06161c0008fe320661a541998fc502de3cac05283471e125f2c1068ef502f24eb4192866711764f6c2c987d1113e0d3c0f483a882df3f142b3869508fe0f6c2fe83e30c0604742cd834d02de16c436086bd2f823dfc81883a10f0e114c6fb43338d2a04bc35f8f091dea22ec9e9893b1e56166ca72400183de180c2fa8587025e1adcbea80011fd60ccca908f33127600040f7812f0d6e180c2fa85872faa3fac19995211e663f3c11982451f123eb41c296850f0e40eca60882f20810cce09788c311824ed44938ef51e221afc7e78233048a3e247d696850f0e40ec03c904080031bec00083330fb607bc09786b72a422304493860308fe17f408e85b10fd60f8c3f483e9070e1f4436585cf046608bc7e68f8f00f25a147e445cf9ed63dbc2b3834c86671bec0f786030bea161c1ed83e90baa0ccc2e78045104a3dac1228f6700ce060c1a3935b1de2081c192827d185a068c74b4825808a0f6c2fa83e9046608bc7da8f8f2d0a3f240338183068e3be49ad820704fa3a7c28081a318a9173e78c82331e3d0cce0f7812f0b9e24ec78c80410d7e3ba441288b280031bec0f786030bea161c19980010bab159c2b58f211dfa235c5d840018df60ccc0f7805b0fce228c00085cf92763c82000c599025e173c47c88f7276a5074a5c80012995173e09785cf0ba9228e49d8f348bab04bc91585d48b9f1fa40228f351e3208bc2cc8f1d0b9e1934228878110410cce2fe847f03de180c2d786b70bea161c09783e307d207d408e859b2a420e4446388a30666159c4628b1f1d1a374408f80132c6e337a199cfed1ede1e141ae83328df707bcbea86b7025e011c37d8d6d2a42231c4518e8d0ace15ac7f68efd0f0a0ccc1a783552bfe3ed433383369d1b04bc91588c49adb07bcbea86fb008e04bc6b6893b1e6a3c842b3922b1c2716649eb882a9adb5f5437d805b0fcd20bebea812f07b60fa403c8741105e1bb449089291ada060c1a3820d040e199c130827d05221c1c74685011da135b61f183e907163b041598f8c8df71adc0f7812f10e61b4c1c286fb2a423c7c1228f1d0f0e0a44798882f1d811bee0f788730d6e04bc46089270dc21bec7098ebf0ace35b275fcfb51fce0914c074e138d6e1d043a78d6d0ace3fa43c38f928df70e144398f1f048a1bec78e87410f0e3cc26b6c16b11891bee78e96851e5d0d360b788c483df04bc0f786fb069a3f0481582490466091473a8f7b1f3e1b4cb4287870522408c8128f951db132ce3b682b492eb08c47bf47d5afaa1adca5e46fb83de1f6c81546bf86720624b5881188b2f04bc37045518d1a1e143708921276a5354239846d0df639f2238c5fd07c65f120f7c1ef0e7e1afc02d812f203a3f7c34684711e4e0e3ea5e838e88e33f7c0f7873f00b640742a889751cea0094346812f048e165c7cf84712d0a1db49da9023204a1dd649080788b2f181c2fe85f50c0608d41238f7b1f3e1604b428667204644942cb455183de1cfc35f805b08fe04bc7ef901d1f821a3411986e11ef6248448f93b5283a0e3c79380510aa20924a578e748aa304bc1f683db0bfa0f8c2fa855109be019c0c1935b1e0a3b6c81386ab24d6082c40e87750f025bf4bb9936c83df1f540f785fd07c604bc72c851d20492ec67b78b0384663ed23eac7d503de016c23f901d204a137c5818bb11ef61fa42a58821045e11447cf4bb18fda1e1c7cf874f1d42408a581cfc1048a08cc7cf82b51ef51f560f7805b08fe407481284df0faa3e7c4ba8aa9848a3f024bacfdf0d1a1afc09785f50c06500c2c390270dc2248448f93b5283a5fec1c78f051e4e235e19c97da8fab17f423f87ab0c0616bc1f183e9056a3dec1198fc112763c9c1c8835d0b3e376a3b8d8151efd0ad63f687e9056a58fa36bce7d2d0a397a0f7c34d0f561c6402d847f03de1b5c33386bf025e17f43018fdf0b5e1a343b887d520461d043708921123e4ed4a0e838f1e4e01441ba93ed1e0a3b6c3f090268fab1fb43864771869a3f043b89685048a3e7a3b8c7ab00b61f9c097834d204601e448f941d105e3b6449093b51fbe1a341ed85f522c23c1401684710a023abc03d935b012d1b967e482491cf90d3602d901c857f08d47c441ef8d7e1eac02d847f08ae04bc2fe8603203a3f7c2d7868d057e1a9c3559023204e1d0437687850dc2248448f94dd283a07bc1c78f7b0fce160479342bf8d1a04bc3f687eb0fd207d434282bf0e1a408a15fc7410dda25d45a78b3b0f5a484202dc34d057e016c3b885fd08fe180c3d585af0d421fb43f585f503ea1ba437286850b22007415693a70faa3e4c7cf8599163e15a42b38ef722c23eb23eac5fd08fe) (ReplayFast.packedGroup 6 0x1a3401593b5124205dc7de807920261406122824904663e6c73787871eed0e3e3f6976282ef3f64346802b276a248428087950bea180c3ed90192012161c35a85670ba903f67ec812f040e082c18b86ab202e03f419c8f030b561e143ed901881fb00047f8980302ee403201dc68d1db616ac9da86632a090006097847f000203f401d8591201a1adc34685e7202e173c808838f0b1e3aac103817706723c0cbfd93b51242224c7cd874f0dc1224e23f86070bfa227a0bbc20b040e0f6c1f48fbd2cd609241228e6f1f3605dc0f7458f800203f401d8591201a11fc2f390170b9e0e3c808868d0d6e04bc30385fd00564ed4490858f040e0ce47de82331eee01e41f090128b1f1a3401593b51242140480b85f50c063c0c2c7856d0bab349438086e08b9f04bc72686a704fe3e6c1238245045e39bc7de8f7710e60cdcc0590190baa3c0a1c7c26101fa000401d8591201a1a340979011071e404c37687410b9e3aac2808695a76200aa2e7c03b000240442c8900d071e404c3a086ed08fe03f42f390170d1a1adc22b812f04fa3e6c3c18247048a08bc7378fbd1eee21cc80c878500f22484a6e84db15ed0e3e01d8001202203f42c8900d0d1a1adc09785cf1d5609f47cd8247048a08bc3a78e6f1f7a3ddc43986cf203216041c78f248b9f00ec0008591201a11fc30385fd07c23ddc11a8e6f0b9e02e476b45e78d1a04bc30385fd0d561a547cd827f224a40447558501005622e449587d504c2604480983e11eee08cc2f347d58d56082a34ac2450bcf500c7de4591800211fcbb8803b00021a8423f820d0ec61fb43f586c30b22181c2fe87e90e7a14a415e82b91eee3e6c116822b1cde23047de403b81fa000423f812f0fda181c3f585fd0fd207d434a803b0d421b0c2c88685233208343ea85e70e7a14a415e82b90166224c7d38f83045a08ac73e8fc911830eec033489389f22c4c50e854703aa2c3440f8ac48bcf0fb41ed87670526179c27c87928bcf1d9c2fa8fa70bce0af47c1822d1cfa019c9c094448fab1fb4577403b81fa224c27c84fb007640bc7268eb28077230434a80fd112613e427d88c50e7e04bc13f902f1d6e4494bfb86ab1dc21f5401d48c5800211fc30385fd0cd240bc75b889f1189224e34a80fd000211fc09788d30cd2235c81788931f461d4448b48938cd240bc349812f056a3dfc2f397f711263aca46bc8d3000211fc09788d7122f136c70748d78d2a234c46082b5000219a423f86070bfa1d347c182351cfa173c29448c18002230434a48d38d2a000423f876b11a63e8c0648edd057a3dfc11685cf1cf1234e34a876b118b0004460c47f0c0e17f4294800108fe0af44608f67048e173c72d48c1800211fc11a822f0b9e397a451ce9b045e3a5a44fc27d28e214a2449d4d90055035606a8fa2905f3b74766822f1d91209630385fd07c11e4e3748ae88df709f40f7820727020272334c7ed1d41175618b93de81fb000423f87ed0baa3f8c350866901fa3f9a334c5d51fc600047ec847f0fda181c2fe87e90cd21cfc3a187511fd23e4c35ec6c30e7a0ae429446698cd21a5623f80012ee119a633486f70baa3f8c35080011fb21fb41f687eb07b607d4361868504161a54751829309fa1d9c58946958baa3f8c35087eb0fda1b0c106820b057a3dbc2c883ed0bea44947c9822d1cce019c9c097728cd300042f3c47f0c0e51ba2eac0011fb204bc35b85d51da200ec46089270bce3e4c13f94951fcd09fe3f686a704fe1c522f3c12f048a1d4c7da94032faa1b822eac6d9000211fc2e78e67046a3dbc15e97708b9f010c096403b80765492241c0d51f250f8615e852886771b0cbb842bfa86a5dc20f7c27d293905de086809c805700acbf940fd8e1a1d74bb8405b89f213ec7868e4d1d1d001e3748fa0800307bc02d847f025e1fac00084df000e3f8c73c803701fa1aac8b0964f1e121ea41f081770ad20cec0c7882b1f8a40d411883851efd03f602d80071fc6000473c81ef025e40cc2b38edf116a22eca0e93d30f26234c81a8f2b070a3dfc11887db1f89001e35b800103de04bc0038e67046a091c7b78f9319665a147f48fe700f2247ca0e87932a423fb41c28f20800f001c35b805b03de11fc00084df0fd603f415f83a98d564584199c33b2c9e1ea215fc05b03de000423f84df0d6e001c07e868d025e1fac2fa86030b0e0afc37b86a72d0a0cdc1998e850dae393c2b3822f1db62bb472d93b51346248448c8e8086671fa41238fad1dee2f241f081770e7e0ef49f98f2c857f07bc30185f50b0e016c000847f09be1adc00380fd08ae04bc15f83331d0a091c7d643338666159c57583a91cbe1f6c3a785511d110ea6346824717923b7c37c88b50fb6245c3c28fb0866739f41238fa6857f07bc35b8001057e40ec2f38e7c857f07bc30185f50b0e016c000847f09be1adc00380fd06660ea415f8e84875304bc2b383a90dfe382a199c1ef0c0617d42c3805b08fe137c0978cb306663a0474297ef0753159c3c08e1686671adc097833329764102199c6b717921cfc3a082b50fb6120a07ed61d1cc65a1411a86e51ed603f47e78bc90e7e1d0415a8fcc81fb04bc3559161224a593c77c80fd1d3d001e35b805b03de11fc00084df025e0e4c1248233048a58747338e5b0dae001c3559161224a593c7278e4701fb)) (q (ReplayFast.packedGroup 6 0x3d941178f6e89fb01eca228067004604049ad417785961bdc1f683db05263a8c27e82691a55001601286b3001a1d0c376812f0b561aac0bb800500f2247c497858f1da25fdc0698ea28b1f1c8414c82a31eca3dba002c12f001a16ac3558177004a1acc2c7812f001a00142c886030bea161c27c86890e860fa449493b529e23d3445982611d7a3c4410381ef0d7e3c2c04e45918b221a42002c00d09f21acc344812f204e001423685cfa76a163a002c4550d661a24376812f00f224849da8797000a449a0bbc7430e321bdc29985f50c063e4c3c18fad09f205dc7cf45ab804a00343a187190dee117c299812f0fda1fac0fa86850416165c13e8f930f0613e42458e0e8b2f082c1308689001a04bc2cb8ea309fa01e449198108b2f082c13086b30d12003409784f9302224a42c7c9212929009600687430dda1bdc0978fe30d2613e40128fa30b1e082c89282610d2a3aca2c7c6ab206600347f184f90e8617d4301901d0b0e159c710856710360d063288e1e804b3f8c38c800d0a6617d430182cb0f06407401286ab206605de2c380fd8ace3882012c2cb0e320f8c0fa978704163dfc4b2829d1ae5003600080fd001a00940bb84711ff505de35098031cd6136447f858f200100960068001004a3fec05dc7e500023ee43508001048608c47cb8f73052e449476980b71d4d00960069803004a02ec7e282311efe600c7b282b3017e3b7205dc02501fa600c0068fe3025e0ea4819901d1dbe159c45d93d30fd21e0422888210c9a05f42ec4025801a03f4c018fa3045a07c47bf400d800200340128fd52fc63fa2012c00d01fa00941a080bb02ee1d3c39f8689000204bc2fa87e90c0639ac8008f971fee165c7dc83a908a224ec2c388211e461afc326816b27b63bfa0bbc00102ee0d048008fb90b2f091411985ce82ef05dc1a0c9532fd905de05d8689000204bc7358177276a248437086b52fae21cc8024025801a1b6407e8001025e016401290010682165c1d485aa8b9f3e5c6598f728b57400c2fa86031fee137c2c385670ed2385a2cbc0010b9d0d0605d80010e9e3e5c65982351ee50096012800d01fa02ec09787e906820ea428b90410b2e1cfc3a78fa908a24094410817d0c9a01da2cbc5ab1f0e1ae42cb45aba7ea0ddc82186b50b2f2f248124341801a03f428b82491f99003607e86d9001a0d042cb961d01fa00342cb85d506821acc05d87410b56179c9da865d0492198e7da8fc11f9e22cc8b08ef88cbb03f405d800d0baa165c3a086b3068216ac2f393b504923ed476f8fc08bcf1acc3a086ed126208d412486d71ed516ae05d8689025e541473380bb0d1204bc2fa8603276a00ac723827d224a1aac73a8e850ace161c2d545978baa0d0435980bb0e821bb4344812f0b2e248448f93b5125e179c1d486d70cc6399c742802b1db6391c32e8e4e8daf53dc7b2466387524ed405d8689025e08d47b78f8900563b6c74b8ef10cbb09f4be443a98fd60ea22f3ce5f03e258822cbc0bb0d12165a2eac3410d6602ec3a08689000204bc7ea8f971cd6173ca74812f00563a9c13e9403040e400c19c8edb1dfd173e1248fb8868302ec3a08689000204bc2fa860312a63f547cb8ff700f224849da802b11663a9c77f827d22c2081c1a090030ace16ae23687050f0234ba2c8d3b50ee9163e38c86070bfa5ea2006c0fd001a254c2c782471ccd163e07e800d01761d0437b858f01ae500c74284550d6604bc73a85670aa23a24117951d1cb5163e16586d92c3913fe14c829d1eca396a0bbc0011faa04bc2fa86032806400c76d8eff0b0e1afa006c001017604bc3448fd508aa1d0437685fd0bea1fa43018245045e091c7dc8f731cd621cca01893b008e40148018f230b723fdc2c380670f0a16742b381611c664f5c58d87af001902ee000812f02ee3f547ff86a72d0a3e5c27f8ffb041a0c5c05d90010e9209147dc94030672400c01d8efe8177393475384ff1ff65a147cb80bb1da60af4280c22f1ee513feb428f971c9a3a9c27f80cd1cd513fe7cb8f371ee608ac3f28fb882ef600c0bb902f1c9a5a147598fa3019a11c64a98e7882ef145c0bb96851fce40dc359968512a639f4012812f0dca08d47c186d527ea1604a01834f06ee3cbc81d800b20461674a9a43338daa1604238417787da0f8c0bb83331ece08d44a986d6866708bc12389531cb507c61f683e302ef4f447b240fd800207d47f89803201a03f480886a704fe5e1c7cd822f1eed03f607e8fd900023fc4c01900d0d1a04bc0bb8fbd03e2404c03c8921276a00ac755827d03e709147cd41f182ee3ef40008ff130061404806417780023fc4c01900d02ee405c07e82611fb21a34720812f06663ddc9fa80552a360d3c1bb8f2520321e1435a81f1202625047cd874f0dc2247c4a287b70b3a40220f8c6b50f0a1a3422a86ed0e8201e43da8921123e1ffc3fe8929276a53744a2981103e200140f987b709e613fc3f7885308e50cce0008ff102ee405c07e8fd90666600c80682351cde012432e4333b006403435c868d08be04bc1f6860707d2180c0fa8f031db64ed449086e100f21d3c80982351f3639bc292827d0092021449d950682ef00047f89803201a1fac0fa86ab22c25e1c1998f7704663ef207ec0011fe2600c806812f01fa3aac1c7901102ee1f5480b41779fb2) (q (ReplayFast.packedGroup 6 0x402d97bd17b639f40678eb6801b003486b405b88fe14cc3f6800108ba1fac35682bf00025f6402d802508fe14cc19d8e7880b7601c012c00501b6033c7d38e4d1d35001629980012fb21ab430385fd03ea009405d80c9000a39e472f81770a4e1b3c02d41779cbe39e4bc3805a800b00044a386f707da0f6c05d82930a66001407e80012fb2447c22e86070bfa0fa430181f50a521ce4021807b016a019c9f2927b038a03ba002c00501fb000406ac4cb10a90326000853301925f6205dc53300025f6405d80c9b0060cea05dc5330bfa17d432c80bb0002447cbde853321ae3de411097d907b617f41f183e9001a1384ab593f10f8e1f14033960b0086071ca2b40bd8d965dc205dc00121ae447c356845d0fda181c1f785fd0bea07d4006942727e10096000853321ae003411080252fb21ab40fa80bb30061b0c00240bb80b21384bc38770804b009401dc2210001009636c80590a660004bec848b09c1003600086ad0bea180c9fb40058a665dc2000c00d0a66000401d8f6500aa163c0009803000a003405d81f5000200ecbc3868727ea0094c01800500b20034097874d017a5ffc9da8921048e58741bb8fb10d6a1b8205ec00d000a036c7c9403b801a00140009803007602ec11a82471ecd02ee06d8fa2807700ec0009803000a003406180cf1dba5fdc759403b800a00ec11a8f6e80770034012874d000a04bc27c97ff276a248411a82491ed60ea4a4a86b3053e3e1a012c00500b20004c01800d0a66138c0009803000a00342998607004a09fc81782351f063d9436a805512820acc2954025804a0004c01800503ea3e8c7d382350d4e5e1c7b340258002600c22f80050fd607d4123822d205e3dfc334838f0daa1c22000c005000200947fd803b1ffe09fc1238f96807700047ea80251ff600342998005025e181c2fe97ff276a08d44908f7307c201e48004025817600160068533000204bc0fa80050d42600c7ea802500763ffc27c97710fda1fac36186850f262c4a01dc76f0cd100960008005300600947cb800d0e7e1d443348ffe804b00140009803233209847ea86a1001a14cc09787ed0c0e17f43f481f504fe44947ff8ea70d2613e401588b91256009439f87430d7a4002012c7ed0fd653c480086c30ece2c4c3424005801a00040028e6b004a034c7534025804a17d437d402580023fec7cb8501001a14ccbb8800d0a662092002c1f5000a009401d8e7d0d4e09fcbc3980680b708bc72d403b88be00341ed85f503ea012406a8341017a3adc27e8ee1007603247d3403b81aa03f41a080bd1d6e11b40fa87eb0fda117c81b86cd0d0a1aac81d868d00920034097894103de09f47c18207013a05dc18b810d0076016a236c00d0bea1d4c37d8fa6817b03541a09037001a149405e8ee08683117c3f687eb03ea1a9c13f97870d0a1b3427f40fd88be1fb43f581f51fce3fa435386cd0d09035600680d51fce393413f84831d45035609786b3001a1d1c34686e112424ed47a6804908be07d406a8e4d0d4e09fcbc388a281ab0f6c2fa8eb709fa031c7704025800a00348178e4d04fe0354759400588be00343f687eb0bea180c0fa8005004a03f47f1903109f21b3434286ab206640742c38567203a14cc2fe85f50cb20d0207ec0fd1fd207d43f587ed08be1b3434286ab1fd600343a68689025e17d43018fdf0b0e11b47b786b90dc224949e98b03001a04bc35f8efd0ca215ac0ba85d888db00343c382bd1f26032476840fd801a0124299846d1eca03f42c7c9410aa30accbc740fd83ea11b4bc386ab001a13e407e8fad20820af40fa97870d563b9c813800d0a6617f41f185f50cb24db43288cd9048a06ec7e7951b1e6503f60fa846d2f0e1aac30185f50b0e003427c874d0dee14cc2a8878301fa40922a8c58f0ada159c78286bf0aa1163e7b2872f1c4115465548f9e88db003427c874d0d12117c09787ed0fd617d430181f508da13fc36686850d56163c7b38f891ef6161c34885670aa222e471086611256207438382df1bd9163e35c822f1f5a3e7c2a8c5cf0d2113fe7c3822f1f5111b6236800d018e034c77297f71d7511b600684f90e9a1a2422f87ed0fd607d436686850d5605dc14fcf890bea180c2c38f7b0ace1dac71041778d7208cc0fa87eb0fda117c36686850d560034097817729d250520bbc12f005a53a4097846d0aca05dc2b38f110d7e198a0bbcfc10d7e3c12012c00508be003409787ed0fd607d473c8e811cce1b3434286ab1d0a00947238177292a24849da8edb1c9e0a7c72d822f1cbe09f4103833930110a7e02a8941057a397c0648e4a82ef39e435c86b51cb63a2402a894129ae5872012c4f90e9a1a247a688b9276a24ac49086e10cc21ae43838e5b04d201544a08e5e800b003409780051cf2399c35980251cbe05dc72385cf1e9905de00687190a665fdcbc74025801a001473384f908aa39e435986890e861c6437b845f0a6604bc1f683e307d2180c16584ff0eca1e0c6b98e47053e0b04b0e804f2a36535c72a83a901de3a2474283390aa21e6c6d34005801a1d0c38c86f708be14cc09783db0bea07d402480250d120014165878302ee13e43b2829f09fa165c75786ab0b223af214fc2cb0e320fb41f182c51eca35cc14f882e82ef0b2c02487430e32117c1f683db07c617d40bb84fd058a) (ReplayFast.packedGroup 6 0x1a4e22097068d13117c231865d166a03c459286190d12063409e8ab30d261e5434a8adb0d6b3f9417584170d630fec4744695902a2d2c40e8e9d12d24d941f787f08d2703c4344818d027a2acc08e845f08c6197459a85570cea19fc22e869115b620545a587d10c663a743d9896b106e16942b4856b26391a46344818d027a2acc22e801d08823f9417584172e0e19a454b95612bba026413e920d25211a261de8adb076a2acc20b83bb152e0e4c334c2eb0cc710049ca8eee8cc3167c8e8465d8c8a5d2a32dc30b07560d1a2e7c65b0b9e25ea32dc1df0c7b076c4d545cf83ca27c2280c9cd13fa3a744f5427f886e58320f9d3ff0ca5073613f8ae1057e2b6c2f7845d08c62b142e786ff03e62b4c2dd85c31596264cae789d51f7607344ab937d26c22a9474e850115cd07ce15f827f03e62082280c2bf15b6117423181f315a616ec2e18acb1326573c28045cf8b9e0afc56d827f15c2183433d866d08ba2b1438686ff261e407c41081f315a618b4329890b121a4d94a0f8fbb13aa189c56585570ada213c8c584f5035a445a2e7c2bf15b6165e13f854715c10cee0b78007157909fe0b7827f15790afe40d816f057e0cec31289d903ba207c55e433b82de0afc57d8ae901e61bfc33d866d0e1a4eec535819b0cea18ec23084631026182c57f873d2ce90afe31d82bf0db219ec336845f002e118400e854b2f4614a419d86250e321c3404b863d016a0ae439d865b0b2e173a32dc66d034e475c106459787b2196c2cb87550a7e165a32dc935126e4d849b285d52b6e5ce231ec67b0a960cec33a944c8bcf179c06580d721f5179e84d80d1209d07be0cc862503dd175658c95bb14c5173e4ef81c9143916ae0008f5b205e08ec7d342bf82de16ac40f8abd0cea19b400b867f01e6196c0f181dd0c7e265c4ec95532b96189441181ef27260afc1f181b326b65f14aef87a927da5e522d5c45f08ba152c26d4597946607244fb43d987b22c4c3828a5e87b31bfc3808a48857f0f641ed82be8b2305bc07940fd81fa4aaa2c7c6390b6114ae21792ce8a03077c4ea44ff876e50f227ec42d285d11b62f7935a86e3167c86f416f82de126400b806a82df126433a866d08be11740b78371071e1bac3bf84fd08da08e427f446d82de117422f8371071e126433686750dd61dfc27e846d2bf25f9c00b91350a021284116926c8a031174116926689ff11b41b8845f08ba484c90c44fd88da0dc422f845d25421284955434d80421174231834d023111b622e845f06e20e3c24c86750cda1bac1b884b70956117422f838f2bf205bcbf380170efe4a74116823924c644e4907438faeca12ac26084b725f90dc60b783710ef611b422f845d071e120e24e84a9216d0d362c38627022905be0b7834c88db117c22e976687df19ec33a866d0cfe40b437f8b0c86e30dc422e845f2ed2432c24c83e18cda19d437543718cda19d424c845f07c212741b843e188ba117c24c86750cda42c485a84a90dd642da01cc45f08c600e21d4cb070dfe2cea0f9c64303e50e3e8588377896a43021b8c4b50dd643021a6c45f08ba0d3485a90bf093643121a6c45f08ba0d3425384b325f50d3622f845d260a128498f4341813e587a19dc63b1d0d0afe23084630caa195c305416f82de117c22e82bf2162128c85942bf895e127485e416f896e05ba14fc6212b4e3eea13fc6e90a9a3e820f9c45f08c635420f7c7e90c7a4e4a0bbd63b2f2505be22f845d097a12ac97c412f8dd201aa07ed2c50b3e46aa05ecf4d096253a203cc3712959016e86590770476425a01dc03b01ae031482b403ba28202fc84b402b880a1c0430987f6804b1a4c015400d8b1256442c5400585ae559a001c0012c264a22000c0010006159486b4003807600140068fbd20120004bec86b1223e0c5c09785fd07c60fa43018003201a600c36286c91fe240642d783892fba0d34415816f1e4a06047818a3d1cdd000e01d8005001a3ef480480012fb204bc01291611e0605e400190130d9a1b3c3658ff12fba20ac80c4003800a00ec0068fbd03e6001401d9009001a3ef401291611e0605e4000911f062e04bcbde8bdb1d56404403c8921109a068c0014025807600140068fbd20120004bec911f062e04bc80b868b004a404c05e8079048a016c80840bd800a00ec00097d9223e0c5c80b868b001a3ef4490893f0f3a1e1480c86d304663dda012c6cd0d9e1b2c7f897dd004a406201dc001223e00ec35696388077000401d86ad066e17d4301858b27cd00ee00090d700025f6488f8317025e159401d84d509a6131c07e8e631f8a3f047e78fb90d1600dc01280bd1fa103f6000803b09a61354bec80fd0da607bc124817683df0004bec86d312ea39e207ec0010076134c07e41c79d1239d42cc8e6a82ef08cc72d40bd8da608d47b5405b97b63e6a002c0012fb20014368853301790016006805b000a1b6400080fda7e2447a064d0012086166481240bb9f2e3ec42cc8f9e80b7435c00040258f0a532ca20879c800b000435685f50c060014a0183370b16435a002c025000200ec26b8005205e2f6c7d180fd0a661ab422e87ed0fd63f1411582bf1efd0096012800d801a0002012c05b00021ab40fa80bb004a39acc018176804b009405dc05b000a000435681f517b63ffc7e498032f0e5fd4817405b800a)))) (q (q (ReplayFast.packedGroup 6 0x5bc17e93bb0d1105be20687d502de10340038021002e00743e397d102320ee4a1e8453085e02d20b7c6270332001c15f82010d1205bc341802106990fbe4a583d987b208dc11d822324b10f663b482252495001e3aa800707b2578c28d937c87b31d547588721057e08041f786cd103a184c1ec85ab12d2077c28043ef857e08043aa8613000e14cc3908eb1077a1c542ea865303be0fbc2dd8a4d0eea10144b49365103a1ff43fb43ef8cda082c33f845d155a2c7c4f583ef0f522a443c3839724011756485890d26c24d943ba85d50ef23a740ef8eef13d60fbc548477983be3bbc4e683ef15051dd65978b1f1d3a2aaa3aac2bf04021d541f782bf04021d54762866d0cfe1ea43ba820b000e075c5068a2305c207fc3cd91fd0f021de4519870124790fbe00e83ee8fff0edcaee47d58072117c00e961f1f851dfe213945c8e2b18bc3168b3e8b574d942d54711aabe00aa2d5c7f71f7610144e04461885a0bdc22943e7881a54ca003c2bf0402001c3bf800708be005c22e83e72f364c8c984806b08c21284864446195d2291400e809929150f9e40e83d8800f117422f84db0cf619b440e8711000e126422f845d233200241ec932326124cf43f287df0fb21a649729345001605fc70943e18e06333a003c2bf0402001c3b2416f8072117cbb8816f0cf619b438783e100020f642d58f5b205e114411f8fc882df15340b78a4507c219ec336871515d21c143ea43e1807217f423083e71c8a0f823f7c0010ffd0f9e1f084d90cf619b43bd870f07ce0a5c1ec87ee8fff3d4c7a285671ec11ff6595870114991fbe0008f5b1cfa089c7c143e787b60f8c1f343e18ef60f823bcc67b0cda1de438747d58f0216aa3e3c01d01311d9e1f687668f6f18642ab80f52d5d1ed621a85de8f2f08e4111823b211108b68ee91ed045a41c23b4d24104524a4a01cc03906770afc100403983d21da43cb833b00711e760ef89c48f2f207401c44fd884e108c5324331885e066c33684fd04aa0a3c198820c8f270ec435d4787952207fc528477f8a7a150c57447698ed200e23bac1d714051beeb8d95b683df07bc37d476780020a3a31ec62f0c6228e227ec00107da0f6c179828e80731c8433d86750e7a4eec15f820100720ae60eb8a38807319d433d87210e7a0afc10093bb0ece0ae4344859108c61174ae784fd0cda1c34299862f0072075c5198a27144616ec17786ff281e4afc1798a028b2307a431e42b98cf619d4390873d0ece4eec15f820103d21a2431e845f003a10b420683bd08a61aec15c952b1f8513f69dd82bf09fa080201cc2bf04021c8433d86750e7a4eec01c84fd83ae287201cc2bf040218bc38c867b0cea1c8401c87ab100225bc434896d107225a49b2864108c6117c2d8811d0e7a16449dd87750a3a07a41c281d72e72284c17984fc8eeb0afc100862f08be118422e84db0a521b6404f8f3f0eea1bfc5194775a82e28ca2c8d3bb0b211dc63aa82008ecf1c8415f82010cf619d439e93bb0ea91d962a3853d16251d560ef81d713791d4620684528e430afc37dc1cd04011af637f8a708d13075c0f28980839b07340f488150c7b075c50941cd8c7a20540f481cc8cd322f4488463d83361bea1f7c0992ac108063348adb103a20545868b450cd22b6c31e89f104023b14592867b0cda117437f853f0e1a0fbc24c84670d110fbe5a2853f0dfe2d2c3348adb04020ef417786bd0d7629e41f7871d27491af65a282ef0dfe19a456d863d13e21034336801d14b23f0c04c820b080a02442f794cd0d790fbe5a58b450402058433d867508be005c53c873d27f2109c38e9287266a4d3c401804126fd0d3621795b284031c843348adb103a1d4454b82010cf619b422e834d0b1a2c943cd870d07de46323a8c0170fbe05bc57a80672c091c863348adb077226ac40e867b0cda005c38683ef00ce0174bd590cc8e0f000489a46b5886a04f412f4669888219a4b8346918f4e3d52334c7070cd22a5c7658b250c321c8434893810bde4df435a8ab28e431104b8646918f2a19a454b84410e0e5c34b838ecb021a1a44592470783c626aa334c4410cd25c1a37dc7e92c9919a60f189ab0cd21b3608786cc8cd30e84592879b0c320804aa683c70cd1197622f84630cb91b960ff82df23d91a5634a92d321511b5e0ff91f88d9f07fc17193cc8c7b19ec33a866d0cfe207440a902d16960724516863d277629e231ec2ef080e1c74ab18b0c8403005c1008067040226ac31e89f10d9e03d45928627040226ac07881e326b6103456d46cf8c7a27c410089ab00ba2a5c76586ce8c7b080431e46cf840226ac59280f5152e05cc0f1817515b60ee485346cd88ba118cb85465b8812196a365c43d2bbd1b167ac86ff12be22f428346bf861610dc7414695af0212b425c92d08d2747f48f5822d20f91a262a99308840303c433d86750cda005c33f845d08c600741008a2d0d12573c5928693081a5f449ad80870bde2c3404c869500b22074816870d07de0bbc35e8401152e0edc35d80b514f2028c8a9856922b51af629f845f08c2558c7ac871912be2124aaa80de8d2b0ef40c9469384025c32344c9f104020724516420182de0584078866d08ba118c00e86890b121634ae785ef0f4e27c49be8a97041a068c55983970d262b6c1de8097220643fc872820127b5) (q (ReplayFast.packedGroup 6 0x363c54285fd0c0611c42d78d950b7a08dc7e044718bea17f432c800107da0f6c1f185190a2e5adc162869b051e5d0a05dc7df006a0ad41f183db08a617f42fa87e907d2180c3ec851b071616cc41086590a46161c23880bb1b36360c6c78d951b261ecc2de902a8177478c05d852888e3180c2fe85b307d20f8c1c58f8f1e3a3e7c2388fb08a5336d400083ed07b60b9c294828f1a0902ee30187df0bea161c00083ed07b61fa405d8529051e0b9467d8cff1a16340caa08d008a531fb430442b58fbe0ccc3ec97bf0fbe0f8c2fe83e90c060e2c2d991e30a360ad430185fd0b660fa41f1838b0a4e0f6c22980010aa214a47a98f151e72488422190d91b81154630185fd0b660fa41f1838b1f823c7c7b58fd106ba16746ed82f11b8114a630185fd0b660c8c8138f331f12411422183510b3a3702293c0011f1e3cf41918fac8a37180c2fe85b323c6181c3b1877b0a4d11c61aa859d1b110cce00083331e823d841928eec870f33fc51f96b730190ccea168323064e3be215cc69b04cd099600082651e7a3a6c1358fa6856b1b24aff4269846e088c7b542678ede1c3a123c0011eae00d47e28247047a39e2123c071006a21547fd80011eae3f141ed85f507d2180c80e824703060d0c78483210a363f8c2c4849d0ad23672123d01d1ff600047ab8fc507b617f41f183e90c063cac2d8818d2f8a166c24e94af1fc60e1c7bf920506a20d1481983231b1100d600085fd0bea180c3f28267006a3d5c1238e7904d23fec038812b203a062479585b10fc20eec784859b2066162c193856b1b5509a601a87e504ce11c4123c7e901ae3e8c2288781104240743ed864d206a05f40268ffb017e5fc2026c03709564dfa01ac03509fa00d41338269000208ec1238e56806b099c02682b91ece00d472f826982560ccc038826905690cce0238382806b090401a42b9845200d215ac5fd07c6061cbe2404d84ce00d411482670fb600d43f2804d0bfa180c15a8f7b06665fac15c8ff6856b17f430184a909820ad419982b91cd50cce0238071030e0e0c134c2692fbd0ad67b988551cb501362fe83e32f8a013409582411cb500d600087e91e7a11443c08f5310421f6c32682b5009a00d479c42b5800212a42608f4910aa395a01ac0011ec617f41f18e592f8a04ac72b817d006a0ad2026c5fd07c63964be2804d0566543215ad37f0a323d22133c267056a0ccc000823504823ce2133c26706660ad40008e5b0452395a133c2670bfa0f8c294433384ce1f942fe83e3066639e4294c12b2f890cce3f282b500023d5c1138f7e84cf1f94133900d203a12f4c02981284cf0ad413380011fa6129425d833310aa3fda22ecf3d04523d9a199d7f9097e130480442b588ba1f942a883330ed60ad2199cfa3057a3e6c7cf84bb0c0e17f419985288aa31f9422e977106661644bb885511ec916467d18f9b09763e7a22fc23b08bd146e2fa8603244509a62fe860310e616cc48942679eee12ec7bd4265800209941348f5a84cb099c1328eb689fb08bc000823b1e71118e1ed94eb0ecd11763f2845d201a118c06d8e7888c700047ab94af08bf088c7bf445d80020374780426984d23a4a1d4c0011cb6395c7408e7d053a1d141338cf886630cc430185f50b0e000479c87ef053a359a19dc6030bea161c69087ef0663088c11c8e5a862b00047b38f3d044e397a15fc0011ebe099c81b42b99226546c2d941ed8f0a1a5cbe789430dce20cc6d7870103d90abe003843304aa4e249f7819f00465d241574201928e475c88f41ef83fe09ba0e1d7590385073600393e2838737e46ff85bf178103261d69232817b0fd41764007857e08040f480068073239446a40078192001c01c845d08c607bc57382bf0402573c317859103862b2c32e860f15a616ec329890b26c202f20e1c0070b2d032600389d503be0cea05ece9d2cae2a9201cc33b000e5c92010c68d0179005e20381a8800f0afc10080170d12005c40e82bf040207940e68765136e0afc100862f133a20744d88007081619ec336870d0dfe00741988984803b0b742139566802f001c15f82010072005c0108eb1003a14040e687150192151c0ef879d13fa0b74213871d2ab21bfc4ef40c9903a0afc10081df13ed008600b82bf0ee1005e15f8201039a001c01c801d0a02005c15f82010c7a20743b281d7057228745038a3305ba109c38e955a802f0afc100881d000e1d941de8039003a140476290f50332102c22f842f1d6255f438a82cb002e17bc2fa946326fa177c9b6811d013e0084ab09757010e016406f884510924d8448887750ca616ec59f8a7316760ea427e8004804319d433f87d1103a19ec336870d057e080400382cb0e2a00e4280840b00421ea410683150fce0fc4420824d2f5a0ea42d584fd0b9e146c9bb4017800e207433d866d0e1a0afc1008eb10e2a10bc01c801d0a020664205867508be008400b867f27024d6c9d7820d038609dc08e813d03061f4418a97ad07e20ea406485ab0a36173e35e8a7e8b572d3c37f8b188a37109c38e8ab7153a08443d983072b490cc617983310d750d36215834c87570eac47d42198c5e3ca200ec007007219d400e842d05e609543c98fb2803b008400b801d0431140621682f312c905be2a69618800f05bc00382bf0b9d0d361d5825e82df207415f8201000e) (ReplayFast.packedGroup 6 0x204c40f81a103ba07245428ae3118a283c31f95531542227c183892108720c044694921abbe177c567811d28b5247e33e866f08261c34bb549198e3a1c04965491785ca0bc452d48fd81224412474c51529f9235e0ee89b891a719f433781f500361c3404b81a6918b2b7433e866f14821c3c4628a0f27762b0470a8a66918b2904380866f0036224c31297a329f22b0404c8ab90122574c8868467158d230645c81c911771c044ff48b98e0226fa451cf5913b521e60fb81fb086a05443e483908a93152443c9218913f0e5c1d08aa0912707540e489d090e705144a64853899616ba426c01b0131211618396cc8ecf120c858475f858a5a3429443ed80020fb43b3828d0ebe0e1a420c011012d20ce3488221061920be08897a490570c2c1d683468fab186441647898872256a3bac7751bba1f540f48dc48eeb1f546e2877503c62ed23c3c4390ef11dd63ea8dc50eea075465b47758faa37143ba83d3087251cc3c48d548eeb18fc55a9629066634443c38774904b0b34a1047d58faa207c6ee47d58faa075c65b47d5956a1ef43ea8ddc8f7b103431294730f7a4d6a3fec6490fdf4db4b1483a88fab10bc55a81e50b2e2ed23e5c561029216ca3e3c01900261c823ded7c30ed23b1a3dcc4892f151e7e12a8093015656c23cec3bb03191e260ea8cb7156a07a40ee8ddd187a1e1c68883330126004c09d47879c2a373a3c2c4670a051de631f895b000e177a3bad3bb1aa91dc603280228ed301ec0034765a6da0f4c0da47618f1215ec3d447558aae18b42d140738c7201ca003c00726dd1cd600397a08e4b001c9c64723800e5db2390c0072ea91c5600394fa8e13001c7ce46cd800e401a085c00702151b26003927a8d7b001c7fe468d800e3f1a344c0070f3d1a16003967e8277001c09d41c5800e0712341c0070e6919fe00396da8cf7001cb1b4675800e57a2336c0072d05197600396808c7b001c7ba45d5800e55b22e7c0070e4516ae00396228b2f001caba4591800e56fa2a8c00728310dce00383728a53001c8b4451b800e3f5a238c0072b55118e00387ca8753001c7564387800e395219dc0070f710cce0038e8a8663001c3844315800e3d4215fc0070e490ad600387bc852f001caf54267800e4efa132c0072781091e003943e848b001c3424023800e008a037cb591772076c62040358c325aba002c24704ca001401a806f0bfa0f8c11f823b04823e3c731804700e203cc72c937d27d501be0008f410bfa0f8c1228f3d2f8a03cc72c82490566395c037937d1f19091600082451e81091e01a800504ca091c00082670982091c00094af047e395a123d4af048d099e11f8f5284cb001401a8076848f3f042608e6280ef000412380771e81091e000823f04663ce205dc0d3001101de11f82291ed5001601a85fd07c6180c12380bb0fbe1f6400283332f7e16cc8f1807704ce5f1414b84a3093a099429182b4852f3f04191902684cf400c1918fb880ef00042fe83e31ea63d24be284a3093a00242918f44800b00d412380770efa02ec3ef87d9295e00041f483db068a17f42fa8603000a1a7c775847b0b5e162cbdf852304ce44cc10f4267862a17f41f186030b5e0fa41c485f50cb2099c6c58d850b823622133c2671ed65fa47e84267844a3e2c1aa8f18800b0fa412380770efa02ec3ec83e3006a1f7ca57838900020f6c1a287ed0bfa17d43f486030b0e0afc6ce8daf1b62361c21182970dee1a6c14382670b5e00146d58d930f660e6c7e84005903e36b42a0862f000a0bcc6a242978c0617d42c3800107d20f6c1a2829703e10afe3f782bf062a159c7e782251f110c567e082251ef50afe7da82251edd0a5e6d786ff1b4507c60008fc91eb608947c141ed83da28ec68041ed8e0a1c046d340bb848e01dc3be803500020f6c2fa83e90c0602ec7318e571cea1f643ef8e89068a3a1419181f10d921d843758e7d0d3e161c733856703d907c60008e571cc6089472d40bb848e01dc01a877d000202ec7a08f5303e212dc2558f451dd63d220f8c0010bfa0f8c72c829704623ce205dc77d01761a7c37586c9047a089c7b540bb8bfa0f8c11e822703e23dac14b8e5880ef091c03b80ba856b3ef4191901684cb3ed41918fea817700d405d87df0bea180c132869f0b0e09a47cf8fad0a4e397c7c98567096e3672134c001056a398c11b8e5684cb000413281f7057e09a415a8e56857f07dcb0d4265800e1fac3f697cd2d6e1a1436486e304ca118c15c961b08c60fb41f186c905821b8c1d482b5800208e41218f4084cb5f3405d87df0fda5f9c38683ed07c60b0400083db051e0994293833b06620afa132cda119fe0b8c18a41f19f823ed425b8e62817700041ed83e9013501de123803500020f6c1f4807701371f7c1a24077806a091c05d80450fbe17d430180770d3e11ec47e858a80ef001c1f183db08a61f643f587df056a00043f683ed0bea1fa403b88210ede1dec37386e3051e0e1cbdf868504ca4d6c00d809a80ef180c2fa85870a3601dc238852903e2110c7e0452988863f3a238c4431f6907c61f183db08a6159c6ce8a8d093a11c42218fb880ef17d42fe86590c9a00047c78f3d1f3e3eb47c9817f005e01dc112849d1ece07c47cb451b8c0617d42c383e307b6114c6c987ef0a363e7c7d685671f25146e1f183db08a6))) (q (ReplayFast.packedGroup 6 0x1c744dc93991f963e141128f5c937326e47e682251f0d261e42695608a3b07e40fa8413052908b60fb81f5045a261c28e49d98d1227624f0c9e50b05277e2ac864109265f824edc6232b152766313826526d5275e9fa97848703011c355870686f70e041bd83f088db11b42ef49d589c6273628b84de8dd70c4465646a1855a466435081f523c61b1c26886eb0ac61b324e4c7052d3519d621986748cdb0ebc33649878596261a3aac5bb0ea9120e2558482938f0e64b5f426984d2586a4cbc2d1132d21ce1da88728f9719143e543ab88560eaa4e2c6232a951afe1d786be938318dc79f49bf8eea30f24dec0011eb526e60008f5e936f00047a9426b80023cf2131c26b04c50f1e1e3967693670b44b4b49b1833656ca4d5c41f27c10c5621983148ceb5a3433a49a39f220262336c4330cd9175632085d48e47104439146cd8b9e1b32341c4370d0526762038e0c933310e4b3e4727880a1c9a4cbc40528d111c61d7847093073b2c23b493f877655aa2c8c1fb0b211a4618689470d210fb618881372905007e16a899703ee07e4165893f003e0f4c20584132b0e266200fc81d0596267400f8a6703c607a44c1899f14e9007e4d1893111a60b2cbb586f700ea007c0fd948708720fb49c349319262518456b49a3859607e44d193c512a5268e165899d133f572c469499d83f207d4b55493f85aa265c165891f133a24fc1778a7a933b2664af682ec9333224c533443183f207ec3f4843107e1265e165802912ed264e18396f4930f07dc0fa8223845a088c11c9080922f245c0144985872a0c1cb714915ae1207a448a416582ca077c0eb89b8930318bc00e489f913e2a141cd8a8092f707dc0fa90e321da0894879497785d60b8452049758882078c46289b31306267c30b95571359254e4a98a0f03d228a24a9c1d703aa2b5a4a5c9c313e61c744fc494590262b8a4a1c3b529a124fe179842d0d76117c48b492b83f607d42078342924f07dc0fd83b51cb922e60fd81f52a25224e0ee82de8f531eaca5442df85be078c4bb42df91260b7c22086770d0207d40f489ed00d20eec17687d310265ddcaef87d085bf0b7c0fa830d088201a44a142df9126272420b866f0d02278430c82df0f2a1ea41dd892705960e6c35842df93c2224c4e4841703ee0b7c1c983bb0fca271c3cd8663059624ac111823b25050b7e4a289e11126272422082df00d2271c4f68821072a1e6ca5089d70b8e4bb216fc94513f2278430c88931392105c1fd867d0cde07ec0fa83452eee103c16f81e913da206c49f87e713e61c3c36c88b92dba002c4ab895f12c6577c4309361107222c44dc95b70eb6111431b87190a660d5470d81bc85bf0b7c4df49459026250e0f489ec92830e6c222489383ee11040fd83b51cba224c4dc493f93ce26fc1fd89c9082e0e6c16f844511564d8474e881313f124ee0f48a929263078c4984809860e2022498c1e9134d13f60cd84fc85470a8c8fd492f8c5e201a48cc24f0e3a0a9a27ec7e9087a4e62014c02909fa0f4c0fb81fb03ea0ee448c8344924f07dc0fa89198fbe0fba406c6132f2d13f6014842d086210bc33e86770cde2074406870f09fa27fc5178a35140a0b4448c44fd83ae13f23bfc24f284513f64698029085a10ac218842f0cfa19dc337868114aa2d1c5148aaf14ea2a4c0cb8637060e100440e877f20591176108835e80531174014845f8fca113222ec02907b6114a226c1f703ea113422e8fa2889b07dc0fa84fd08be3d5a14ec3b908a500a614e844d03f207ec01483f0853b114c206829d137e207c0ef8a54853b0a7440e87050e022c3a46bc92720dd08be11790788d271a4c46b924f044e427a495c1f703ea47f491c822f23d524a63ec8388924f08c48ed4923845a1476847822724810a7603a9399081a006c04a81f703ea0a7473f85e721f647e492680d301724ae48a2851d04524b1a28ec4d922650a7603a939908121034469801b012a39fc06280dd01a2445486d851d03ee034487881f90582446c14e8a7503be270a490c70114a900a600a801b03320254014491783f207ec205976b2ebe0fc246bc23904464232469c81f00d105ce0b9817502fa05fc82e417391a6429c0b9905e91a705ec0b8917c9147228c469816702e2458a469c8a320be058c83348a382ea05f40b59058850305ec0b391b284e3257c4b18881116209c41e4844480d3206c140806911a621e445148d3931e07744bb88798c4a5e8a034c28111a6204c0348987131e26b44d983f505e22314ab193bb0e3a260a034c281002a01a446981e3157219dc33781f703ea1bac8f3922f077e171443c8ace91a70a04a4348c59582078c4cc48a383c6076c4e842ed9126235c507428185da153c17688d30cee19bc00a881f0cae5e8c03586eb11460a044f989d113b6275c1fd82f1056f1b7c7b4428183ee07d433b866f0dd6005403591e707262bc4002867d0e1a07ec48f93c30b2a104c165830105024d6c9dd82b7030a03cc4628add1582283c36f86ff22bd231620a81d51412198c50f48a383ee07d418188c5122e5602176c81b1026207c46988a312c622c449083fb28be271c4f989f9083a0bb2490c67d0cde206c386881f0d02274456e88c515824f0c29f86ff0f522b1c9f39344914724841fd945f114627ca490ca8515ba5b0c56048d39036) (q (ReplayFast.packedGroup 6 0x4d94b2e4677a77603ca336d1b1237216648d9465d8de25a9231ec6a30de6008a00ac01513b1175600a87fc8b9f00543b445ab802a1dc22cbc0150f0d154600a87788a5300543f74527802a1ef2157c015055d001e00a80068a3b005439a44fd802a1c92238c0152d6d118e00a872288bf005438a4431802a1b321d4c0150d910dce00a868c86bb0054344433b802a1a1209dc0150275071600a81c4866700543414331802a19fa193c0150cf50c5600a866c85db005432e42bf802a18f215cc0150ba90ad600a85ce852f00542d5428b802a165a134c0151361099e00a855084cb00541b94245802a14a211bc01508e108b600a846283f700541d441f9802a0cea0fbc015066107d600a831482cb005415f412f802a0ad204dc015052d01b600a826680d300541324029802a0cca011c0150489007e00a802280370b640ee8b52802b07d400a81f700d2006c014801f00ce1132014c09b003601a40fb801503f600a41c4801f00da0bb448b806704d100a603481f703ea0fbc3ef801b2eee234c00f806d00520bb421a851c805301a40fb81f507de1f7cbbb88d3003600a440e842f123e515a036c06903ee07d41f787df0136006c00a822d252247b4920929b00da135c268920d09324a2c3be8a470082530ca65409b80d207dc0fa80958fb20fba00dc01f00d207dc0fa816507de005404d87df003608b48f692412532240c896806b0efa4a2c24c92910082159c52388b5283a532c3ec929a803702541e9801b088201a40fb81f502ca0fbc0fd828a8137025400d840f046d025603481f703ea05941f787df003619dc04a8441002a24ec218812f00d207dc0fa822d0d260c8c00f88d6812b01a40fb81f502ca0fbc0fd809a803701a40fb81f502ca0fbc0fd801b012a07e41e98413082229044bb8a8503fe47b4145c929113d07e600d816503f607e4b4e806903ee07d40b283ef003602540fc8a4112ee19f415c828b0ef6066454287df0a4e07fc9cc91ed23b6227c118892710e610cc83796d1043d0a2e03481f703ea0fbc0fd8add0fbe1c041a2929523f24b341918a8483f3006c04a806903ee07d40b283ef03f213f4bb5828b0519025603481f703ea05941f780290816247c3b7976a8037006c0b28095012e0c9a145c76f0516234c218432780d207d40fc86ed051a103c4698914812b01a400d8029148202544e882e1011a25ea0b2c3bb02c908de4c3889282cb08dc00f8164846f01a422f884c82cb1f940b28a850fc21f8c03481f703ea560411b818711720c9c3ed83b523b646448ff835d154122e603481f703ea47f49278229259121360348449122d1f8e03481f703ea0624226416580d207dc0fa8165089b1f94ac04165912606240c387e511a601a4226844112a624ec1fa87e3109a06241c98069082605949ad976b082a183437b95a08fc706bc0d883d30eef17bc2ef423780d207dc0fa916522d608a48bb422b845608dc83642ed85da1ddc550477d80d207dc0fa91f1248a08949464777873e263a387c7e323f919be21393768a3b19bc28e46ed80d207e40fa950f00511a06aed86812502089c8694681848208a4845466f8cde28a428e973f03a2269a33bc8d32b96224a337d73f12f91476507973f15ad13f6086892a85db0e6c1d3898a82cb0664209939880d301a440e816485bf184caaf8eee83d70c1c1e8416582ca01a416581eb05be0bd453a8ad708322454498895327862c24590861d124e2abca7993850d6224ec3ca810d11710b7e17d816503d60b2c0348ad707f620445a38ad7083a24544988953130e249c21c889f155e577c222935d166107ae0b281e9122a24c44a982df03ea01a43c08009124e2a844088ae312e61ddc3b5877d0e7e19bc0fb81eb2776299c17d93c315822b1c9f3821124ea49c493292730dda1a3c11f846724aa1ebc3ed927885bf07a429e8ac08537103ca5f41f18c4a1e04a244165903601a6034816515ba07a40ee81e3168227cc4cf89ac82cb01a40b2881f168105960ef81e503ae27cc4d68a2f033210347588ec5085e2cdc59393990b76155c2fa939d270203c401a8a9880d30a6c0b2867d0cde07c40ee82df08261c3428e808708620bb40344431904213f44a9406983ba0b7c03484fd11a63b2cae588c50dfe25d20f8c29b02ca19f433781f114ce10c4209870d1582147437f861d010e555c57184fd1026254a218c16503e2299c48a89d10c422b0437f808f2aae25120f8c16503e205949dd895305db4eec034d4872b9601a214dc165060507c69dd82ec82cb113c14d844b02ca4e64218867d0cee1cf40fb845113721a040f886ff162a1c7453646818cfa19bc3864165853605942258451033628144f2881514690a6e0b2867d0cde0bcc387829b033622ec08b429b8cde19f4179870f02ca112c0fb939908a207c438093bb13fd0596225867d0cde06e414d82f30e1e207c4609399037219f433b866f0d02075c0e78165124240e44d38987137a07fc54948c18332230408b429b8372112c33e86770cde1a048a589c303ae0a6c40c867d0cee1cf405181c913ce4e640cc894b1dc5279e2fa97a300090a6e05186810cde19f40dc867722960a6c21893990e7a2d1c38e8ee49387270c0eb8a74938719f433b88190e7a07244e18199273217f430380050a9614b24f2c67d0cee07dc0fa87fb0e7a) (ReplayFast.packedGroup 6 0x164c22b894b1fe616dc49d8e7092971f8c46d8457126224ee307845508b6115c0b3817111261d52498cff3099639c22dbc0492efa16da46dc60f0c66115422d81638f6a22e4470816290bf10bc3bb939c9053183c22a845b2fa203c42b8952d0ca520660f28b488fc7072c0f28b49102a072c2d3c1e315b1058e0b18570855716f407941cb903e1f8c15588290396116c22b8abb15a216f42d3899110262b9431988191422554c55185a188461ecc2d088372b912066414881315ca065c1558ad10c66169c4c887e303962aec2de845b08b2206c56f86190faa24ac40c84c3123e25a4543811d0f562a8c79480c914d1169e41485a703b6274a3dac45b08b218cc42745a78fc60aac4148ad103962aec2de845508b6236c2d388ed11c6177630c85708b4f0aac4148ad10b4e2b9431987e303962aec2de845b08ae17742d18a11023a048c31f87b48b4f236c3f182ab10522b440e58abb0b7a115422d845710be284421e94c7126604744608a430c3210142b888e111ca23ac4ae85a70f561cac9c58ade91b718943f1882901e203d47a18a8690bf1f8c15588290ef62b423f1c81f10521f8c4098ae48987116c22b84c28fc71f8c414881f1592274c414885f142218ec0cb82ab10522b443198717103614cc56f85211585217e4148ecb150e18fc40d8adf10be26440d995d307a6523403d81c50bbd217e41185330c7e0aac4148ad1138e2a8c21a85df12b6230452187010ee22b0a425c61d11711f8e40f81a1032a0aac414845b08b22b443198ac30c3e210c4b087e28f6b1ed455147e39052206c3f148198c6622e201cc0390ae1148622a845b08b21874290478796023b144cd42ab903e0aaa3b8c45508b21874ad395ba855718e415586250cb2153c4148771039e284456182ab15be20a49dd8a690c4a187448b8e150f0e0fcc5218a8728e64d6c049810701360c9a3b8c829158618e415589912b962a1c3b88adf0c3a1e1e20089168ee31894ac442ab9052072c22a84590f0e206440f89d315762b0c0ed81c90a72023c4c88a110a0a04fcaef95e111a2236c21c809f110a212c42f8a690556206c56f42ab85ba0aac06f83c300b21dc40d44819905224c440a89fb103207247588a369263274c57281db039226443658a108a431bfc2904819903227ea45cc45b08ae22e2428c639296520a640d882910a2078c4cd4929800a182a414c8511052204c58b48c5887a0a2a414c8c505e224a40ee841d277618fc9be8851154e29bc4ee871d1046572c54583f5072a4e142228b01115620a49b096e9160924a642881d51435231658888519026231414f892910a2276c51881d1135d214649488c50c460a7c49886231276574c9e1808708aa214450089451391214630e845508b611640cb863710a222f428289458a66504a02fc53900bd20a6af0813f0ab220a2494c8c5053e24a40ee89f5277629f470a8a5d2786078c4d749298c7e23142a78716918b251449488c48b2f104c2ca80930b2e4d6a494c81b129624a430b829f12562a6cae581dd13e924ae22a845b1dde1e6ca1549299252078c495494b928a252c14f89530b9616f440d89af16720774af095df13ea0f4c3128faf015e00a24a9c29f0396206c57c48c5853e2ca40dc81dd0a9e23124a5c29f10362ca24a2c29f03aa206c518493b83aa07744dd4931ab162d32261c7232239017e22a845700be130a495c29f2b7226ba494c1e303ba25e2493c637109d245622a845912292486080813a923f116c22c86332a8a3a720e5c54b039524561fd861d1229230631284130b2a1fbe2e7935a853f0fec30e891683970a7c0ee87791182072c3f7891f103627d248fc29f07f6277448bc45508b214fc48ac6ff2b4e3d620e5c87910260a7c1fd81cb137627ec4f4891512f2554c4e5881b1d3a2774b8e89f4922b078c14f48d785b25082469c4892f16259c2b08264918b278c4118a209183187430c8b00917717c43dc48b98e4623b42d148b5ab761c1444fc95f117a142a449c8ed11c615c214fc81f053d21367588978853f072c508854b10362b7c41189d31586115422c853f053d20660ed89b48ef718d40cb845b08b216fc3ea877a9017116c22b87b30b511ff624495032c311fbe31294a48ef723b42ee41cb9036072c3bd47e395be1df44e9477baf4617c42f9860d0c4a1ff431b86350ef61f8c3f78b168fc7152c40c87e315a11fbe2038455169a14fc3f747fd832e115422d8459109e23443fe81c913ea14fcacd47fd903e2b0a3f7c08f0d891f8eb0c880b29511ef637f8b288397072c0cb845b08b25e8c306862513ba206c40989f513f61bfc31b95d48f0f188430e89dc8efb1bfc7dd477b93a620644fd429f8dfe0a7a3bcc6232f451dc6078818a8edf550c2f645dd88b6115c09085a28af31914ab745758aea17742bc472b8c8e1caa097c30b075e59ac097825e8ed309e404c47358622007a275c9df0c4e066424484ea8e4b277c3208627033215642d794a909d71254002918f09d613b400a472388b2116c41647159956075c6e146f3aeee58ca378c041093a532ca618a468ddb18fc366c33b0bbd1b262ce859923611a4e34990a7044e481a349c225046241da346d1e5047a495a344c01f022a0464049970e8d0b104c0da46838c320e5cabf467f84aa0b2233ec3dd273519ee49a893726c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e8c1e983db0ec2177c03f809a810719142ac81090b6e020c04d801f091e15e22dbc6450ab2189c0cc81c126da1d9404d83e32a291686127866e88af1c143b8429f853e017a1e7c7a910090a7e45a864503d219444c881631342171c4ca899b0c5e184c22d845708b20f3c427829f09123fba1e7c61308aa116446885030dfe20744d7429f8c5e184c22d8459109e0f1448b854d135d017e02f829f0b420f3c2db81e50cd21cac45ac1d712fd1cae334864503d222e44c846698c5e075c45a8eb12bbe0f4c0d981e90c26115422c8ac90e562a1cab0808711c219a456148e18a7a2b0a45ac61308aa11640f48a111d8a28843958a0b2ac2286c04388e08bbb079c56445b7960a1774547872b163a16dc30993c311e2574a2eec62f160a3b2c58e861308aa116447a853d0ca6243445288e30a0a22d42ee48f583d22b42478c0871136293a2dbc1e513490f3e14f805f03962ccc2db89a9079e2b640ea8a2b03962b64aef843914ee0b641e981b31646579c558938510322a521e7c1cb053e168402f8b33039616dc4d48eb1145618dc0cb8ec51646115422d84590c321f541e7884f10c60edc086956111a22c2c0438505031a031c08e89c08b6f072c0f18ad90b6e235632288b98a5610bc2ef814904c9177622a845b0bb922d6043954e909b173c2ef45a180be072c2d0865b109a205456c484d909a2054568484d902a21344088ade909b2054309845b08b2213450881970c62213c48586530a762b0a426c81503ca1b2c4c848298a76245232dc1cb03d207540f18b3314561b2c4d445a1853e2c5c0e58b490a7a184c22a845b08b2196c043850511aa22f4472895f03d22b9420685a1165a15c42b780f10f2a1e6c54f83b906920d1c1ee845304fa56ec530465b83962d2441480f12fa2196a414c1cb169214f4309845508b61164414850311aa22f4472895f0ae22cb42d096dd15c920a60e58b490dfe2d3440e865a903304fc086879c8cb707a457245a19d8a26d40e58818898715840a4810723e50a7e26189d300be27a40e589ef03ae079442689ba80bf0a7c32d89d300be20544fd405f853e20a44dd805f0b42595c4e54829853e072c0eb89ee8cb70a7c261c1cb03d227ba14fc05f1052196c14f862d0b4e115422c81e9158614f4329940f121a290c45284132b86141214fc65b1052169c0e58b0b15b20a7c52b87050122212a14fc41303960a7c5a1935b0bde130c4088b488987072c2d08ab126fa130a425c45508b2227cb6e45a18c66116c22b85a08cb720a42d381cb08aa1164be88087116a2c2c32d85050a1614fc3828b4314ae205c04982f916921f8c1f3863314562ac40cb81291095196e0e58ec51646115422d88d111aa4d84472856f0f2a1e6c40a8a951692196c74e8ab0916b20a42d388b51172075c50d48b9a73a17bcbe8885f085e4db4b148135116f01ec00f48b58c5a5f44043845508b22382414c5a708aa1164078810f021a22dc4148087116a18b445c8b0111c314f433448b9916a18b42d3845508b615c4471890d1256194c29e8a8a916b072c45a48b7821a043c0e588b5021e043445b80f10b4e22e446dc1e9159122e6316845508b615c4471890d0a7a194a414c10d021e20a445bcb010e562a2a414c10d021e072c41488b596461cac54a4829821e14f43bd81d70c5a20a451045a78396184c2d3489d902a28da44dc45508b222d2449c95f2b75210e22a8459140222d450d47e3838a217a1e7c1cb16460f3c54a47b583d228423bdc42f05151dbe0ea8ad88eab10e412281be8e57186449544c383aa28aa1e7c45508b6116430c879b0edd07660e294c680bf072c02f89a912f2184c0e589a90c5a164c22d845703b21eacb9584c3136a116422d88ed105a065c4bf843d0c960f3c1e283cb11ea22749b287e32c521cac4d081630f691cae3fa8795023a1eac49589890f8626347c8836307261c82261c1cb135207643d584c283b3072c4d4845708b60764b9588ed0c5a1164814882c83b3164c3aa89b503b226343bd811d02b210f4395477b839626a4316845b08ae1f8c2d181290ef507663aa89b5039626a421b872b108625fc0ec88151321210e08e94c713691f8e22d845911da20b40cb877ba98e25fa395c1cb135218b422d84570b4620dc48786530e56151c4d74755839626a422a845b08ae1ecc4c6877b134224ac4c48411075e1f8c08e875511da238c2b8856f01e21e54ad447e38616072c4d4838b069a10d44c881d912fd1dee3bd87b59322072c0f489a88ef7072c4d48ea513121004316845b08b210ac3bd897f032e10a442187b512de258448588070fee194c40e8743135d1dee20685d4898718b422d84572e56130c41b83cb2b9119a632986690a09017e0f2805e82cf192c0b1405f80be072c4f78b230396059c2dbc1cf1455169e30e8b0a82e318cc21187b30246202c1cc83071135059e32481cb0b4e058e206842f0a51017e0e5845b08ae1dec3f186330b6e27bc51581630c322c2c0b885ef02ce078c56c842f0bbe04742d188b911e224c445b805f15e505c60e58619033218cc22a845b08ae078c56c939d085e03c42b888e111d61ed42d1811d244e177c7f98e430bf2111a0b1c7e302e218cc22a845b0c32058a0b8c4551fb5059e22a845b08ae059c0b888930b4516de3f1845511b63f6c3f188db0aca) (ReplayFast.packedGroup 6 0x575c71246699c2a38922eec5dd0cb74eec2db45dd902a1772327c1fd0d5d17760f28b9717ce109c40e8be50e3a0b742bc8bd28b9f0b546af45b78b6e2f8c0e78ce68b6f075c0f28b748b4f21d412545798c5e514a290d1d327d201449134505885a10341de93812ac25a742f785f307ca51c4b2544fd8e3219d222dc4390f12177c09a824488b351cc21a86ed00f6256a22bc3b90ea111569c09561021a17c404981c50eee0f74077813a87971c740e943c588724ef21b4c7950fcd0d8e17981fb877250f20e9c3fb05b6502a041c895110a105c16982112bed017e02f81df0105072e1b1823306d106c63e287bb0045044e12d833a8107072c041805f0c42072c02f819503a61c8c47681b1135207ec59981c91456072c0898b49085e19242ef937d023a202c55841fb8396017c0d889a91d62072451541d38396044c5a48637145618cc5998eb1135206c60ed805e8227072c40a808395b2077402fc1cb010627bc02f845b08b2044c59181b11456065c30c81d3166616f42df863515e626a4427895703f62d2448f8eef15622a541da830b08220434ab0818d032659bc09b80930b5507ee0e58083036228ac40a876e83a7072c04181b11456074c4d483c503f62d221e2c0830396017c0898b2303a626a42e58af3036228ac0cb845b08b218dc21481d10faa2b644b4881d1686123c29985211615074e0e5808302262c8c30c81b1145627bc22a8459078a2d240e988d112ae3bbc54a81d52ac22b645858087103a142c37f8b42878b072c041881515b2164c32d41fb902a074456c41d98c82124cbf085b52ba25cba0e9c19708b6116449341b18396020c0898b2313de06c40e981af1616104c52b809103b1074e07881cb010607ec56c8113164627bc30c87bd152a04340e941fb8106072c4f781b102262c8c21797d1275e17bc9b6962901e218640e5808313de1ef454a80a906e506c60e5808302262c8c4f7805f036203c40d681fb15b218641e28b330b7e26a49c087bd15290f162178645109a14aa0fdc1cb0106074c0e5808313de06c40d680f102262c8c22a845b27022a54324937d156218643cd8577107a26120d8c1cb01062c2c04181cb13de021c0898b23036217c42f781d914ae024c0fd8ad903c626a40e2877703820f7407787a283f7072c04189ef0126017c27e87e3166616fc4d441d98c32226a0d8c083039627bc30c845508b24d6c7a18413152a295c3cd8705113e3b3a089c1cb010627bc3138113273a2b640d8935b010e104c52b8b0b0b4e210a0b8c1ab0b6e173c0fd804f0af1044e0e5808313de07640d58113152a043c4d48109078a28ac13285d5126616dc21a8b4902e22cca1e2c1cb010627bc08781cf13510a7e397882083b3072c04189ef0c4e07649d78ad882e305c455841e78b3a4c0a0ecc1cb010627bc08781d383c626a2041c1d30106075c4dd81e90ef6274a0e9c08303ca25e20b3c4952f15020e02f829f03b2020c0b381d30b92205459641678106059c4da8991102226bc414899a82cf17242ee40838106059c0e9c8151369059e2e685c303a622740b383c481070f2c2e685c303ce074c55d8ad1010628421e5c1e913210f1657e80831679076602f829f03b207a433441d98ca2193c309845508b6116422b83cb0dfe22e40ec884f11a2141404395d32ac2205c45a41d98e56193c32888b90c260f2c37f86f708ae065c3c388e111b6065c3c390d71096024c1e281d914410f1630983c50fea1e5477787a9021a1ff2470ca4b14c228042dd86cb149d1e1e9e18ec503d2290a395c64f0ca222e430983cb0dfe115422d84590e56021c28288d1117a213c72487f50f2a4edc0cb878711b72cb451b85bb1dde2cf440c8a9e8f0f115440b810d1df615ac3c348178f0e3bbc3d4472b8c9e194445c861307961bfc22b95d32ac222d440b85bb1dde2a3c365872a902f574c594881711b522e630983cb0dfe115c22a845912be22f428280872ba6558445a87870c261ea43de80f1035e20442098a5c9097574c86b884a916b2cb454f88b914c1212eab081970c26212c45a8a01141622e620994990f7922d62dd843d2bbe204459c484baba6292c5108413052a531c12b81c490871c1442547fd87760d223dec45508b61e6c77787b5a85215da3d4c81115351e1e4088b288cd32c5c40a8ac2853f017c14f86690f5216ec2e1862f0c2619443c381e90f691e1e7628787103a1ef41e547b595922b0c9e1845714851ea62e1862f0c26266c32883cb0dfe26bc0f4881d132119a658286130c5e19441e586ff1672207447a43cb88aa116c22c8503117a257c72487f6853f0a7c317861308b611641e581b32786574ca1d83d307e6021c3ca95df0fea255c427819710850f2e14f805f0cd2171c1e58eb1027e577c20a88190f5212240f48aba8f5318bc2da87ab100a25a49b28eef03d22a1a3d1c07b2a62007a1e5c5c7079607840eb8a172ac2021c086861310860eec04987718b56064a1e5c62f0c26116c22c877107961cac7778957109e065c3da477188b611645448a171dde065cad143cb8c5e184c22a845b08b21cac777879b12ae25749b0884f11ca0f2c2bb880501e21eacb7f939c8e57075c5054669853e236c75881d714410a7e0f2829e891f201440387ab0e321ff2041c6451d961564313819901064dac9ad85890362)) (q (ReplayFast.packedGroup 6 0x75c0f484270a7a1c7c2478cc490134e040f095610be2024c00f814302cd123e3178eef05be255c2e39361091e03ca16bc64505ae1f2e21c936d0bbe029c04d42d791aa0b5a3d7c4130c4e1a140b8935a8f070e64404448f8a9a123a16bc2d703d21e0c0f28bbb171e579c3e58bc50f5e0efc261c4c3064e09940a7880b81361ff612386748f9724cc3e0809f1f02204438c83c117851ebe3c181e503d22e3c16a82d7177614f4322871f17861ebc873936d07be19d404d47afabce2eac5c782110f5e526c5d084c304c91ebe8e9809f227e1e0492a47838bf60b5a394d5e1027e16d43e594a3009e17c400f807b0d0917eeaef83dd2bc204fc054813b124232b216bd3bb05ad1776aef83dd027e510c19342d7abce1774a2595e123a607a40ef8c1b03be07a4a2595e1013e1b2c62695e7186a084416b8c4b027e1ca4ba985fb0a861f843ed83bb0b6a5b9c6158519188a1e6c93b47298a9a234a2fdd13303211776af38eb10a5620542ee42d785ae1c74b7d82188bbb027c0ef81e516aa2d4c5b1821105aa18bc40e8b611e521c74b7d45cfa2ba02fc867405f80be207c02f881b0b9d017e2fd881d00be177417782e11a6919a60eb81df17fd17762ee85fb0ef619a46738827105235e2334c5dd0bf61dec0eb88270f0517ee02f82eb08db11b46ff81d71981173e02f82eb00be0bbc700446da776173a0e2c43904aa104c2368755048a07142fd936c88db04d4080846c8b9f017c17585cf00bd0d961b2896a854f1c7412782a712ad14161838de2858b02fc84f405f80be207c2ee805f058a19a40ee872927761ebcac586250a091ebe0ea8ce88e534eec28281d50c4a5e8c9dd83fb19ae0adc6664669a776330433481c9188d19a6312958b2b96365420086251bde38047b497a30dbe3792282c1d517fd0f2e312841300524d6c0088920858b0b1440d805e858b0b1428283cb03ba31941fd8c6718421c74ab18c56879714141628d5f1c02380c623871d080e558c6f742c58a0a017c2ee95cb0c4a1ca417f866903aa1c4c3fe94490a660f2c1628d7b1c2a389a162c53307f61ebc95f82c50a96202a162c2c507f635bc714871d0cf61d5a405ce15012227247b484b51ad10f2e67a8d351a6e0f2c6934729ab96189420980290d0a4d6c00880870cd2075449087288cd3357c7008d951c0637bc38e97108a0b204c02fc05f0882202c334850518c607249dd8ce68a0b017c220880b0bba1034230866900be110440585dd1d8a38c430c8e3b102a38f41de86bb1a6610149dd870119ce1fdc4ab895f26c22204adb87190a0a36cc0ff96651c4914161de86bb081a1414086830b2cdd19a602f84411016075c0ef866927762ffa334c84b00be11040eb880b0bba1034334979108c23b1466f861319d2209c2a38c7d00561c041de895f12c2220441c88cb0eb6194c6748c7d0e02335c3898091139259940f78569047e328c086917e9097205402f466980be11049dd880a80bf19a4425805f1099212e0f4866880bf4eec02f48178eaa17e408092288cd3205c02fc05f109619a4426c1d519cd19a6425805f0bba07746318d790cd24f0c71884552cae36cc9c28dd88cd319a4699484b83d2017a162c41d0589209e1de86ba902f37fc0eb88169017017c413880a9087100c41ed49711b120c638e866e901735e44058ce71053028c71288151c7a20743bb8e3a904f075c40587839922335c40a8ceb0e3e2074674471f8a7a1bfc4c0470b84321bb69d18eee80bf357c3768dff03be311c0eb8cc10bba37bc29e8d5f104e20a49e18df71bde1cfc56696571022370470195e5083e11546ca8eef05be255c2e393611bca2014403854d0dd21c6438f8783256e1c2c02f93e708d24a7a077c0930be204ec0e280ee9053357c4138def0a7a4f0c6fb8d5f2cae370410888291b2a1e6c1cb87812b1e49dc3f092549053104cab083bb021a1644b2448279c02151c6f786ff130223147014665881a11861de846089ff0bcc27f44e989d21992007c00f0cc9205e9dd8cc0825f103c0cd830b027a10d4af194c9075204ba13dc27504f60fc2405c42f051617723fecc9119ae385463e47e3821a06323d7c6ff0e02349a2eec5b70f5e196c5e985dd03aa2dd22eec3fb03ba2d7431285dd17061654209859701264d6c5cb855105b210f45f386252f462f2c29c95970fc5177670a85dc8fc756e45f243138fd60c4a2cbc6250b2d1ebe0f1865a80bf017c3d747bd80be20c23ddc05f10b9199602f8664801f017c00747a980be209a395c41308b1196e32d85b7103e2efa32dc72b0cb51e8e37f962e8f0f18643cd87f88eef1c741e0c6ff0a7e0b74a05875707860f049b84727859e093c393476f8f421e9415a465b8cb6076c623465b8e56196a3afc4051ef91cae40f85b68e5333ac6748cd719221874b60465b8cb6073c660465ba77616dcadc865a8e47104422c465b8b6e149c6af85271c02196c376cd191c2a37ba32dc5270c4a104c342935b1bde021c049861d0dfe1544aab843d1c0516de32d8be30b6e078c6ff46af8826175232dc5b703ca07a45df42c5883235f20b2c2f504aa104c21c819b0e523e940b282c50ebe02b4053865b27dd19d6276963c8cb717d423145dda7762e5a2dbc8150b6d0d8618383608b6f177471e865b0bba16dc2178d79084e207471d871d05ba) (q (ReplayFast.packedGroup 6 0x26244dd81e507c214ac04f89db016a17224edc0b50eee276670a8b868fc713943f143e183ca173431781e5131202d44c283e113a71934a3549b98c22232c454959e87c314ec1f04989903a26ea4c2c1d716c917360eb8b7a8b9338545c44151ab7632020a5c15102960a5a275c9850b9a17246b3414f979e119c5f040158332189c27587e3134a053c27680148ec71d8c4c44085848e02124d6c19d2dad020e1cd80828f4718743d1401b83c6006a4cac9ad137122d620989948fc70664b6c433f867e22d23dbc3b70fc516fe2df87b692a7106c4a949d18086019a474c64111d11d86354876084e30fdc13849cb8832107420d8c9688d714f45dd44698dfe5b720d8c7c90361003e2358469001d26ee0f489ba93872f7c5d39385137d26f604d85de904b0fdc41249bb83ca02d4b9449b99372358c1748cf293730b741678d1c936b33cc0488d5a936337cc1748d1491374db41ef889b0ec91e962b187a5004526be6b28d1f1c2a37d24d6c2f105b20b9467c49a98fb616d200ac9df0029269e3ed85b2911f1f6c44741cd84aa0732141c283134e5e2a3c7c9432b891c2e3c7870a934f0a0c8ce49a58fda5a2a4d0c22129d60a3a39ac84b0f710d2e351834a816f450c84c80b721f1073610a8735039a0fc24cfc04b2791266e1199246932b51b44264991808a0124ab746eb891254aa0a5c14b0dd505de0bb89950ace15a44c89161241a427c118924e932b425c94882312491264682d916d046245aa4c7d291257a08cc924479187e21e443c785b2927724ec961498183263ae426f4693aa22136a346c9810d261a324c6c98d131e26044c882252106159c8464991a0fa159c839498f847a08c48f591e50ace477a4c6d201131a1a4c11390ac931b497c92b856724a1262e004898b047e0894938498ba5c608a492a48dd8cce2372302c6050f212626a3f97cc90db06744364797aa5e069a117c05d2b021e5c117906c930f14443054985972a171c5c849818d26421a4bfc47509bd25f6a3a804b0f9d25ee02485b08a1b1564286488f8f221904a54888f000a0fc23c8c6030f220fc2042c01f109a021233ac2570ce906c60d8878f299109d6000840b04ea4d42447c7910b5e16cc24a93c88ff3223c3fc4979898212d485949779b7e36f42338dba92eb04fcaf083a90f3925ce2ac85af00a652ca4a9c41d082e32e24a5c547130124ee8ba856d2541162e036858a92630674b3c44dd89c2137434f93e69257012c9e34927874606ba48fc41326b5245e180904c922b0b641788b9a921f0bc416c8c9482a7054c0a5801e91730af445c48f58dfe0b743ab48f18a8e14f46f948ed89125422470c84d0d09234e4698f1291b717c491648d3ab2250ea45cc30b072122d600096169017107421396a88747024c04d439d873a2edc1ca8ba88293053c0a4880a873b0e741d18d8c913f1f642da489d80020a5244dc5f3010921d624a896690bb5cbcbc544eb8ab213acbc5484b8286212a426c093003d1f2e0a185b10092062a286c4130be2158408c935a8a0337b47778d9085af19143e540b58c9a0b5c05a96fd28ae077c1c5c1d7103a300c40a8c05077a1aec5f8871f17f502d616b838b03ca075c5b880b52e6a1aec179842d04aa104c326881506c620741d987db0fca2dec5b4946b16d60bbc21184010af23da438c86df0a1a14047d9872501e602c436a866700ce4f9c26f438b816a209c1c547cf892a16d2396c01f2a461f6c0e5438b83d2075c16b80b50716571c663438b871619343fd882088c314d4a06438b882602d423082d703ae07a465e853d082606cc65f80b505ea202464d838b198e1cb4805438b8c5e02d412a82d70c9a0b7c3cd8eef0802171c4ab895d01e64d84446884d0e2a1f240a28433076a1dcc1c59523060a1f3a426c41308460c1c40287ab2a461f3c9ad81af0be217bc04985b3109704e400f47cf882603c4080832f003e07f4321c0930519123e09c8101031902d624782d703ca075c05a88090c851c2e12383f0816b075c0f2848f05ae02d4321cb6703ca075c5b8881516f6193438f881d28d502d6247881d1d8a20540eb82d7016a323466d8cdd193e1c2c66a40b5891e2074762881503ae0b5c05a8ce519c61c7c64740b585ae123c40a853d03ae02d46428c971dde18bc4ab82df26c2171c07984892a12321c2118805100e1eac38c9523295217c4321972e816b184c05a41cb803e16acae640b58a7a123c40e83bd102a075c16b864d0f9e32a467884011dde0b7437f895712be3da4ab18895117a1c640e580870126142427296a72de602d20e5c48f103a3b1440a82d70c9a1a142f885f32d4e212c2a9851929525424bc587ab1972047420f83070395212eb0c80f308ee171cb1847cf8c8214f40eb82d70c9a18bc38f8427194e3bbc16f89570b8e4d840798805100e12243d587192a0616bca9196a70be2190ea3a8684891f0b5cb9a880903ae07a416b8c9b2e6a123c6638643197a184429e8413036632fc644864d08023bbc3cd895d12be223445e8811198a1bfc16e940b2af61c6436c87cf0e2a0c1c32184130f82203c1ef884b26b606bc2f885f30b5e1efc28c96a690973c5c20080f12a9a0cbc1c981fd0fce212c04380930a12007c27296f3058d212e20981b310535c6414a448f83ae07a465e8413036632fc64488091936) (ReplayFast.packedGroup 6 0x4a0248ad235046647a247dd2f1241608a492d48eb91d623ec11e823f21a523ee855824125e123ae9059235049241ea468c8d112f227c2468c4af097612f485b48c9a18e5d4425490bc91235e6486245cba19a4d2411a927c82af014c0ab457598fe07fc652432d865a119c2e58891119215d235fc6330d7d041618881052b0520961da94e68f0b0b4466945378a6e1e121fbc3f7104922a645496948f5f0eb42d14725a7ea5cbc32089d710b91bee20e93788107020c1cd82d31156508233dc39b196919be21b96ce8b470c2cb4f425f886e23ec12f9347101d03ee29b80fa85b7040c00f414985b6207c0a444698146332a231d3a31e510e7674e93632d1d05260a4881b05b5074e23380911391053eb1395ba82930b6c2d1867b029e2f5c5dd81dd16b62eec17886250b2a165c5c9841308b22ebc0e980af0291074e04988b508c6074c5e841499776104c1788597172618949ad85950126154421e8bd92f462f1c2a2871d242e052402f95fb12da20e436f875883a74e145d1414f85b6168c33d814f10262f145e193bb0eee2e3a0a7c2db0b4619ec0a781dd16c2165c2098b9b122a116420c8813176a2fb40e98e9d17ca1ebc26189c283a70fec4b888b11281053e33d93bb1026053c37d841d0a7e07745a986250b2a104cbd1808708b22e441fd861d08d226f436289570bca119c9b08805172a1ebc4fb414f8cf64eec4f684190cde053c38e853f03a5053e4098a050a7e18942ca83fb0c3a11a4bd1808712c61b14458814f088a3b2c1ce466f902618fc21a95e712b6177c02f809f1182281438e86330cde0f0cb8f46fb940a165c5ce467b8cf62eec4098b6d178a5214a23862508261654043863b2f4603cc30e86ff0eee2e3c4688bbd1d9651b445a8ba104ce1004b6186fb12ae257c38c9361117a3aa43d187ab09ca1c94298805f1226014c74e9131175523462ca80870c4a14fc37f80930332119c07f86c511a210049b08ba11d5256dc11b84630f561c645d580b10f66017c16384952a0519ee33d88ea937b0fec3d1953b1eb119eea4282f1288e1894bd180f307f60ada2d1c2db0b4619ec5eb89d927762e6a33dc67b177626f49dd8b8e937b38545bf467b87f60bc44de8b810e0207745ad862510262f6420e93bb17261c7433d97a30eae15145e349bd902626f45c4877727762df24dec3fb1eb2257c44086ff05e226f2502c1dd16c5209641295bc8b470b6ca4285a3177623ae0ea8b708b471bfc5028b7f05d2024429f840516da511c31295bb1ed227244ab895f10265e8c9b088eb109222f45e280f30f4618dc75480ff096a12e424f85e90f562ef406f87250376168c02f4a058dfe18741fd82f108d2257c44081d516ca26f6b3280911ed208fc13848af896a4afa412c8af10490b6e4de881d05b527ee038972c937b0b6c5ea8bc1280a5144502881117d626f416c938e937b27ec5c28bc11766105c5038ba5137a3a742618be2940f105c1fd83950cc611145ee88ab0f5e4d84b504a05886a280e324936d0bbe2806054833a93ff0e8433149fb9c2a4e3a4dec3fb12e222c4af984448e4319144de42db97aa0b6c3908f0708162fa44fd8b99085a095417986bb27760e4c5bb8363102a0ecc4478ba517d62ecc4c98be293f71ddc40a8bea8eef187437f87770172555a390cbd517d20b6c5c282e901221c0c38984051eb23da44af888113ba59945d2823f04820ee4855949d22090b6e4fe89fb17aa2e64a02841328a220845e08be905b6192c21e89330a5258a404f8bdd07821c64b1a8f810fa61f0c0548bb3270a1c845d249fb93f627f69dd945093f72e645c28e1517a927e631b971e93ef2e343d98b9693eb0e6c1d08b9e87af0f5c12d8fc293e70244381887d0bb6555a4f8d307267612dc86349efa61a4c642ce91be8ecf5dfc1c7876693db0b7448a8b8e83d710040f5434b8f2e0f941a549eba7765c9a4f4c84d0b2922e630e84688667192c21e94c72c5257d214dc7010056525c4ee4205875e0c2c0cd820505360964a5b87a106650eae74e812307550486091812119551afe09187b3272109fe3e186bf04fe4d1c7c0445d85b63052102c19b05360ebc102919686cf107c22e422d8fca48ba102c7e9081e3db412b84370616066ca648205045a0cec7c088b906cd279e12d852a93cb0f941eb83468227044c7b649e390da04623fec3af086a097c0a68147067609943fe46af886a1aba13ac5910f2a09d41a2445d873e11721d5c7b32b5d0d361a683ab00a25204b3749df881a0eca4eec2e303dd106e9dd8c1a8793107420d8cdc82c70f240b193bb079d276e0f48b7e8793058c9dd9735102a075c0f28b7b03be2d44206881d16f2075c0f280b516ca1c0c174853d0c5e077c5a880910c22503c01584051392239c7b4895726d20f2425a93610e3220145b787ab091252a4b9785f11f5d0d764ef835c8daf0b8c36b49bb85c207ba4c4c705190114ae219943689d7119c64e41cd800207321f0c6ff1805058e4dd881502c613ac1f081e5172513ae0b181e517b10f860b189bb0c5e02d41e7852b013e07945c0824f059e19bc38e881d17ad0f3e0eb81e516e1058e1f0816303ca2e720b1c3e1137618bc05a853d0b921914af3852b03ca2e345be842303be2d4c20681631f5e17c4add940f12ae13ac9b083ce8b93075c0f28b6687c3)))) (q (q (ReplayFast.packedGroup 6 0x28521a6c1e9241105460ef81e9189900ae18b815114464eec015432186ca3a72015c31702a2288c216840903ae193450b940703320ee440a881d287a284ca3582cb080a1c04015895712be4d84440816300be3a74190834d06161f4c1c79666864307945b54151862e28dc0a842bb83be30420a8c1d7062e0c8408697d1010e205440e81510b92287466d883d18f10546190881d102a0434be8815d270217bc2f883b70812075c216943d0e621a74b4e82cb03261e741f2947100d6275c164871909061cdc2bc8cf10eea05443178423057515e620294888907320c6398c8118f2108c2bc4321903a075c40a8a3914760c5cbd8802b12ae4d8419085c91e52287a190c1d714765ec4015895726c21c0440a83b7081210b4a1e8691059601d42418a3d0ca220d436c86df01e60c8433485bb19ca3a746584321947207840ef8c0517ea108c402848914661eac1904a3daf6200ac4b088cb1472151c3294483861656d4a698315207a44ec2414a3b83be2fba51cc62f143d28de9dd812e946b164c34e47b78056312a39bc5330dd505460a88cda8e6304342088199061610cc514882a8d3b0eec08697d102ba5dd42d1815f0f6d0afe1dd85630f82402c39b8731057e1e9434e87e6946716ac04e873284171ebc08684112cde57744f283dd0416099c33396012bfe0c0c518c72f05910b6e1a2800105b505be397816e85b70c2cada89e705b528be025969093cf067c4f34a2daac25dd40ae815e8ecf37d474e8dbc869b0c2c204834c89070c2c295838f80020d121bbd77f0ece0e3c2418376894f129c9944a2ba1a2419c2cf90be9453534c18a49d993b22f123a7d1c90b3e4c7a3a2d2c10e9e1d143a493488e9f4d3c3a7934a944f4c4c2cf91bc944728143b4812f14465cd21b9c373035d288e0eb881503ca2deca038ecb16e6184c2dd81f3103a2de20f9c62d0a8e07ccafd4a218cd6199c3e84a1b99c600ac63d4a0580be28143b4812f143620740eb80b5102a287250fc1df1809287670a8c810e3e320a50dc1d7140a1da40978a1a906b20d40154a1b816a205463c8cdd103a170c66d4a1783ca2d9241ec24f05a220f40154a1383ca2dea508c1e9141f075c65e4a0d816a5cda505cc7b0b8e31da502ca0500bd282670a8c80940f075c6624a0583d21da409781d7016a5cec63a49f78e3a16823b4c12f0b92075c64245c98b9204bc0eb89ed102a325c3178769021a3b14be88c8d191e021c29e8a05103a02d440c8c951922321c37f85bb13ee3a72502cc8d0a7a0434be880871d8a323c637881d0e0a503c4e48c950e2615a417482fd22f127de4dc896e93db075c0f48c888a83184c01585412abd25d61ee83b708125a7240cd3810bea04340cc83b7081210ac18583e704f6547a3b4c1d703be2fc203ec07d0ed1172609785c885cf301c1738c24866707cc74e412f825e07a419988190ef635024a5c81d140920663bd881908aa252a40cccf3129623146b2862f1ab614f420881b31032357402f85bb281d252e0ef8c1a866704bc4ba8333025e0ee40b181e503be252c5a9497583ca2e2a199c12f03d2097e0f28b8e825f097c462825f066607a409780b50ef6366c6ca95e50c2625d49e18d911b2614f42dd86532cae242cb128d82866727b409781e9102a0cca4f6c25f13da04bc4fb8a0503be302461985c3186128161de82fd0d7927de40e89ed825e07a4199ccfd059e093c4738d9084bf0ccc09781e904bd25d60ef8c2a84bf205412f4333825e0ccc0f28ba317521c7c5d3480d840e0fba35ec42f0ea10cce0f4812f103a097e0f28ba0825f097c462812e84ff151c2dd871084bf04bc40a812f0c9610f43f4819b289624cca639629082202a40b18373035e097c13f86bd04f20ccc3f0845e84bf192c4d183af04bd09d63d98dc4825f07a413a81df0ef604ba3fed3812ac211542f794712cbd1ad612782cf2cb619be3ca866e825f16dc626862f0776184c35a80b5025e311c61a8e9d0f6625ac4b788371196310c29e86530b76192462287a702161ff49b646b58c5e0eec606975d049e1ad461a8975188e3a743d9896912d64d9441b880d0f2a0a2c3fec975188e0eec1ee83d3127e3114736811d068e040c19346b5884e0c2caf186b51cba027c3d5820f100a4dcc15245b78b2210441dd84552d3909d60ef81e904ea07945ab8bc5084e18bc309864d02c6017c5dd97270a7a2dfc2db880512de232c76589ec8b6f1eac3d987fd175509d61dc81e504ea16dc0b1894b885e1d4420486492cbe177cb1480a906e65f44bfb951f2be9170e380894a8b6f16dc40e8b608b6f1c7c5ad4275877219345b1881d1d96184c5f6854704ea16dc31685c30ca509d621787510812066c486936500562e245ec86ff04ea507a2dbc1630b6d27b60e1865293b33a745d549c3842249222e1c5c30b762f8222ec43506160eb4b0842cd859a11724dec5470a7a2f5a477c11d0f663a744778e6c93030b4c4adc39b0df51e16a38936c8cdf1644785425f8f86097a2b9c66f0e32524a190c9810fcd08268bc8321064a47e410492cc863b100418e4319826e5af2136c4010f3618644ad85570b7a15ca131c24f0e0209b418c82630f0925e64eb85b292b71e6c81f46cd886a1b32136cc8b06365a1c136494188a2482a48ac8812a2d2246468889091f723ec48a823f044a) (q (ReplayFast.packedGroup 6 0x17c3238711087a20d416f8529082620fe0f289eb13b50b7e40a805f0e22204441a862d0c9a070c0f2823b05be2ef2388c62d102a5cd408293c3141e1c4441e483581de0412405c163016a04123f1c10500561f160eb8b688f8704144c2407f8202066c3248327124217ec03f890081df03bc08089210f6e004442640ef85160f7420981af01de4d6a3dbc64902022484132889a8cd75d1c68a45478a8e14f466d436185ea25920ecc39706c1039e209819904fa076410681af0cd6039a392d10f03464622328c79b266d18c623380f28c2317bc0da452f8a5e07e2307cc95117232322f2c40f127d178e4058d65083e371a2e4c3ad055d0b4e1fa82d32aa1170e2b087348af31bfc1ca95a08a874d9445c4133860e04ca190c7b3064114de30b8536875718cc1d545418c3255fa29ad7b3284909ee1fa89ae847726f40a441d9800209ea0a5c435029505be3b48d4682a31f140ec4105820a08ec0b781511d8a075c51d410583ae041213fc09121d504160b7881d02de20540b7823b1d8a0544bd9827f0e0207fc01583bd040e14d42e18579020a171c2a085428b8f16ac9ba801e8a8305440b7823b1d8a09fc2a080870e65170e1cb8713241515e60ef8bf48a6b5ecc17185e501e619443db450b86ee03ca13fc02b02a205bc11d8ec50b8d08ee0a8823b2f4e075c308823b02a232042a3816f0a1610340158c710c9a0ef440a8c830c5e3bbc16f895712be282c2dd9361107231f4794848f18de10b463c871308a6081c37f82cb0eb61d5c36c871911d623ec2d582b304fd142e0a88a3b0477075c0b7881d047605440158ca119c6286c174895f110207fcb328cd4847718440eb823a84ff13b4b53423b82de14d428581510af208ec777895f110209fc64a8e1519b509fe1de842d0ea20b2c0ff966519b508ee28585350af23bbc4af888112ba22343cd815102de2054174823b0c1e017cbc8827e84771224a8481ff04765994657457982de20541de860f02a200ac6538ca90b86151c17487010c5e1da42bc88350b9210b438c86d90b761d441038ca309121c4ca8488fb05661c9229ac1d70a69150ebd981df17e2170c60245358056054429a96530a830a6cbd9450b82a2142c0b7881d02de20543078151005603cc2a081d70a861e6c77782df12ba178c31788e50ade119c66e454183ae329c654862f0a81184640e816e8bcb03ccbd985410c6228e22e3c1d70a6b077c5f9450b8b8e03ca230c3bd032105be0f4815111de281430881e90f860544add870512be22f42f2816f107a043c78981b3107e11941ed80870fc6142a0b7c1510f8607a450287052b76257c45e896111961794230802b0a6a075c64d8a0d19121e6c048853d2a7213940b7453582a207a4502802b03ae024429a446181e6234c230883c8bcb28140a881e92b76257c44087050f8600ac2f2883d021e20fc04381d71296326a41ec1d7197d17962f2805f0b7614f4a0745e58c5a18c4660453599360a6c662423b87fa07fc41e4239847608e486344618a6a184423384610a0717942814a0582a228424d7c4172f39252eb9e81ee91df075c63a483d872e5b2a40bcca913fe33923e1c15114291ede36f8834820b04dc0824219994e32a410c87688f4b167402f4437886e1f0ca70477f80b20642372c3a10dc91ce608d819d292117761da971308660c6400f42bb84124a520a8c8c5057605442ee805e82a3054415d826983660f54a2183db07a6189c134441b8fc216320a8c1df0e72077c0a8881d03d2310c70a841a8e7305440f4881d1819054615d864d02a23b1441044838dfe34520a8c1df090618b40a8842f0c924eecb2b936d187e302c4df8c19013e0ba44fb41518906054432493bb26fa306460585c3137d120e0ef84828d3b472c9a0859b264d120e3bd848302a104ce1cb81328cd30fd433442bb85761a749dd88150efe1ce470a81e91a2d1ce60f48dec8d3b4eec09782bb0d96205402f862d0b7620440f488f105bd0aee9dd82bb12960aec34e85fb00bd1a7634e93bb0e721dfc09796570f4a345c68683fb05b219a23d2c1e91c2a37b23bfc1e91ab91ce66988e231c2a35da34ec2bb0e724eec34e805f0bf60aea34ed657025e07a434e85470a7a3bbc4ab93611d3a1d9c40e87748d3b04bc2dd869c8e7307a439c8eb129de26ba39cc1e900be18b42dd93bb025e0b7c2a3853d1c5e20746fa46eda6fa04f440b46158dda3a722d1c419083a309a199cc4d1d3a30d215dc8c506660aec0ef8c552776385460f433383be07a49dd812f0666185475885a318ae319c29e869d8c5e0b7a30acc43181a385460d4333a77607a430a83330d3a1cde316812f0e2314f4173469d885e317432496570bbe23bc61c43338b760544621853d0c924df41994669872a1bea2e4c5470e21168e2dd805e89073a744b4936503d21edc606438f9dde107c183877e85cf16ec16f42cd859a0b9a105c1e503ae2dca015c613062e00ac1058a2327765cd21b2c39b187d082e1058317146d082e1b28317041628141a6d56102ba5dd408683bb0b46164c512420b86ca55849c085ef0be2043420883bb0e6251c404c825b031a28b41a683650e620eec086818d145a5584bba819328e24e042f9802b0c9a1c4c1dd96a704ba1ce43d2820a869b5a744eb83dd14610cce316833306990d960158317146e) (ReplayFast.packedGroup 6 0x49409381e99412336a093d5fb0eee25a44d98c78824b320c70a8cdc81f322ac456936126ca3bbc67295fb19c502d6015939719c2324c3cd861905b20e84358408b83aa009601295b90169009605a881d005602d46618d61004a346c167824f0116574c6fc879b2cb637c2045c02b016a330c6b080a31022381c0128d1b059e07a46e183b50056021c6b08d1b049e0b3c66184250146065c2008df128e21c14b2d93590f360c6c18f8df9021e4482012c02b1022381c6b096430056104c0d98df90c321e6c2ab8df1084a028c31a819715aa07a46e180f9035e03c410c884710c606f408e8125024e097c136808b01121ef445f82570bda213c32888e512ae16f42bb80250f0d095e30c879b09ea13dc12b426d876a1dfc06f425f8c321e6c12f85ed109e23944ab857709f21e1a12fc6190f3613c427782578f6a1e1a10cc6190f36238c9b287d50aee13cc3c341e9884a065c2008129060e1eccb478ccb10c6219c43283d11112225c15089aa81f303e409b8141109903e601583b50126021c6f88413036637e407c8847031a04040c885c700b2585406f40f98c321e6c47193650faa1e1c27980f90aed04be9e18df8816b04bc40f80b5025e10046b18d5b0a7e1bfcb61895f117a21e46ac81e9132a0bfc67989b50e263da445789c883d316549e1808701f6357205ac12f103e02d40978401198a204c66386332e3e32f205ac12f103e028c31a812f102608644ca82ff04ae574c0f48d1d0e2602d46f94257932a095c68e8dfb049e1e6cb2d8df284af265418b820b04ae1e6c6fe4257841637d4b318d1e8433189420993c326b603c410c8dfb0aae21e46f4823b8b7a00d210cd3c30c6a0c5c10581f31bf9082e3bb8f29274614020f9c62508264d6c0788df50dfe09b443c8dea83d30bfc4ca871328e245140f2c701090504be015812f1986324c6768ec5102a338467781639dde18cc231412f8056100418b812f1ac23b1440a8d751b023bbc4ab93611d3a3aa46a987ab07ce0bf401583e7059610ac1de83191d8a10346bf8d711ed21b7c36c8d6b0b8e1f9c12b809324d620a2097c02b032e028c212812f1d8a381441082dd2786346c1278701063a218c44386472d1e15cc6e1412f8056028c31a8401025e20540ef8eef12ae2184b4781631bbe3774b8f8dcc83bf00ac71a8e372e3e387a0b1c02b07ce0b2c21583bd102a109405186350802155c3cd86191dde255c4ae886126c2221444681bd023a0f1c0b180f1006a5534197859d1d5238fc71681bf847e3da20b1c3bd031904be01580a3080238144108df905ba3bbc4ab88612d1e370c6f8853f28161c6421b4105814627da05ac705015b51c48a2402b83d2077c05680b5020a00ac9dd94068057079440e802b16c62d4c5b0877716b5041605a80ad289502d605680b5020a20749dd81e5025e1f8c1b187c4825f274c1e7880b00be08ec0df862f085a103430984012d860b9c4b0820b11965edca368653010e1704362829b01e611943e182550d760bcc42687e5070e591c4ea4105816a4eec08240b5816a02b440e81e503e6058c02f812f080210bc206823b05ce086412f85d51729097e0b1805f0c5a10bc20685d517a25c7c5ef4219805617545f041f383ca274ca3c83cf0eee06fe01585cc816b02b405a81e508d502d6056825f020a04bc05a80ad107d02d605681bf005602d402f81e505ce2ef435789d9072a2eaa0dfc02b03ca2f12082d735015b02b40df810483af0e5474e41058ef60e2c08241bf906a02b429480ad03ae06fc40e8546837f075c08293c3016a017c309802b037e33746468cd50b7607cc40e8cda837f075c08293c3005606fc6728c8f0e3e207467141bf903a184c08280b500be18b42dd865312164d8417381d70056086440c81bf19e23a744df41bf83ae184c08280b500be18b42dd865312164d8401582e7043255844888839121a4d943b486ff11ea0b74a0f87190eb61e5436c87ff04fa0a243a240ad86c20a3cbcf852a814f10e40df85df014e02b42fc85ef0b1514ae1b0828f0c9a5bf40978c1b0056313408280b500be19249be8c3506660e563d9896b112e0762147c105016a017c316861300564f0c1ca81c5107a283c2dd81d70a7a0a3a1cac835020a02d402f93c3072a075c209862d0c2600ac65e883d13da14f42dd8557084e0b9c3298c9b12162434086956127024d8447185ef0be65664497882b0e321e543df856f0a9a18c21cac1d70056331c6fe87371be90d861b0979f06c2312c0158c4d18361c7c6214361820a02d402f862d0c2600ac9e181d711e20d840e2883d0b760a3e1738653051e242c9b0959886c30d8441a81d7198a32f43bb89ec86c3075c0f2802b178a20d4663428f838a09542098199072a326c08683ad2a3e000429541cd882606643cf872f05ea0954219831306c2085c0e681f7051d14a64138104872b0bcc1f342df872a15020b1ceb102c500ae40882df11de20540f4864d2dfa00acb9a95610126021c05a805f0c5a103c2948613021a281c41e8a0f0b761bfc29d865313720eec4868961114a1fc407d879501e61f1c3b848ef91de0b7e16f8a3691df0b7c40a81e903ae326a44dc40f075a279c18595b5003d0b7e16f88151136512a173c62d05cd226e46282df102a2852388c2e505e23202294c1b32e690b7e0f4880b102a))) (q (ReplayFast.packedGroup 6 0x65c31a84290aae1864777895712be4d844278849117a56dc40286ef0e361eac3d6831920421c4c694853f1ed2139c36c86df0dba23ac69187bb00b216ac12987331142021c184850701be0284007412f839a04bc01281df04ba075440893bb005632d463f8cd9029e33ba12ec02b0802071440881d519de32d466c861d04be4f0cb6941df804a4eec01584011f7e07546768cb519b20bc40ef423bad6a0d7a0e6c02b004a1bb40978141039a0754105cc7f19b20e840fcc2e50e0a024413895ba825f00ac0978d1b1be2224c048870503db22044dd407d8056346c70282e9104237c438980911eb214fc7b489c912be1b64232888106b6097403e87d30c9e07e20a0c8211ee20092097c02b028220447038df10c3a07b46e1820b0f3604ba105c40104bd07b601281cd028300ac01281c5198610044108e051ee237c40158dc3087609547ac895712be218445e968f013e02e43d1873b0c8e1394b25408b88021874382965b079a1fe203ec0910e0609ba012c07d103e01f4ae58025011635044098d4b03aa3214aa98d3f1d3a25a49b2881b1a9222e46a1408b80fa207c03e95cb004a0504319808b10360f2c41189950a66109c0f695671a1238546d3408b828218cc03e86252b96009404593c30416326c64f83fb2e3e562c653420b8c660754105820881170504319807d2b96009404595cb293e18946c8971f0413562c6cc414180fa204cae580251b3605041e58d0b1c2a36a20a0c07d10260094ae581d5195103e643c84ea8117075464f8e1518e101f6015802500fa05bc9c08d710bde18340458c9326fa1ff422a88c51aa6358467b8d810f663eac1fd87050c665c6c402408b80563b2c6ba8557270218346b89561010e18d40ea8d61102a20746c08d7f0dfe14fc0a08d5302521ecc74e896912d622949b288370a0e56b43f8407d8056009403e808b1d8a205407c87fd103a362c6d68db91b6e03bc30c8e9d1a0e058e4b484050e0250c207cc02b102a06840b19561010e207407c82090eee1c7466c84691b9908260158ced137e028c1ce40f9805659646778ddf1c7e38b4051968f10c6219c9b28849111220e407c41638056362c6528db90146332c38e881d1b6d022e03e808b02c60eec22a93810c1a231411d866f07f60b6410481e904bf589c3fa423b805637c435a8d1a82c700ac045802501de369470a8d06811700ac03e802501161044086816310424d6c0d995610bde17cc11d83fb03aa33bc4c08cb4847700ac38a8cc31c0e37e4094863501461ecc2ab968f1996219438c88370f7e16942a682aa82c700ac012807d011655840438411021a4d6c306816308320b640ea8cd9102200ac1fd8ced0dfe19ecad0416380561c546618df1083e028cb47886310ce4d944248889107203e44088e0481f30b7429f86ff1eb2037c3ad83c3046a0a9203ec02500fa205440e80f9028320643d740f9805636e46db87771b4901f6b2b83b5004a022c208810d105601f44109561270217bc2f9876f0f7e06340c9854d028201aa03ec411021a0ed4a8f8199297e01f4ab0408b80565c5a03fc02b0f9900d60159714804b009404585270796206c4ca881300fe00d4aa980f904d235dc3348d4e81f3358c07c97211ab503e66a68e9d1ac901fe0458625004a149c07c881b132a0bfc3cd856510f2058c00287b702020994193807f228e060c162403581160094293881301f208ec01a881b132a208c299881b2aa609a412f826d0c6619a400e8dd484db388c70a8d3084bf5ed438086ff1a4900d62ab823b01f2009404588130a4e554c43c881b02c626540788eef270a00d44ab87750b7a4d84afd8dca847703e4012808b1026100411d881b0a4e09a46fe8d171bf627cc6f6423b81160094777895d11ca255c9b086190f36155c2b288130a4e554c43c816301e200d42bb85bd12ee3a746f541638c4a4d6c1e9828a824f485c2ef812587a63eba045c02b011604946b081631f560c5cb6f8401004a03bc67b82e51ae2187438295a0824b00ac0458ec51aea20546c081630c2a354a045c127024a058c07c825f05b2106411d802b0802377c7168e371a760c1c087808a84bf03e40b18125024e1e6c16c8209047719a40f44209805638b4b318d3a824b204409241e98056373470a8d0e824f0494012881d024d058eb2b8024824f00ac0934125804a058c2208821005610649ec94c71266047404f82d9024a4e1413d88ab110a225446787ab1f021c64a4981e9078238d49e18d3883d300ac70f93c31a51077e30e857882c7100401281a103d22084762965702c608243198e9d12d24d9477781de841300ac0778d3b1c2a38b20b1c02b1bbe26fc0b18dd283d300ac40a81279be238540778d1a824b00ac6e68e1501de343a07cc0ef004b03e4adc8024816b335466485570475022e127861d0e0a0244b2d872726b21e5444185eb11521632012c02b004a022c64993c318fe385466c4025811602d401240f981160094220831701f2043c12f881312aa4f0c4e580872e620bfc0928c9518de1c043078713041209c2092d3c303d2204c9e18401024a57ec4b888b1024e235a12fc02b021e11042009397192633b416c93c32ba631fc17f8087049e1c04b4483f7064a3bcc13140f98116009405a8813139603e4647890f13fd03e6012808b016a204c07c82d2824f) (q (ReplayFast.packedGroup 6 0x3ee012800f00be03ec3e0879f0fb6003c02f884b091e0644133801f00920a7c42e40fb801e017c01280b58f3e3c5c42587cf003d015e20987c9028a177446d809303690096077800f00be00943e487c1087e043c19884130332015c05a87db2de502d6b8194110251015e007805f004a1f242098675109603eca85805726b6062c2f881670e6a01aa02bc0b50312015a07dc00f00be19d44258025021e1f643e48413031a064405a80491f1a059c07d85f10c0a06d413c83ee821f003c02f80250f82104c0cc88210052004c0d8947f009f050c320849502ce1f6c30096f30a610096007805f0826066439480252e0625f40278685035e50442fa88db028a06140978811087e043a097c00f00be1ca4012864112fa1a142f885af11b6146420981af0306245a012c00f00be104c33a884b0b6a09cc46d935b092a0092094d475113a1c2a087c3f10f161f9c15693dc820300ac9c1404f8286013c2da40fb90ba1db44b340b58826066408080250c0e1c2a042c4130ac2091c302402582020212007c025001e043401c842d270213fcbe885ef0f0a0286012800f007213fc51a4039804a4eec01c834d001d00e6015800f0776009439895cb021a0664a2a81c52ac24e042f785f30bea00e405083fb03aa0bac65a867b0df633ba050c02b001e572c0cc802507760434a2a9561270217bc2f985f5007220840e28731198601fc38a8e072daa04a439787b31d3a155c31a896b12de20dc43485a9037a11fc1a0403984aa10ec28d93ef070e4ff4142852e801f003c40f800f0c4a562c0508039016a527c05a80a1004a4eec0ea8ca7193e31c438880f983f206fcb3640b5801e1894ac5800f0b2a021c9e180250b2e02840ea8ca7193e328429f83fb01f21b1201cc00f0c4a562c050800f1b2200e467e949f1b320ba47b488790dbe363a01ccd910c4a104c2ca93c326b6021c6c980f10412155c30e86ff10f2363c2de8467007203ea050c00f103e003c312958b0142003c3128025021e0f5c18180b50366574c1e9815d28e2591205ac00f016a043c0978207072602844098141029e09ec0b1414f801e204c050810f040e04bc0a0887908ee09c20a0c3030282254c175825c82831c4c0a7410f816a0e4c00780a110261894012859708264f0c9ad80f1021e21e4129814102c7254c3ba82f10cc60754658414183aa19a42a082f119c5043e007862508264d6c07893c3004a165c05a83930142204c0b18953021e15040ea8ce4821f1dd46eb82f10cc502d600780a1102600942c981df03564eec0878477028209c41fa826d01e209ec3ba80f303aa151463980b504d232c2136c26d12a909ee0ea87110cd109c638981cd12ae4d8474e87670eea25dc6dd8dbf0dfe16f4987410f821e574c136c15d04e10506012800f03564eec0ef881304da081c18181d5028109c64aa818d2eea057a136cdeb1bfa382468f8df50a8a1004134c46703e7024436241ef8c7e116a0efc00f0142204c31280250b2e104c01493c326b603c40d581df008e010c129895303de07cc38c82c3059619a40ea83a10cc632c20f9c633100e25a49b28eef03e6075467141f38c66201c4b888b1017907be4a981a103de0b2c12e41ef85861c640f983f505e207bcab185451c21094e0078595010e4f0c050881302c610040e6895726c23a743b3877512ee14fc36241df801e4f0c0d584770c4a104c9ad80f1005200942cb80a11026064402981df07ea094c16582690cd21dd41368f690db2142a136c1d5195d09a64a9825d83aa205a129c953023a18940d08a2f0e32094c319880712d625c444b88b12d7602f43ba4253928a094a0efc00f0052064402893c3035611dc2ca80a1102606840b181df059609f420091e70db21f7c12e861d1ed226fc6fd879b04bd09764c68dec83bf003c014804b004a0954050967b145e105438c81de84a707bc0f9c9bf05be38e20f7c3f505e2502c0ea80b483bf003c9e1881302c618cc403896926ca07362808eef2d8637ea0d5c879001d058e9e18dfd03e638220a7ce091a3e37d437f86d682831b9464140a1801e0ed40128879000a02840a0810f27865a640c94141804a003c1da80a10c4a504c31d88790b2605040a740a192aa51cc39981010141053e0078625004a0f5c1da84330b260664bba815d00d6064c0d5940106264f3a0a0c63b086618940cc841304aa00a418983f1002608540588479130e19f2050c0a1003d04be9dd802481430f54ada400f8056009400780a10cca365c0078025277600d2050c02b001e00946db93bb0142362c01a8d971d8a209c40a8dad1a0e36e430c81631d390286015800f004a4eec6528db7033210cc1da81410ea210347628827102a0b2c6d68d071b72186438084050fee255c4af93611092220475487ab043a369438980912cca14fc7b48229047e090492d8fc901be0dec0dd91b6801f04bc40e800f004a04bc2168ec50142081c1de88150ea2053c01582cb0e2640840ff966d12820e5c6e6414f805610046878d2d1a761e6c30c825e81430094413812e801f00940978ec50f260f9c10382cb05ee2054376800f005607fcb3690210e26336470f802b03fe1e6c777923d12ae257c3e988611102002c918966503de167471680b91381003e015840107ce0bdc16583b10f2610b476282991a72294c63f8d3b1a5a) (ReplayFast.packedGroup 6 0xd7c0e493bb073917ae24181c9066117660e4839d011a5be47dd45d7a6ce3eea18cc3190bae1dec0d845d78636076c2a34319800e15bc2eb85730bb2013c0079561021a0c642f4c09310961e722ecc1cf0a8d175e1309650859f1ecc87e42798e02303a117c6ff0e0231e20a6c98919b5051e60a870518b500061f48001068503ae16e82cf070d001e46a805f001e051cb768f9101d6103432489a3000e06ba075c05f001e051cb768f91081a03ac07280070bae1842075c0eb2fa1051e217912f00be003c0a3814d14022472003c42f2cbe001c2ef40eb812610bc390805f001e4e7442f85ef067658a40ad80eb04ee09e40a3825500be003c35e801302921f949f496b1045d03ae217840d03321764b2f85df01d6001c1f885f527391766217840d0bde17f4436939c8baf10bcb15884c8bab10d419d912e8ba7595cb7e428b82060444086881d2dfa066c32483a9051604ec19395e107c613b40c286290c16240423c878d0ce652843f397892f19174617f82110a15173624784610efa120a293c50f0c150f5e1fd95a085230c3c1dd892c850f135c23d427b8daa0a420bcc1790aed09ce1eb8273194e0a1c61885271b3209ec0f18ba684f70f5c1398ca704f630c4143c28703ba366213dc52704a509ce139827a87bf0f7cab981f8805700ac33d414980560522026c02b0099171e01593548b8300acb5945bb80565c022d4c02b2041169601595f28b1700acb21457980563efa2bbc02b1e5915d60158b848ae700ac67b456f8056324a2a3c02b1731150601585d08a7b00ac2e9453b8056175a29bc02b0bb114be0158d528a5700ac61d45298056373228dc02b1b91142e0158dc289ef00ac70f44f580563382279c02b1bf113c60158e1889df00ac67344eb8056318a273c02b1c75123e0158c00890700ac66c446b805632d2234c02b1949118e0158cc288c300ac676445b80562f0222ac02b1be111160158de6887700ac70244378056341a20cc02b1b4910560158ba487ef00ac6d643e78056365a1ebc02b1b6d0f460158bb2879f00ac5f543cb80562fa21e4c02b16bd0f1e0158bcc878300ac687439d805631fa1cac02b1a510e2e0158d1a870f00ac69c4361805634b21afc02b18250d760158c48869b00ac635434180563142198c02b18b10cbe0158c2e863f00ac62f431b8056308a18cc02b1af10c260158d7e85ff00ac6b042e7805638aa16fc02b18d10b660158e3485a700ac6ee42c58056381a15bc02b19dd0aae0158e3e854b00ac69d42a18056387214fc02b1b3d0a6e0158d6a851f00ac691412f825e4daa139c02b1b6e207c6cc827303a22e9a143c02b103e36da13dc1c9186109ce01582531b6d09c6138827304f608a48da859b25b509ee929859b233d09ce974822924ad09c69039193240509b60218fb684d34e8435b91e084bb30140ee8cc684af210403542538c4a4e040924011802213b44f04247a70200a2105c8c1298d08263f587ed004507e61e986f483e700ac6b081dd184507b60158c3b03ba370a0efc02b2a79074e0248496839b00aca2c41c5805631ac0ee8e06837f00ac67781c918d506ce06380d920a506c601596f6835718947a140f78c42065407b4167805634cc67b95fb1a75058e3ee91fe829f255cb128c1881ef03dc2ab8eef12ae2584427883b04ae186a0a0c825099e5422092c00f00be049431c86250282049431294130a66013c07c881b006a21e4079814f197e32f463a8cc508ce10140f9414f809e003c02f8035024a1894a09881b01f221e400280f30a66053c68a8d91136237b46f986190f361c0436f957a829f1c4c31285330332053c67e8d1d1a2e10040e686ff08ce257c36288bd010e14dc4aa85e901e2095a0a7c533080a024438295bb1392257c23388491bf60ba47b484b50972127c06f932b037614548e74125805600d4027800f00be066468d8d971be2053c0928df8829f1c14048878703da257a092c627025e50ea07cc00f00be578409295de806b003c02f804f006a1894a0988130a66206c1fd88790bf6234c0ea80f30e2203e464082b718f103e607c8cdb03a6338a07cc0f90792327c4ff8cd48283013c007805f033250ec0d995d31e260f6ca008760806b003c02f85fb0056013c0ea820b006904a60158128825f26941ae41299a0e3bbc696410f8056346c6f88e151ac103fe44888d101fe27c4259930c81ff12fcbb740fba11e4a3c06790f281cf00ac68d81ff1b2d02d60158574810b00ac1708d1a809f00a440f800f00be00a44138943077a123c40e84130332013c22580e7010a00142a980ff275e17c42f780b5028625ec23040b5848e1c2c1f882950b5e1e2c14387e6810b003c02f8029104e250c1de848f0e5a00440498085275e52a42fa80b4809f00a4007805f077a2074209875107be03ec2a9804f01ff123c049884d10965bcc43a40fb877a123c39680fb012655e483a40fb8826123c3a881cb07be190a05ac4130332123c0e580110e15015e00c85c2809f55cc83a40298826003c02f81990366009412a81c500ae03ec31c862500521654409935b0022004c0a1808710361cb407880050f2202d420a87ab009e1c6407f82eb0f560fec0ea8817100625c4458844507420e6c64c40ff821e200c4b488a526ca14040e68d8f1b26366437f80fe821f371c6cd86831bf9))))) (q (q (q (ReplayFast.packedGroup 6 0x26e16385090336191430584ed01ea0a0c04c809b036e0f541e98cad052d142607a891f05050d660388508858f03d414186010ac20d6420981b704ca0b1c4264359815205241418007002a57f42ac82f902e3078c1ac40158506001c00a8820821302a416d40f581520cb4084851d02e210d4141800701ea052228ec171087a02a414180072bfa2082284c3bf0b4a1a521acc2ff06b213ca1e8d5e701eb0be40f183e709e611542858307073203d217cc1e3088905c6054832d021223cc39041098506191408482650c4e05c43b24283abce14a42e184f70a121474294831f0ab20cc41e880a90c8a0a6470a80df2bfa0be414189fb0681142629483310a1213dc2e385d9902a0d322e3c2df2d86257c41c85750b874eec18d45758a7e1c7447a452981520bca1e8c0a907a11476054850902921e0c1e84509865a02a420a81db065d13de05494048987023c04880de865b0cb440a832d002b02a416d801487a314ac0ed83d0865b235419642a78e020a9c3fb432d815220840a481e3098504fe7659404815f077429540a9abc20cb409f8191031a02a409d85c3075202bc03685fb2f5d0cb609f87db1e2e0c9a07ac4010f3603d419644c3abfa1114a0293bb098601fc17f835987161154048870506b21c9a00ad3bb002a204421d4015abce0054285402585fe0c044e14015802a1cfc41086cb2809005603e838b0e7e130c01283e708b620843f480150f0613ca03ec2610e7e101403e810e86971cfc410428d881e069c1a5828c82cf059cbdc80de894f0e1415e880e868b51f41a292f50e9a4bca1a2d47d068a1d1c97843458e8651f2187c40f061e1e841a2444f87ee1294865440980125e0cb75908487ef0eac1e084bb094643021e0c4bf097a129a1d5c8c92ea213042559320807b17c401e437ba4da49fc2cf91a286c327d4a4d8ba086bf1b24970433f8b32166c8ea431987a654fa188c3a7073e36f2185c7d929510bde46d941285cf0dec5fc41fd839e05241db82cd05ce4e04ae5800f2ac2043402f85f10bde07843b987cb109a0e1c32082e103fa59b2173c1c9103e0b7a166c2e719b60b340e7814885cf0b9c6f9800718b60b34179c1db02910b9e16682db83c60522166c2e7059a110412981dd18b50b36173881f1be504662ac856102310a763d397a484ff102414e426f8aae0eaa12fc27f190209bc1c39553170e097c0f18d1c84bf001c12f426f9a2234d41c3881f1a3a09bc155c1dd01bd09be1c388131a7a3a744b58837112e207c68e841d04de1ecc09188450d7e09cc7658d2e84ff09fc152c1c901bd09fe69a81cf04df003c5c3425f83b6037e1378c0d06be0fec40d8c1504be305c06f8bef2776301c166871d2ac6303a137c81f06bd097e409835e82530c2c16d95a881bf0d7c40f81d51819032eaff956529b502d618c842d05e6114405a80870aea032c06f88151d8a04a44ab9361086e0d843cd8619000e0e740cb800f00be100422782a508523aa43d581cb07820e5c1839593114203c412697d1032618140ae94a900d5072e439882511da52ba06fc0b505e6021c2ba845101be0c4431740df86be188421b83c1072e0c1c6f183610c5e10dc1e08307080253bc02f80df0a3a0a9206fc25f28b61e5408e80a681970c641798087016a15d417b8451067e16a403a86110c8217b2043c0b505ee0bcc0e582ab0196021c06f832f03924eec23440df859607fcb3680df0283023419840df8e0210144ee888112be403c3fb408782920b2c7628087001e017c202870102820fdc31a861912be212444088bd04de106429f95631ed2142438c824109ca5a9c04f80de828307fc2ec4087810e0244be8841909ee14a4078868281970aac0e580b505ee0cfc17982cb04fe001c0a48ec5001e017c2d487130b8e02e406580d3012210640ff913720f600240a091328b8f10142ec81ff08320fdc29f86c508ce23b4079427f8556072c05a827f07921b3c20a427f83960bdc228833f05e60c442d48713013a17ac316827e8623578cb72831104890aae0e582f705e60b2c2e3966d05cd072e17b82f3039616a417b80b50796114419f82f300ea184416988150c820aac16f85351f7653bc4ab962500bd072e228833f0c86072a186c46b039214aa0e5c60f0e020c3440a82f300ea184430a86472776072c0df4647880a1fdc2018619063d072e165895712be4d8441c8e9d00be072cb4980f28c8702d417b8451067e0bcc0cc8611029219069c087ff001e16a438985f10bde1f7c3e9805f12f223ea05ad3bb05e60bdc19f8451039e01740b0945708c20e740cc8701016a1844235839f0c821c4ca4e90aa8c830e7423087010e2623f424140b5873a0b2c05a966d090518d6139875f07ed072e0f0809d0e66072a318c32f039211a2317c39d03920d7a316c0b503920d7c0ff832e8c2b14ac0e493bb08d5184e16495d1071918462168409061628a41a2460fa776515a19fc45105e6081c17b82f305964eec19f91250cce1aac04e81fd085a183c1c3839d039e15d408687af13ca16a4a38815d072a536c29f82c90e321d5c49a93612b6e1cec152460f810e3b2c2ecd66d080a16a427b826f0c32334219fd3bb05ee0bcc21682cb0bb20664ab097d102920cfc0e7824d073a239c24145d983fa0b2c29a85d906be59b419845d98bb20724380839c8bdb) (ReplayFast.packedGroup 6 0x207c10582d301e6076c1e340f3903a03cc40f820b05a63ac414d82cf01320a3c278840312ae4d8474e881505410a3e03b828e85370a6caf380f28537207c03b828f0762082c16984f1103a205404c82a108061c044ab895f26c22204afd829b016a50f414f808d1375082e01c820b060a03cc00395b91bd10c1601c8304841700e41058305860a1112105c81f0072378401c8309007203cc31f87771c2a37ac689820b1cf50c2633b8d58860b001c07941098602165c181403981e6042416d844100be00e40ee82d285f3228c0a442df873e360a16cc3a7074a0f9a169c2d31882207c1a042d388820b4c0a580f285a7313c1698c5310260d02169c44100de0d04079863f26fa0b3c1fd839b088201bc1a080f30c7e4df416782eb0df500a6ae58028859f0b3c6dd881f0a350b3e22081e303ba2eb461b82530a350aa60dc80f2841f53e4be9847680330064208977506e506fe03380710092136a09bc62f28ae01de3bd807682674eec0b740a38b4e226203bc2c705a6058431883bd103a205435d8099037e06c438e8077061a0e5c099821100be1e3c92e9257014603cc3b186df24b1028e24c84890a76494c47b941d09021adc3d892590fb2498203bc81d01320b1c1de86bb0362102c40a81bf0e3a0bbc169842b1286017c31995fb12d225b44459365111220e403b82d9013206c438e82ef04660b3a03bc09905de06c431882df0dbe03cc05186d90e3a20c4154824d07860f34107822900ee0cac194879501e21f9c0c68193026e0dfcb5185aa85bf1c7417782d98eb214fc2f542d38ef60b1c1698815037d0b4e27f82c70362207404c87770bd50b3e15480a381461732163c04f001e0434ab085e900bd0afea6280b484df10e42ef87550bf25d320aec52b04220c6a03fd405082204fca28814903c6142c00a807f036a3d0c083815d109a0afc162809b0cb6070c13742bfa98e012c499415d802a06d47d7815d064e026c7a542ab85aa0c6a141c28307ce0fe4197428387ea0ffc1ae425b8152017a102c2ab071507f618f81dd09e5073622a81dd0661072e04d805e82870bac0424141898605041ca40a788d2001c19740918282024400384828133050c05383bd0131029e0538815013307f423080990b6e0732053c0a709ce003c410877b0a69029e053809b039507f60ea843a8397118418481d5087602d421687510a69056e3e5884c814f208404d846103fa026c23081970a6a09cc20080a705a63b1402782d9071e0e1a053c0a702870f2c0ed81e328d60b7c003843a814f595c29a80a10396017a04cc12503990096a02937d2df900560128629004a5bf42f7940526fa142c04c846d002a029c0a188110589050e74e87b312d6225c9dd82ff03b20f9c087c5910bc9026601284f72df900960128125052e00e4236808103c2104408680150be617bc3ce83bb02862134087947101321cbc12d96f12c95020608681450f39009622d8081058a009404d944e804b116c31384f30bea17bc23681c304de16fc28583e70822514421a8f6d26da00942ef408190220052012c08106750056012815b002a51420adc821004a042c2f785f1024a0a5c0f0810d0f96213415f810e8217501436596fc804b11b414183e7104210ec2fa85ef021600e43139451038610f4a638933014e58a410284a70a16056c17793ef0049042ea0296fd0c520eec49980a70f4e042a141c821062e0a0c09288c52df90ad609a82648507116c2df84f30c4e50120d4d1770e9a45e209ec3ab07ee0f0422790be815f54a48fb40a7a776043a045c12503be022c0d481ff05ca5994092813d035207740ff83fd10fe029c446831f015e0ca418385d30a5502be0ff8261013a0244141408b827a06a40ff82e50115029e09e81a903fe0b94045887b112a049409e81a903fe0b94130809d01221e5410390e321ca0c0c17d83b5015e5bf4a7780a71022017c08e96bb03890a0e2b6856b21d2251c88441a984c2081c092835d012209840738085013a438c17d81c92776118a09ec09104c204f409282b507fa0a0c073808506ba187c16381a910b62204b3242c7864a2454b324283827a049414142b5827a04940ef42838742077a09ec2b50b6e0a0c1cd813d03d90a0e15a85b705060ad4163813d827a3b0c22e42c784c20ad42db807d0876027404882c72ef616dc0f68085013a19c433c881108da0b143e882ce858f0984042809127760bec38290fa856b02441c982612dfa0b8414b800f2d3e1ebc0ae805f060a0f741f284050e0a51c4163850b08c610840cb9359049e0bfcb2282b506050b1e0ea802a856b0274b4f87af021a3d0c2f785f10f3a275ca38876b0cf90a5eab08124828302440a041b78ac25e2a0b8c4c30cd60234621414b815201ba097c623231d03d631288c11f85026e9dd8015015257f414180070c8a052404d812f0c4e0be40b8814b0a4a070405480152bfa04bc14180070292189c17c8171082603d4493414b8506104c2f880f5124e5e2a097c015013602a40a495fd01ea0a0c003832d0c8a066c09782f902e2104c0db814b08ee0e8c0498297058e24c4305801f0abe125415a86e706b10b1e300851f2f150a5e14180f5082606dc1f18607052d026e05480152bfa0b1c002809a852f03d41418645074626b414b42c78152052400a95fd0506001c196862707a1)) (q (ReplayFast.packedGroup 6 0x4d4a0adc3bd004d038e5fb808f197902260cf819d0b55009e01a8187004e0224045c8bb2f4502260ad808b011200d40718bf705d62fec1c9861d076a206c5fa825f082e0f5a071c05f07260ed41dd881303950226013808b006a1de404440d1af46152c375408983920e4c1da83bb038900e631c8383099600f42d8402790aa022c0ad818703120d6c12b826108ee0ff40d1843b08060ffc12b85330726016422281d5057e273c0409185237a4bec01c9109007e038c466802701a2022443b87a904961f6446186c103ae121a222cbfb01021f644d481d700bd0ffe1ff8402887710e41238081011e44241ffc3971352017a0d1c3ff034610e404082478392091a21cc1dd057d068e8c381a322150ffe1ff930d0806020420dc2bf03aa2fea201cc4503aa2ff21ffc4031352017c1cb83fe88072fec5fe8081072e461c02f856b0b6a1f5c98b43ff83aa31121fec26108ee056c12b808b006a06241fe83b7070e441c05c913322990ff623b83fd07fe0f0c40d8c0287ff1c941a194ed22110ff60e483c303aa206c62542618312106c01a835b0116056c0c381890726083c75a8383044252bc899805f10820ed41dd88130fb615240aa81cb04ba0984114837a84c30e1c130911107f3167486e435b806a062401e835b001a11da1adc035007a06249fd8187006a00f42c7808b02b60d6c3f082f486b70eec02f839310260ed41ad81cb03ba2fcc3cd8bfc86b7072c0e28bf685eb0bd41ad930b06824cfa1adc373067e4c4217ad32d2602042c992400d8c460032149c40f05250a5e0ea826f85de0b92130c0b901a2448c0d18bf717ea19a45f9424783ba32fa0f0c59b0b3247620ebca2725f5072e0ea81c9185630d44c98c4c838b077465f8cab0a0a326a0adc2530069022e01a8187242e44cc01a8187031218fc2ef83dd2f465ccc1934035876a056c05083bd006a056c1c5808b08a9056e1de81c502b60bd43ed835b1041056e1dd815b006a0ef41f382ff030e00541238261026e531c162809b03ae017a0e2c26103c20ef401a8187031207147c685d122d60eec092835d026e068c876944521cd071613083bd006a06240e5840f038a00549ad41cb84c204940e541e1877a00d42c5808505c2005412381cba77604da0e2c18704de04da0adc035077a142a01ac189088200d40e281ec806b110414b8035001e4e0402f85f10bde02840f0815a838b1104b7e82eb0882061ca6381c507f219a40e543f983ba0eec19743f789321b821fac4990a810f9624c853a87c7126423943e1893211ba1eac4990a6d0f4624c8484879712642404039898a00e21e3c4b700710f0e36f8038878312e401c43b7896a00e2030c06100710ece29c8038875b151401c43ab896600e21d2c4b100710e8e25e80388743171401c43978b7a00e21cac4ad00710e3e2558038870f12a401c4377894a00e21b9c4a300710d6625080388687127c01c4341893a00e219fc49b00710cee2608038865b12fc01c42a1897600e2102c6db00710556102815481b7036c150420b800e082a057cf4f015d00660098018826f04dcb7e4129875a04a2134c6d904d10cae0b082f886531d74a7a43219aae178a000c3db00010a1e34f828684c7101413142bb862e0aea104c2090e110c7e03285fe821712bc01c402b9026026c40a810b00562054086c12528a100ae4098815021a204404c810b1e86005417881d503c605242db802a821b2054409810d065a5142086c813102a0434085430dabe20d0ca8f977902bd0b9662581c919890afe65e81c91885097e0ee81d507c22fea117d39f28ad03f607e859b0b3246ba102c33f239a167c9a641cda6724cb48e385b50f49059e8d480fd0b3a4aca0aad1c526521674999414d81ca05543e49480829708bc0a640a1814255840868f4302960edc0b3875128e207343b5878103490736050814b076e059c15f875082cf02844ba814b8142052c0868f43002a07541ce82e50055052e007832d00bd02860a5820502965bf4050814b1c2a07320a5c3b702ce1dec2f58e150295059e3178eb12caa02d414c881d102a097c2d4816683d307a4297430988fa5292182d09521321d1c84e40fb83220522066c0fb019a412a169c2eb05a50be60cc819b288d0b4e17782d51ac505ce0c98173029103b607480ed05510b3e2bd937a8553062c17c42a1a5e64b8c3a5929281ff03fc271803881b70a8406d928e85431d4c3a492e6853f13e416640db8e8e4a5a066c0db019a4402100c201034d018e0318038827b138409e803885370d34295832109d507ce1bb803883630bfc0f1854681434eec0f9408188ce00e2015c1b1014213bc040840509061c149c0860d08c615e401595a083630e7403b81b1021a003c27785e9052d06c61ce807708c61104b7e4091873a101412782d1012206c446c881508d621ec48c82b68417082c2b780b5085a115a105c39d041611ac1688ecb09ea101430c82a7051f205415b420ba9624d7a0d8c40d0362093c05a83b283631c0417484050122103446c888112be1fdc2ed83b3102a02d443e82b6829702d4a1e81b081e702d414c965080df4fbc44d403981e600e4222806f102637aa037c03901e611141548cbb00de082c16984070296379431981ef1ab23784b8f881b1bd101be079820b00dd052e0798039055232ec105814a81e7) (q (ReplayFast.packedGroup 6 0xe6408f823b1381054612380870a5607ec1978307277616ec1178963091e1084453824d12ae4d844308299016a10b431b83bd1d3a201c27587190582054406541fb853202d40fd42478802068c1b1832e845f207404c8f590661080e04d84ea810f021c122820282cb093c04c82d10e02123c2128164810f021c1e441ff8e0221ec4ab89972a8e1fca0b2c5bb063a25a4ae085d8810f207403b80df02ca021c17e4165848a207404c807701be0b8c215822f065e07fc0b242458856280a10fc3b706824cba048c81d073a02d404c8091103a02d404c808d091d058e1ce831702c506b616882a6823f14ac08f848e82cb081c00f408d811a05920c0c25508664e244f14165849e0b444214163840e0b8c0ff801e822710d4122875526da17f4089414383da0fec4ad41018142501207ac1e3280a005434240dd82ca1d5416b89a281af10cc12a964680f7006cb9e82e10286035c03d8b7f04a60a9206bc01b039e5cf2061c63929c501ee00d81d52e79006e02b804d2776162cba1872b0036030c0ed807a80b71a743a7859d0b32470a026c0370596035c026814304aa2664a28404d80b600dc16580d71036013412a89992f461894a2340d78b16206c1694037806e03a2066c55b086101ee16a8b8e80b7087c0d6816301ae04041df80cd00b6087c0b181810292018c16580dd03c641340ed8477216601ec0e686250822529407a882300be048483241cd988a020462140cd820227f42c5405b8202016c066813f077d03360b181ad043e035a02dc21f02c604040d6805b077e035a02dc21f02c60604080814900c606b4165805b019a429ca2283a11d2a017a02dc62302c65d1402d94a500bd016e080814900c6087c1d082cb28ce016c9fa82b10fba07320b1c10102920b2c0b1854f02020b2c2c581430aa61cbc1e2945081af035c06e90a4846b0404a234163809a0b4c12a8999039e058a0d6c1010292110c0d682ef073e206c6e2423186c2526c16f421f820201c20b1c2eb02c506b607485a48303035c06280dd20a904060748101006f094c02b881b006d04c628c813082db05b48a79155068645620b6c16d229a0edc8ab416d86820e1c8a8416385de3312098d3f50a2e0b0a080c81f01d303a440e804081d700ac41040e985de0262070c00f00bd00ce17281d50065033e050812481870b5460d404180ae5bf41758041024902ee1238402812f48dca194057812e206c02b4097812e4eec16940af98960b7460d4097903e015e9dd80af00ae01dc04b40af903a4eec2c540978202026416e82fe80af026407582e90ae5013617582ef05c23472021c2c50f66142a020c015270100fe30d8859133900de14b826f05e200ce0ee8c02803f007c837803f23da00cc12491f6806700fc8f6801f20de00dc8c8803323ea05b43ec91ff277201341aa91f100820f9426688f7001253fc118813123b6038406780c300aa438c45b9128808347d400f906f07460f1c004852323dd00fe01f91f1003e41bc01b919123ea05b402091f7046a476c02a86d5067a0522020d1f5003e41bc1e7803f23e2007c8378037232247d40b684c923de0ff4387403f803e41bc01b9191006647d40b6838f0b3601341f291ff11ee50741e886b7087500de00f906f23ea00fc0c0803723d900fe00f906f00ae47c48fa804123ee01342274037803e41bc02b91f1006e47d402191ef078e01048fb82b123b61b0405783d1118e00fc04b40af80ae47c402091f723ea16640b14057a3ea007c837804323de0f1c02091f7099a105a021c04123ee1a7ca7c801f20de01048fb84d3082d010600f906f23ea1b64ac08249070a00fc8f691ff2a3601348f8403f803e1114837401f815e438c010803f00120104484804313a2017c03d8057003d02be01f80ba812f4f4c1f2409587aa4eac1f04021804247b401f8593043e056c4e84021807e164c10f8043001201048fa826b1e7602548f884d1099614948fb91ef23f602bc0bc86b300424594871807b003e03a422381ad012d02561c991f50b3646442cc91ff070a025201fc04123ea136426784d523ee47c48f782a323da05e48b2803f0b3602948c8403fa3ea010426c91f7054647b426a91ef099e47c435b823323b605e48b294c1014a05848c883e5007e0ffa151c041099e47c415184d923ee1adc26a91ef23ea017c1e588c3276a22cc8b280a513510a8e0ad91f50b26166c15191f50b32166c1bc91fe8547582c8c84041a3ea21548f8838723ee01043f291ec808347d442a91f1070e47dc1a091ef0d3e1f648ff837300123cdc8ed86c100820d4c22b8213226623fc151912888af47d442a91f1070e47dc1a091ef0fb247fc2cc82870aca21c49e9817f0a79113e3ec91fe888b05f48fa443b8fba47da20bc0d9001110163ec813c87ff52d41e843fd8ace3b7c9d583d486f30de48c843cf86760f1c8fb93b323dd0d7e336835f25b2167c977435f8b360d7a1adc6390c461564bd285890d521f843e9817310a653e20e6c3a11455061e0c381cc837f06fc07f42bf9f1a55949f44261879e073c15b425fa4aa034c877425783b6029a125d051006a44f20f0c1cf0905072e2a5848909b507160e284f503962dcc129824717f9072e0e281e3197d071640f84f480df10cc03741a3880e101406f419f88fa56120cec5b5099e0bda0c3c1e10cc2) (ReplayFast.packedGroup 6 0x21424140ad80ba277a03ec07d20cd017640f805c814f060cb56405d903a02d404c800701e601dc0a4881503c21ddc130405980b2038402e814880b301740568059014e0522056c40d000e02b40a4806302d2058c0b38faf0be21ee4495976082c705a4056814900c6122402c81ab02c6001c495819a835705244d48126833705242068007033205cc9ad88a3089217d44cf960882cf059c0a44169903e02b40a48007016a114414c81272cc204ea056c81f01d201dc40e85a90e2603cc02c80bf015a179a0b3c05902c705f401d413b82fa02fc0bd9148824f05f414040a781c20ec4a734091814e02440b1410d8d4a253a037c40f00de04a43f6831482130cec1509094820f0204080c439083503f64129509092a01aa07cc959002d03d696d828725a103be311829d2d723a42067c6252f46033a073d171068245ba067c071103e094a027d5cb009d01f60b490a6804b0064012403f80fa0e2a012d657048a5012000c001009a0064a0240018002049402681fd007e0494012403f824a020c0ee81df03da1704183803f011e1152000c0cf0202033ca02804d077600041458135031903769dd804c8003033ca028083009a077404d83bb081e00540cd86490516000414884790c1613b409d40cf80320136026810d2df90136b7e804d01c22024050404d803251440a481cf0906013440e8085a8a2026440a827f04c210b43bb947a809b073ca28881d016a02643bb828e805303f40b34019800e013400c80290c4a03e2026c01901ea037404280e7082251cc0a48007009a03bc06740f581ba021407381ab0e461044a398625000e013407780f51f5e1e245fc827881bb039c20894730356041c00387230212037402682fa82474f541fb4109800e0422089c3a7046103beba194710f11039e026800701ce4eecba140e7809a006407a8085040e0524003811301ce0efc1ba881b01dd044e00c80850fca039a07ac6250c7e049a073c019009a039c06740ef86065602073c00703e20c0a067c29702f605fc84b4085aa6e274490b40198032013400380cf05b501fe003801501de06d200cc007009a033c22d8085003210440734019800e0134042816100ba03d4765801900fe579c08981c305f6425c03389d12b2903d6003804d010a039e07382072ef6007a077c0071266531c00a87ee809b0134003801b01de052410682d901ea024c02e81e30826066c9dd801503624d6c324826b01361b3402f83bf0a16048c731908f2c1e418413b82e6841b001c0a480f50126175403f404d809a165404984130c4a4d6c2a88007005218fc13781490b2e11640f1805d2b720c0410d86672f46083446e8246841b53e48488337041a423c765839f12ed0136209800708b2013210dc5950126104c312935b0aa210f422c821b000e00a40d083010506013400380290c7e104c312935b04de052422c8279052f423c0be9290850705241cf8311074e26fc6e387771a9909e600383bf06721132137c9d1014a0702135d6b1014a0c9a10fc1db03c6310a08fc26b043e047c1c392fe84d74c3c9a483432655098e1d683b30599045608a81c90295093e0b58148849b4bac96a83c72155092628a9788848f0f4caa4423ba5864ac41a092a6845f32240e48c1a8407195c49441ff880a16ba0fdd19b20d2089c8d241ad8c720d6c2ac8185134d05960b281ad070e0e5486641ada1860cec99541758c724fd44eb858e82cb434c9a4838f265d05763f280fe82a3051c86690b9076e434a0a3c147261e0cec98a414787820f1c9a441438286430c86683412171050e0a1930f071e4bfa0a1c3c706b24caa09bc3ab07464c3a08fc21f262904560a380df0e0609e2082c1e51a3a1c0438282cc810f0774041c08706ba5014b7e93bb06360414141811527b2531c49980830a5504560438115010e01041a7834d010e0d7404d814309d50416043835d280a5bf49dd804108ba0fec295839b023e04141a6411f810e5014b7e93bb08ba14ac1ae83fb0636531c4998083823a027c04141158a5600963248024820b1bec1014087902a045440e80990596054418d834d020a021c06f824f01361924275965f0c66027c4184087869a04140a8811f010e14ac03b83c902ba0e7c04d829a823f045440e844b01320b2c0a8831b010e14ac08e8815069a1c7408292270bbe027c31586450b4213ac06f812300ee0f22082c115103a026416581510636123c09b86370209045640a811507260d340a8831b010e14ac40e8099023e123cae0896926c20594197827f03fe01dc1cf83c882cb021c29581510636107c1cc89b3079201dc06f411f822a0e4c40e8099069a021c29581510636107c217845304fe0fcc205832f05ba037c13185e10359045608f848f085e09fc0a8831b010e14ac29082ab02ba49041de83c900ba58b4b58811522d605d4924411f869a021c29581510636107c08f83cd103a0264ae0871d12da22240ae9576823f047c19781b902a20c6c0fd8077103a059406f41fb8372515a08fc1fb03720d34043852b02a20c6c40e83b9013257044b59361112e07fc03b83c9023e0d9a0ffc3d307ba037c0d181fe83f706e4a2b81b902a20c6c03b939f01be0cbc40e816482a3021c2958299085a02d4123822f12ae258c430889503f60cbc18393bb0b76123c21088a7049a20541a681510792)))) (q (q (ReplayFast.packedGroup 6 0x2063c7890001030e4e28000816b252400040ad920a0002052d4a70001028e23e80008143504c000409ba892000204cc7170001024e31c8000812318ec000408d8c460002043c81b0001021631f80008107152c000407f9026000203ec659000101e632b800080cf195400040598c4a000202ac18d02b6062a027c04f25420f0484b404f86760edc848404b87464d22017c427084632240948caa8047153c000401380021894209935b0002013c011802b00260efc000841304aa066403c86070bfa180c31286592f46080a009c0010b2e004c027802f2902019c025404d8d361a8c3f3404b8002013c01f402f8002013c0a48001009e00ac0118215077e011c028802e80270004209862526b60004011804f0026015402881190b1d004e00089e90046004c2b080e50096536c3e480010c7216ca025c0010c721b4c36a85b8807f00bc0a4403583960002011c001082618949ad800100fa012c026863900b20104011802b009e165c3128035278e51dcaae89730fb200fcbd1813b214e42a41c390a2806b000402580590082008c015804f007e00d203ec001009a008c02784130b2e01f4495807f0a1a00043128199088e163a03fc0010046165c0278413009a01f449586030f72001203ed58d000101de65e86ff1989013600085970046013c0ac802b00b201040a480770002013c0a48597004600ac026805e80ef049c01f906080b30004027802b00460efa026c1e30241012e000804f029101060678000807f044c1b040238002104c312802326b500c626f81f2805f00c402040238002013c01794771036008c0cc82550866104c1898597009a0ab401f857d1dd61a7c061948100960bb4164403f80021f643ef80a50aca03940278597138a055c0a4868d02fa05fc01f404d80020294219804f082609542cb8625033201341c487e707d216142bf81bf0caa2304305851105910136219831306fe0534a6983f103ea014c4bf8004805f0004011804f0c4a052401780412f4601c2020c12700f900be0008023009e0524017803182fe00d2017c001129a017c1c687d9009e0e84017911f0a9606fa017c001129a017c0278067009205ac8ca8271047e08948d24023800210cc027841304aa18940cc8149004601040c083f110da0dbc2b2836d10a2017c3f281bf036a1a24018802f074209b4a1c804d009215240aa816b00b208a48d340598b3208a48d0404d939a0e82017c7e10fca00bc116403184aa09f47cc82c0805f00c41a7829900e2035c024827d0a92061c0aa81d706f61a5c01786b9042621bc1f140418002008c219804f0c4a180c02087e10b0d008e0008433009e104c0cc802303020106a3b83e90fb60e42011d11f0866095402087db0002066420983130fda17f41f4857d009e05243128391014a206c002922508ea0a540118093116a054c248805f038e0134113817d1ef501360be89b6808300040cc82550866104c1898041009a07dc352894f2d920a142ca404d80020954209857d223e189414a88b52826000420982550c4a066432a80b10c161444a1c4043af460002020c0010c4a199cbd194f8807f41c484090a3215e429c37890a0806b049cbdd402b903e0002012c02b003e0094491402b8446090c1154025844a08f483f401b86923b543794007a23e0ab407f4001800e2074000401586764ab2000c007000200ac01f8463004a006c00c9405002a01042e093bb0ba200d415f924100860bea01ac02b007e118c012800700020064a028041277617442e08015010600d4026854d09c6138488f845527ea102404780d9018e411ca22824a809b00ac01f84632776009402691d32c0e439a026c02b00c200fc2318019280a00d401280072776174417f80150a1658b4844908705421e04842404380320afc92b924124b2010c03083b7070e0a84840925124a6495402483828087153412f925504fa031ca22912a8083043c3484015800e00ac01f846310221ba403086d900325014012850b00360054000809b2776017c17f85d1008601041f385c101460762020c6e70dc639840668690807f06e4026402b8056078c0ee8149024a020a015c02b03ba01342db80828057001c09f8000800f00ac0a4804100b200fc1de807701d2020c02e80ad007e020c3a8842d000e01fc18b80990e2616a404891ad252a07a40dd835106aa45149268e510015016601f83bd00ee03a403f87130b520104041805d00b2426c0c182ba808300fc03b85a90e2603a40d08141013a03cc87d403f807e010406e82fe80830134020843d104101064108299004a237c325803f0a1600ac22d804100fe0c5c2e096ef04224904b8287e10fca58b492795812492018488f83fd248501fe01f802b00fe116c02688c5104101fe015814900fe01dc050407f807e00ac04c83e7082a01dc21b807f010618c4046813280ff00fc1f3802b082a017403f816f085a0ef43a8407f80ee10dc70a8418807f00ac22080eb02920384043402b83b6020c01f80ad039e076c041803f000e00ac02f846b051e001cb3889c7038a3b2c234403f83b6020c0f18099009a00fc209807f069500ae04d816128ae068401581cf01322084042820b012102160b081cf0056208402e808504ae0adc04c84832d86257c41c85750ade09540158821085a0174042840d033202b444786ba810b) (q (ReplayFast.packedGroup 6 0x203402f91e30fb200ac043830105a600a2097c713022a002a096c713013a045488a412b811a010c4194123811a010a085ce791cce0edc73a407b85a6080403d40fd9886312c62689f9183503ee36181a701fa0ab407d873c820b04140858371221d042e2cc83f8820b438488c859b222103f60d391d70559031691780c5067607ea07dc2590525025ea22809681eb09d470440a1814211da079c239212a090495b40c5a0ce418c1db9068817f02fc062901b078e3f82062c33b07823f7205fce771ce60edc732406b860619fc180404b809605949d981428097012c035846502a101ae363811700d602fc0628e7d049241ac3f290cd0322093a062c04b017e1b1c0358465022e1f94002824d049205ec07d40bf80f201ae025806b2192042c866406b80960f1c1d5933c809701ac025902f1fce1a7c238404b809602fc062822112264ecc34040e581ca11da05fc04b0a3203cc05f91528097012c07981372611012e079806b2766012c9a140f380d642e49d990d280d701ac85c90cd0542432473e86d9022e088423b808d2f8e1a02035c06b06761b6407989130b9503ce19d832d267a408c062c117012611dc04685590a4d01ae36c8146802b01ac062838f002903168498387213100be043802e80d74af484b83952555013e02792a3257a0f1c84c403f8a32145448e402f807e0414017913321cd00be079810501ea537c46e802b00fe01ac017805f0fa2580c38982c700660f0c0aa40c383ae030c2cc859b2381030e0f391ba805f00ac38980f5058e00fc06180f3020a040403f804500d601e403382630dee00142da89a92f1655bc3d587d90fa6063430080bb0102185c39c840f018a03f44a98429005d03160db803329d6098c46e86f70246099c42e816d0e3203143ab4123a91e44cc42e40fd926a24dc9b088a50a062012035c0f501fa017c0618105076a063438982c701e601e4033803f005601fc0228633006603c4a7582630dee01ac899804702460f0c1c687190f5624e4400412382021974b9785310e1a57bc27280bb072e155c04086170ae23f6c98d4105807e04ac0824107a836078c6254105807e5efcab880f580e200fa079c03f11ba11fc0e980e7806a01c2061c03f018623740e9804d00e1030ea7580e6807f53ac01f960301fd00fe03c8067018653ac002803f01ea146407940f5a9d6237437b80f50062197430440f3ac0600c201fc191007d030e46e80050fca03cc03c94eb0062041406186a7066d030e3f280f300ce2374a7580310a32001401580790e26041408381c10fb6030c02f8913024603843428149050a0e8401d412380660f0c4f7922f03f60f1c2ce90d48187143c03c80670fc21f940158005092a24c406188e1288e02ec0198101067a02041e190b724d2089c90a4107830a0be412441058dee0aa407ac075049103ce07f80a12e9d03be1e983de81cf036419480ea81b304b407740a1811a028206ac14b03a2041203bc1e3039e01da053c0330dfe0402052c1dd18c1012611d893b0ad6039a022c25d03aa07246264039820e02ea01ac093008a029c01c803d009200d426887d90b5d01260358045807202940ad80452de6012403280470b6a578406a889f02da471497e9329037607142b387d32661035606a80d9076e08cc93140d9846649b206ad2d1076e4b62053c03900d6136401a40a5812602942ac899101e6029c0354039812600e40528991070500e686b828701aa056c07a921b240600e403580470466478201cc09301aa0a1c07a921b2432164c0b0806509aa00e4026803d01b20024a888183028a48744eb86870e9a487c8b38269024503d604980d508ca056c2c98161025e4b6407a868f08ee019426a8039009a00f496b95110306051496e89d70e9a4b7c8bd92530d72048a097c28701aa08fc099806b008e04ba099c23f050e024c06a806509aa00e401e814513ae04be112926e824715ac09183f4825b04bc150812c825f04bc1b9810b25f904be9838341264104b60778387076e4be2036c56901750046008806c81bb1564079404d814a013432f803d0126037407f81830b62012401a806a8253266c95b40dd8fb203740268183010e029432f95692c05013609687df025e00f404980a5025a1f4c2d786a3009a04a40ad959d0cbe03a401580870ac61c4c4a78033006a0ae41d69445051a09ec4c5412f825a1a8c026812902b60634ace8773014217dc19a884b0056021c03f85630e26237410482890e6610fa096c04d0252056c0c680a50cbe024c01e87cb069204bc3f385ad025904be04987d90d4216ba026c129012600f4043804d0fb216bc2689602809b02940439719005604a40ad959d031a197c074804d01761f9c1ab80ef05ea15ac2b3918123060ddc8c3404d810e04a40ad818d014a197c26d85ad0fce0134aec4129814a04a4ba796c50fca064a094c15d032500360af847701da0032077c0ef260a4bec1bb930c81df03bc98f8343267503be19f83a5265100060778000824f080c000412582ea0002090c1ad000104661078000807300e400040d181a20002045c08b0001044e0ce8000821f067c000400d801a0002079d3fb0001025e04b800081d7519400040e9a8be0002072c12f0001037617b800081b30c24000403d807a000206bc1ef0001033e1298000819b20bc000407380e6) (ReplayFast.packedGroup 6 0x21c131822109261254010833d0811008623f80e7010e1f9407f822104c600ac01083af27ea1022010c7e5077e008418183012dc2004ca23402181fe0884131802080a7031ca23404982b60522020c0d701fd00fe01582c7060500ee03c80672196042c05f8031004600bc28c850f0a2e00ec2e7804b024e1d04076803f0056033cb778032807f1464011803f0382502402e9484807f014c01f403da03a39d41ca8ff6806b00f401a8387072a39ca01ed01b1cee0e3c7fc40359fea0cec734402d82b601c2014c031060601ec00a402181e6002200fc02b010e0c04169800e80070314917805b0b3a0edc19d90ba80031b640078021005203fc0009581223e251c35690d70776540420780a3021e04440668e610aba56a404d818e8003003c36c802901fe000401080030482007a000c027001e1b640438021000200b404180fe805b1b642639095060a1d34086909a8003003c84b80270042058436c802901fe122c01680352c82447c4a386ad21ae0eeca80840f021e4fc4ad48000806b41fc35c86d91d72427c34583f7124a4f4c1ea856521ae5602016c029001e009c010848b091a1b6407f8003067a007c11f908e8053020c013c021001e1b640138517005242740168741005e426a016c02b019e003c02780870a32414c110802f017200cc824891b048e0272014c00f004e008428c833b0075009e0849097065a4ad2010c00f0db2032400a400f804e14cc0ad800f01ae55c40108029223e007c0ad80d72ae2132c0138533001e03ac05682bd07b100a60ad80d72ae2009c299800f0042132c095801102b600a41c290d707dd00a6013853302b6003c34987e6804f035c014800f004e056c04180e28053009c26a84cb2552056c947800f002200b4014805e805b00f40ad928f001e035c3b98125025100a695a859925760e14094402782b6035cab8400f81ae00ac0ad800f00be00d4ace8eb508fe0374014802d09b2010401380ba805b00ac07492b5253e01b48b94029810e14cc131803d0615003e2c991e3001e1f6401440278fbe0122007c9510b26478c26c800f256a4aa42cc87d92575003e008802709b2164c8f1800f010e025c07580ad06521f6403f80fb056a04bc08a8599255d009e01384d10a6603a404b80d321ed009e0438262804300ac04380ff09b6009c044806501ae038c010802d22da45bc8bb8233047e007c8b586d50e0e1a9c8bc81a9053d0086015847f006a017c043802725224a8495e898f047e1b5401087070d4e4afc27c874d059900b601580ff004e035c0b080cb005603fc013806501ae038c26d808902c203bc951802d0ad202541ea84f909f623e496390f9276a39341f18699003d03be06b808702f208cc11f8f93248647bc9fa8f650daa1c1c1c086a70b1a4a9c952856b064a1d3413985c92f69038e95a929f256e4a3c0bc917281af060c00840cba5164a4c2bb916c8137014c043815f0136035c051947f04ca0692030c01100c206440c580930776269c2b08559023501861e18061002206441dd87db00be00440aa891300b655e4061c0470095016e91781fb0b3a435494282272475001e091801103220ed41dd818b00b6018400380c30193020c09e40c3a7ea00ac04181010a7e1022003c083000d018600887e50321016e1dd9723005602ec02f839700b61f741b589070a9228ac11383eb06f5016e1cb83c300c2432a00dc58308ed004600880ef0056006c26c84d712061f64074811300be016c061810109f6025c082408b8056021c62581d51805006e06487ab00fe00440ad818d01120194077802b010e006ca8c86d301961f241be805f01c200cc08080450122020c0218633013217d409980bb0aae14fc177808b17ee038c07b812d247e326a045c53f086603c40158087032e10a475481c912d21bfc10c8c2b2ab2040ca6784fc803703243e987ab00fe00440ad818d01de00ac043801b0116017c07080330202011431980910106010c04c860d21ae02ec099853f01f104ce0808a190a8625a207cc07f010600ac02f80e1008a18cc0808087006603c40998bf701c603e43be413380fe056c01580871d5225a437f9365268a00743be871317b60a24353894f18362594b6481328117022c008401b819200440ad818d01de022c091807f0fa604dc015808702b60fbc18182c70276046c00d830f0fa2237409f413b8056021c0ad83ef060201fc1f68a2127ce020c26d41378056021c0ad83ef06060b1c0808033099e0502064c01102b60634077802b010e044c3f3805f01c2458409b84cf027603240198101028314fc4c540c99eca4fd42ee80c92a4d04ee0918010826f0d7c0aa823f0a91004642a80110fb2004404387e5295e3ad401780ef005616d41c6805f01c20d7c061803902560ab42a4807f0fbe029c022818700160c8c3d98d8303ba30a2008c0110b6a017c070813b02a90046017809101de004402f956f08ee047c023c02b010e033c053401180221f6c0c64011810e003c017800501de00ac0c4813704420044023813f814e23ea09bc087001e03bc015802f026d04ee01580ef010e0f0c0194137814e047a008c09108ee0044a7c40efa1ce02142ef83d301de01641638fae82670f4c04381f90f2e537c46e91612f2903beb2b80851d323e3401580870602056c0c690e7288a177c05483a901de))) (q (ReplayFast.packedGroup 6 0x4eec054965700be0fec00180290029000e0ee88b90eee053a000c00500024eec001800b0291000e02c821f03b6000a005c0012776001400680a92cae017c01d800380b200f2000c005011a18342fa8059288e04043bb822f00162fdc000803900f2000c37f853f001e11dc984400180b202340058bf702021ddc117853f288e020c00c800102b61f9427184e1000e435ca8d8408800317c400d8001002e017a00cc08700b205c409640178122020c0688489027202ac2d581fe800310a437f853f0ff618342fa80590001003e04384290dfe14fc3fd8713009a017c000c00112e2258c00e83332d860b2c1578c2a8017021c04881010dfe14fc05d9447011e0724203877d0d8a258423280391076009404180170c3604b4078856919360154889933d081e0eec7269445009a0c32002c08701220064015807f0086000c03e802f000a098c0168035006e003ca2380450066029c00d811700162fdc1e185d68017047430e802b085218dcaac8719003a21ac00081bd00be027c47487ab001500764b88963127a3aa43f8801d0eb5003e0438035005a01fc01580192776003c6258c4d007b1ddc60d400f810e4eec01b8035005a010c017800300fe00ac04781db029202a4b2b805f064200f470480f50c6620144b48857002e03c40078172807b1bfc007804a80771ddc3be96271a9900de04380350056006411a93bb00ae0bcc0574035810e00640ee81d503c6052401a82f100ae300a01ac08703aa0774016807f0056006401a8037277600846014037810e07540ee803717e21ddc6014037810e078c0a481dd0152595c02f8037184a3064b1388b8806f021c0f181490152017cb2b81dd0eee26fc1fd8980806b021c0f1814903aa077412e8c6d2776595c37f861d0063168c1b283d6805b00ac00c802d002b005460e81dd1ab500b603f802b043e04040a480a92cae004c02f81dd07f63174014c9811871003e011800e803b1eac36c83688033010c00e8071010e00740a4802b005e012c00c80768017020c01781170096002c28a80d702321f6408f4027813659a2012c083063d005e31080168047021c180401d8056033a004c177004900060dc81c90116072443581d505de18dc29f86ff003a306caac8719000210040d18c2b00de1fec61a83332d1e25a404f80b9114a04ac05a850701060732000c53f0dfe18dcaac87190ff606e47ac895726c20ccc7b483c30dfe01d47ac895726c21b6429f873f00fe03f4626863708523aa43d580830012511c00083b5068a1f9c46e821d012210cc39f834501b6184ca6f863d056614b2004c4330db20e4c11f87e72cda002406f8255046e184c88f8217070203fa010c6ff0c3a0bc41fd88b91ed2258c45882f103aa1cfc03a81e302920004180830300fe301420e83d7017a0e6c5f9823717e9006e0088190802b4eec0804013801a01fc6fa400d819e04040678c430c42101cb2b8dbd084600344b493650fea1e5404382cd0fee1be437e896d1072015c0428195157e4eec6ad871d0026026409585331b221d643cc81eb04a21b6404696570ff602a4021805f0006081431987e709d220b4510855529f2161a009c087059a4eec6ad871d019e310c3108407001a25a49b287f50f2a1fdc0f2896d1072015c280840f0776004c3ac8591068e0c0406b83a90365004e02b808706020002006d6570ff61d9c12d400782b603a40158087000e4eec8738301288a4132003c0e9005600340018087000e00ca006c003091226a2001c7e50006003405080d8801b00b4010802b0fca000c013800d02920e8402f80130fb601ca009c4770061003600187e5006200340248165018e011a006c7e5000600340098015006e00c401d801b04aa104c4d0401b815602c42898031006a51c400d83db01c9006e0d7806908ed004e00680030fca00c40118303003600ec0098e9508ed006e01180030fca02cc018803f29d6029c0b2400d804602c405985130122000c3f28031044200d4013805f074205241da80e1288a00a418194eb1e8e0f6c00d800d055100a601b8014804f00a401580cf005a00a4013802327761f9400183bb0062447c1da802b0066018491781850b020144333847b02420032014c027005200f40158052807b00ac0168027009e4eec01e404f8fca000c4c18030807b000c3f2802d006200a40248027002600f40a440498046024432e94aa807b008c06a81648053000c3f2802d004e0124015803d006a00c401182210122144c05880ab059e00a422f801280531c4ca388028809300ac013803b8166511a013c0270092008601180030fca00ac010402780560584038802300061f94010c30105a60052001c02100be009c001807100ba1f940a483a100c600ea013c7e50042000c038805f1226052411083a1245d000e010805f02b60ed4070802b00ba008c48987e5004e0274b638841092e199c36894f9009e0c0413e93bb02be000a013c05d0042056c1dd83b50056008c3f28027009e0c049dd805a809f00ac01b804e804f447c28b802b0a32008c489802702620c0c03580c10631009e0158301006e009c05b405d8fca00b405080fe804311fc07380210152016e01780c2804300843ed847f01ce01e400280870056024c24a850f0a32145c01781491262012c19588e921ce511c47080d480431f9423f80e701fe) (q (ReplayFast.packedGroup 3 0x1640528dfa8007021c9dd96570152017c02b82cd0006020c0038025001a002c06b80412796008c004400d82b60572003c057011a435c006815b0fca001cb0380232b010036b2b808d003604d400580d7004e1372005c01f02e5000e043808d04c602041cb807908ee4c12000c0050c1a0164000800303ba078c178814900fe317402293bb2cae1bfc018400380020014046860d00b2000c03f800b0a7e3134bad8dfd008a1bfc20386c500ae175c9b4846501021b6438c808301fe02d415a8010801705240ed807f1899000e02c821f00260522000c00500b200040ee800300420402001c0050002078c0a481dd00b2) (ReplayFast.packedGroup 1 0x2b010e000400280590066001c004807f000500260438059020e0522003c087011a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38656 : (runProg 6 (evenMask 217) (s38656,get4 s38656 0) p38656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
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
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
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
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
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
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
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
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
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
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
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
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s38656 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3232 u61 61) u64 64),Z6588,(R u1 Z3 1)⟩,⟨(R u20 Z898 20),Z4195,Z7512,(R u20 Z898 20)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5068,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2322 109),Z5739,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3531,Z6807,(R u65 Z232 65)⟩,⟨Z1135,Z4422,Z7618,Z1135⟩,⟨(R Z1786 u39 39),Z5218,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2519 113),Z6016,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z486,Z3735,Z6984,Z486⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z4595 u102 102),Z7738,(R (R Z1252 u72 72) u84 84)⟩,⟨Z1943,(R Z5434 u102 102),Z1943,Z1943⟩,⟨(R u62 Z2749 62),Z6202,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z585,Z4056,Z7248,Z585⟩,⟨Z1403,(R Z4957 u102 102),Z1403,Z1403⟩,⟨Z2179,Z5580,Z2179,Z2179⟩,⟨(R u128 Z2886 128),Z6430,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 (R Z3314 u126 126) 128),(R Z6634 u108 108),(R u65 Z32 65)⟩,⟨Z988,Z4227,Z7537,Z988⟩,⟨(R u29 Z1565 29),Z5109,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z5798 u102 102),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u8 Z305 8),Z3589,Z6829,(R u8 Z305 8)⟩,⟨Z1161,Z4470,(R Z7645 u108 108),Z1161⟩,⟨Z1822,Z5240,Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z6062,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z519,Z3794,Z7042,Z519⟩,⟨Z1321,Z4654,Z7770,Z1321⟩,⟨(R u103 Z2016 103),Z5466,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2810 u39 39),Z6256,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z671,Z4095,Z7323,Z671⟩,⟨(R u20 Z1424 20),Z4980,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2210,Z5613,Z2210,Z2210⟩,⟨(R u124 Z2976 124),Z6470,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3385,Z6692,(R u1 Z104 1)⟩,⟨(R u20 Z1005 20),Z4326,Z7567,(R u20 Z1005 20)⟩,⟨Z1606,Z5138,Z1606,Z1606⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5922,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u8 Z359 8),Z3642,Z6850,(R u8 Z359 8)⟩,⟨Z1196,(R Z4518 u102 102),(R Z7669 u108 108),Z1196⟩,⟨Z1838,Z5262,Z1838,Z1838⟩,⟨(R u49 Z2591 49),Z6108,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z546,Z3848,(R Z7111 u108 108),Z546⟩,⟨Z1353,Z4694,(R Z7801 u108 108),Z1353⟩,⟨Z2047,Z5510,Z2047,Z2047⟩,⟨Z2841,Z6360,Z2841,Z2841⟩⟩,⟨⟨(R Z772 u80 80),Z4132,Z7360,(R Z772 u80 80)⟩,⟨(R u29 Z1468 29),Z5007,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2247,Z5657,Z2247,Z2247⟩,⟨(R u124 Z3031 124),(R Z6508 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z3460,Z6768,(R u20 (R u8 Z160 8) 20)⟩,⟨Z1095,Z4367,Z7586,Z1095⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5174,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2495 49),Z5986,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z406,Z3707,Z6930,Z406⟩,⟨(R u20 (R u8 Z1213 8) 20),Z4540,Z7703,(R u20 (R u8 Z1213 8) 20)⟩,⟨(R Z1869 u108 108),Z5293,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2649 u60 60),Z6152,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z565,Z3878,Z7165,Z565⟩,⟨Z1382,Z4917,Z1382,Z1382⟩,⟨(R u109 Z2122 109),Z5537,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2869,Z6392,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z793 16),Z4162,Z7492,(R u16 Z793 16)⟩,⟨(R u93 Z1491 93),Z5041,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2301 45),(R Z5708 u102 102),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6546,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3237 u61 61),(R Z6604 u108 108),(R u1 Z11 1)⟩,⟨(R Z931 u84 84),Z4202,Z7516,(R Z931 u84 84)⟩,⟨(R u93 Z1527 93),Z5089,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2326 109),Z5749,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u8 Z251 8),Z3540,Z6812,(R u8 Z251 8)⟩,⟨Z1140,Z4431,Z7625,Z1140⟩,⟨(R u103 Z1796 103),Z5224,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2523 49),Z6024,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z492,Z3756,(R Z6994 u108 108),Z492⟩,⟨(R u29 Z1260 29),(R Z4602 u102 102),Z7743,(R u29 Z1260 29)⟩,⟨Z1948,Z5439,Z1948,Z1948⟩,⟨Z2764,Z6212,Z2764,Z2764⟩⟩,⟨⟨Z605,Z4071,(R Z7258 u108 108),Z605⟩,⟨Z1408,Z4965,Z1408,Z1408⟩,⟨(R Z2184 u108 108),Z5592,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2927 113),Z6440,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3320,(R Z6645 u108 108),(R u1 Z41 1)⟩,⟨(R u20 Z993 20),Z4234,Z7542,(R u20 Z993 20)⟩,⟨(R u29 Z1569 29),Z5115,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z5806 u102 102),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩⟩,⟨⟨(R u103 Z341 103),Z3613,Z6833,(R u103 Z341 103)⟩,⟨Z1171,(R Z4480 u102 102),Z7652,Z1171⟩,⟨Z1826,Z5246,Z1826,Z1826⟩,⟨(R u113 Z2556 113),Z6070,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z531,Z3811,Z7083,Z531⟩,⟨Z1328,Z4659,(R Z7776 u108 108),Z1328⟩,⟨(R u103 Z2025 103),(R Z5476 u102 102),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2820,Z6270,Z2820,Z2820⟩⟩,⟨⟨Z696,Z4103,Z7334,Z696⟩,⟨(R Z1436 u60 60),Z4990,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2215,(R Z5624 u102 102),Z2215,Z2215⟩,⟨(R Z2997 u126 126),Z6480,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3395,Z6719,(R u65 Z118 65)⟩,⟨(R u20 Z1009 20),(R Z4336 u102 102),(R Z7571 u108 108),(R u20 Z1009 20)⟩,⟨(R u128 Z1639 128),Z5143,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5958,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u8 Z363 8),Z3649,Z6858,(R u8 Z363 8)⟩,⟨Z1200,Z4527,Z7675,Z1200⟩,⟨Z1847,(R Z5268 u102 102),Z1847,Z1847⟩,⟨(R u113 Z2605 113),Z6120,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z551,Z3854,(R Z7121 u108 108),Z551⟩,⟨Z1357,Z4707,(R Z7818 u108 108),Z1357⟩,⟨(R Z2051 u39 39),Z5517,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2847,Z6368,Z2847,Z2847⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4142,(R Z7370 u108 108),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1474 29),Z5014,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2255,Z5667,Z2255,Z2255⟩,⟨(R u124 Z3035 124),Z6516,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z3465,Z6773,(R (R Z189 u66 66) u72 72)⟩,⟨Z1111,Z4379,Z7591,Z1111⟩,⟨Z1729,Z5183,Z1729,Z1729⟩,⟨(R u113 Z2507 113),Z5994,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3715,(R Z6952 u108 108),(R u65 Z441 65)⟩,⟨(R u8 Z1217 8),(R Z4556 u102 102),(R Z7712 u108 108),(R u8 Z1217 8)⟩,⟨(R Z1894 u39 39),Z5299,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u124 Z2671 124),Z6172,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u16 Z571 16),Z3882,Z7207,(R u16 Z571 16)⟩,⟨Z1386,Z4924,Z1386,Z1386⟩,⟨Z2151,Z5545,Z2151,Z2151⟩,⟨(R u128 Z2874 128),Z6406,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4167,Z7496,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1495 93),Z5047,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2306 45),Z5713,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6556,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 (R u124 Z3295 124) 128),Z6612,(R u65 Z24 65)⟩,⟨(R u20 Z941 20),Z4211,Z7523,(R u20 Z941 20)⟩,⟨(R u93 Z1532 93),Z5095,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2331 45),(R Z5760 u102 102),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u8 Z263 8),Z3569,Z6819,(R u8 Z263 8)⟩,⟨Z1144,Z4448,(R Z7636 u108 108),Z1144⟩,⟨Z1801,Z5229,Z1801,Z1801⟩,⟨(R u49 Z2527 49),Z6046,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z501,Z3761,Z7007,Z501⟩,⟨(R u93 Z1292 93),(R Z4607 u102 102),(R Z7751 u108 108),(R u93 Z1292 93)⟩,⟨(R u103 Z2006 103),Z5450,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2783 u102 102),Z6224,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4079,Z7308,(R (R Z616 u80 80) u108 108)⟩,⟨Z1412,Z4969,Z1412,Z1412⟩,⟨(R Z2188 u108 108),(R Z5599 u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2939 113),Z6454,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨Z88,Z3327,Z6660,Z88⟩,⟨(R u20 Z997 20),Z4239,(R Z7547 u108 108),(R u20 Z997 20)⟩,⟨(R u93 Z1583 93),Z5123,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2386 45),Z5838,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u103 Z345 103),Z3619,Z6839,(R u103 Z345 103)⟩,⟨Z1179,Z4495,Z7657,Z1179⟩,⟨Z1830,Z5251,Z1830,Z1830⟩,⟨Z2575,Z6078,Z2575,Z2575⟩⟩,⟨⟨Z536,Z3820,Z7087,Z536⟩,⟨Z1335,Z4674,Z7784,Z1335⟩,⟨(R u103 Z2029 103),Z5493,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2828,Z6280,Z2828,Z2828⟩⟩,⟨⟨(R Z719 u80 80),Z4108,Z7344,(R Z719 u80 80)⟩,⟨Z1445,Z4996,Z1445,Z1445⟩,⟨(R Z2237 u108 108),Z5637,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3017,Z6488,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3422,Z6735,(R u65 Z128 65)⟩,⟨(R u29 Z1056 29),Z4348,Z7578,(R u29 Z1056 29)⟩,⟨(R u128 Z1650 128),Z5152,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u16 Z2453 16),Z5966,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3671,(R Z6867 u108 108),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1205,Z4531,Z7688,Z1205⟩,⟨Z1854,Z5273,Z1854,Z1854⟩,⟨(R u113 Z2615 113),Z6132,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z557,Z3861,Z7131,Z557⟩,⟨Z1368,Z4904,(R Z7825 u108 108),Z1368⟩,⟨Z2073,Z5526,Z2073,Z2073⟩,⟨Z2856,(R Z6374 u108 108),Z2856,Z2856⟩⟩,⟨⟨(R u16 Z783 16),Z4146,(R Z7380 u108 108),(R u16 Z783 16)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5022 u102 102),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2264,Z5687,Z2264,Z2264⟩,⟨Z3051,Z6528,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u84 84),Z3503,Z6795,(R (R (R Z193 u66 66) u72 72) u84 84)⟩,⟨Z1119,(R Z4388 u102 102),Z7606,Z1119⟩,⟨Z1735,Z5209,Z1735,Z1735⟩,⟨(R u113 Z2511 113),(R Z6001 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z459,Z3721,Z6966,Z459⟩,⟨(R u8 Z1221 8),Z4568,Z7718,(R u8 Z1221 8)⟩,⟨Z1927,Z5309,Z1927,Z1927⟩,⟨(R u113 Z2708 113),Z6184,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3886,Z7229,(R u16 Z576 16)⟩,⟨Z1391,(R Z4928 u102 102),Z1391,Z1391⟩,⟨Z2158,(R Z5554 u102 102),Z2158,Z2158⟩,⟨Z2878,Z6414,Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4172,Z7503,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1499 93),Z5059,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2314 109),(R Z5720 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z6572,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 Z3300 128),Z6624,(R u65 Z28 65)⟩,⟨(R Z983 u84 84),Z4216,(R Z7532 u108 108),(R Z983 u84 84)⟩,⟨(R u29 Z1555 29),Z5103,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5774,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u72 72) u102 102),Z3577,Z6823,(R (R (R Z296 u66 66) u72 72) u102 102)⟩,⟨Z1148,Z4454,Z7640,Z1148⟩,⟨Z1818,Z5235,Z1818,Z1818⟩,⟨(R u49 Z2532 49),Z6054,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z509 u66 66),Z3767,(R Z7020 u108 108),(R Z509 u66 66)⟩,⟨Z1309,(R Z4620 u102 102),Z7757,Z1309⟩,⟨(R u103 Z2010 103),Z5458,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2787,Z6244,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4086 u102 102),(R Z7313 u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1416,Z4974,Z1416,Z1416⟩,⟨Z2197,Z5604,Z2197,Z2197⟩,⟨(R u62 Z2953 62),Z6462,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3335,Z6678,(R u1 Z99 1)⟩,⟨(R u20 Z1001 20),Z4252,Z7554,(R u20 Z1001 20)⟩,⟨(R u93 Z1593 93),(R Z5129 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2409 109),Z5849,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3635,Z6843,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1184,Z4514,Z7662,Z1184⟩,⟨Z1834,Z5257,Z1834,Z1834⟩,⟨(R u49 Z2579 49),Z6086,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z542,Z3829,Z7091,Z542⟩,⟨Z1347,Z4679,Z7794,Z1347⟩,⟨(R u8 Z2043 8),Z5499,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u103 Z2832 103),Z6352,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z724,Z4122,Z7351,Z724⟩,⟨(R u124 Z1452 124),Z5002,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2241,Z5646,Z2241,Z2241⟩,⟨(R u124 Z3026 124),Z6500,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨Z141,Z3454,Z6748,Z141⟩,⟨(R u93 Z1077 93),Z4352,Z7582,(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5160 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2483 u80 80) u108 108),Z5978,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3677,Z6887,(R u16 (R u8 Z371 8) 16)⟩,⟨(R u8 Z1209 8),Z4535,(R Z7698 u108 108),(R u8 Z1209 8)⟩,⟨Z1863,(R Z5280 u102 102),Z1863,Z1863⟩,⟨Z2628,(R Z6144 u108 108),Z2628,Z2628⟩⟩,⟨⟨Z561,Z3874,(R Z7152 u108 108),Z561⟩,⟨Z1375,Z4911,Z7846,Z1375⟩,⟨(R u109 Z2110 109),Z5532,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2865 u64 64),Z6382,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u16 Z787 16),Z4152,Z7395,(R u16 Z787 16)⟩,⟨(R u93 Z1487 93),(R Z5028 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2268 u60 60),Z5693,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6540,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3521,Z6800,(R u1 Z207 1)⟩,⟨Z1127,Z4404,Z7610,Z1127⟩,⟨(R (R Z1761 u66 66) u102 102),(R Z5213 u102 102),(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨(R u113 Z2515 113),Z6008,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z481,Z3726,Z6976,Z481⟩,⟨Z1242,Z4575,Z7733,Z1242⟩,⟨Z1936,Z5427,Z1936,Z1936⟩,⟨(R u62 Z2736 62),Z6192,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z581,Z4051,Z7233,Z581⟩,⟨Z1396,Z4933,Z1396,Z1396⟩,⟨Z2162,Z5572,Z2162,Z2162⟩,⟨Z2882,(R Z6422 u108 108),Z2882,Z2882⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4186,Z7507,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1503 29),Z5063,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2318 109),Z5733,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6578,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3233 u61 61) u64 64),Z6592,(R u1 Z5 1)⟩,⟨Z908,Z4196,Z7513,Z908⟩,⟨(R u29 Z1508 29),Z5069,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2323 109),Z5742,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3533,Z6808,(R u65 Z233 65)⟩,⟨Z1136,Z4424,Z7620,Z1136⟩,⟨(R Z1788 u39 39),Z5221,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2520 113),Z6018,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z488,Z3737,(R Z6985 u108 108),Z488⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4596 u102 102),Z7739,(R (R Z1253 u72 72) u84 84)⟩,⟨Z1945,Z5436,Z1945,Z1945⟩,⟨Z2750,Z6204,Z2750,Z2750⟩⟩,⟨⟨Z593,Z4066,Z7249,Z593⟩,⟨Z1404,Z4960,Z1404,Z1404⟩,⟨Z2180,Z5587,Z2180,Z2180⟩,⟨Z2889,Z6432,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3317,(R Z6636 u108 108),(R (R u65 Z34 65) u66 66)⟩,⟨(R u20 Z990 20),Z4228,(R Z7539 u108 108),(R u20 Z990 20)⟩,⟨(R u29 Z1566 29),Z5110,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2356 109),(R Z5801 u102 102),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u8 Z308 8),Z3591,Z6830,(R u8 Z308 8)⟩,⟨Z1167,Z4471,Z7646,Z1167⟩,⟨Z1823,Z5241,Z1823,Z1823⟩,⟨(R u113 Z2553 113),Z6064,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z522,Z3795,Z7044,Z522⟩,⟨Z1322,Z4655,Z7771,Z1322⟩,⟨(R u103 Z2021 103),Z5468,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2816 103),Z6260,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u16 Z682 16),Z4096,(R Z7325 u108 108),(R u16 Z682 16)⟩,⟨Z1425,(R Z4982 u102 102),Z1425,Z1425⟩,⟨Z2211,(R Z5618 u102 102),Z2211,Z2211⟩,⟨(R u124 Z2986 124),Z6472,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3386,Z6696,(R u65 Z115 65)⟩,⟨(R u20 Z1006 20),Z4327,Z7568,(R u20 Z1006 20)⟩,⟨(R u16 Z1623 16),(R Z5139 u102 102),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2420 109),(R Z5926 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u8 Z360 8),Z3644,Z6851,(R u8 Z360 8)⟩,⟨Z1197,(R Z4519 u102 102),(R Z7670 u108 108),Z1197⟩,⟨Z1840,Z5263,Z1840,Z1840⟩,⟨(R u113 Z2602 113),Z6114,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z547,Z3849,Z7112,Z547⟩,⟨Z1354,Z4695,Z7803,Z1354⟩,⟨(R u8 Z2048 8),(R Z5512 u102 102),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2843,Z6362,Z2843,Z2843⟩⟩,⟨⟨(R Z773 u80 80),Z4134,Z7362,(R Z773 u80 80)⟩,⟨(R u29 Z1470 29),Z5008,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2249,Z5658,Z2249,Z2249⟩,⟨(R u124 Z3032 124),Z6510,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3462,Z6769,(R u20 Z161 20)⟩,⟨Z1101,Z4368,Z7588,Z1101⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5178,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2496 49),Z5988,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3708,Z6947,(R u1 Z408 1)⟩,⟨(R u20 Z1214 20),Z4550,Z7706,(R u20 Z1214 20)⟩,⟨(R Z1870 u108 108),Z5294,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u124 Z2659 124),Z6154,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u16 Z566 16),Z3879,(R Z7181 u108 108),(R u16 Z566 16)⟩,⟨Z1383,Z4920,Z1383,Z1383⟩,⟨Z2133,Z5538,Z2133,Z2133⟩,⟨(R u128 Z2871 128),Z6396,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4163,Z7493,(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1492 93),Z5042,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2302 45),Z5710,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3093 124),Z6548,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 Z3242 128),Z6606,(R u1 Z12 1)⟩,⟨(R (R Z932 u66 66) u84 84),Z4203,Z7517,(R (R Z932 u66 66) u84 84)⟩,⟨(R u93 Z1528 93),Z5090,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2328 109),(R Z5754 u102 102),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u8 Z260 8),Z3564,Z6813,(R u8 Z260 8)⟩,⟨Z1141,(R Z4435 u102 102),Z7633,Z1141⟩,⟨(R u103 Z1797 103),Z5225,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2524 49),Z6030,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z495,Z3758,Z6995,Z495⟩,⟨(R u93 Z1281 93),(R Z4603 u102 102),Z7745,(R u93 Z1281 93)⟩,⟨Z1949,Z5442,Z1949,Z1949⟩,⟨Z2773,Z6214,Z2773,Z2773⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4074,(R Z7273 u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1409,Z4966,Z1409,Z1409⟩,⟨(R Z2185 u108 108),Z5593,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2928 113),Z6444,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3324,(R Z6648 u108 108),(R u1 Z42 1)⟩,⟨(R u20 Z994 20),Z4235,Z7543,(R u20 Z994 20)⟩,⟨(R u93 Z1580 93),Z5116,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2382,(R Z5807 u102 102),Z2382,Z2382⟩⟩,⟨⟨(R u103 Z342 103),Z3614,Z6834,(R u103 Z342 103)⟩,⟨Z1172,Z4488,(R Z7653 u108 108),Z1172⟩,⟨Z1827,Z5247,Z1827,Z1827⟩,⟨(R u113 Z2557 113),Z6072,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z533,Z3813,Z7084,Z533⟩,⟨Z1329,Z4660,(R Z7777 u108 108),Z1329⟩,⟨(R u103 Z2026 103),(R Z5477 u102 102),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2821 103),Z6272,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z714,Z4104,(R Z7336 u108 108),Z714⟩,⟨Z1440,Z4991,Z1440,Z1440⟩,⟨Z2230,Z5632,Z2230,Z2230⟩,⟨Z2999,Z6482,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3399,Z6720,(R u65 Z125 65)⟩,⟨(R u20 Z1014 20),Z4343,Z7572,(R u20 Z1014 20)⟩,⟨(R u128 Z1641 128),Z5144,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u109 Z2424 109),Z5960,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3656,(R Z6863 u108 108),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1201,Z4528,Z7678,Z1201⟩,⟨Z1848,Z5270,Z1848,Z1848⟩,⟨(R u113 Z2612 113),Z6122,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z554,Z3855,Z7122,Z554⟩,⟨Z1358,Z4708,(R Z7819 u108 108),Z1358⟩,⟨(R u103 Z2061 103),Z5520,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2850,Z6369,Z2850,Z2850⟩⟩,⟨⟨(R u16 Z780 16),Z4143,Z7375,(R u16 Z780 16)⟩,⟨(R u29 Z1475 29),Z5015,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2257,Z5671,Z2257,Z2257⟩,⟨Z3038,Z6518,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u72 72) u84 84),Z3467,Z6774,(R (R (R Z190 u66 66) u72 72) u84 84)⟩,⟨Z1114,Z4384,Z7597,Z1114⟩,⟨Z1730,Z5186,Z1730,Z1730⟩,⟨(R u113 Z2508 113),Z5996,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3716,Z6954,(R u65 Z446 65)⟩,⟨(R u20 (R u8 Z1218 8) 20),Z4561,(R Z7713 u108 108),(R u20 (R u8 Z1218 8) 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5302,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2677 u84 84),Z6178,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u16 Z572 16),Z3883,Z7215,(R u16 Z572 16)⟩,⟨Z1388,Z4925,Z1388,Z1388⟩,⟨Z2152,Z5546,Z2152,Z2152⟩,⟨(R u128 Z2875 128),Z6408,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z830,Z4168,Z7498,Z830⟩,⟨(R u93 Z1496 93),Z5050,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2310 45),Z5716,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6560,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R u124 Z3296 124) 128),Z6616,(R u65 Z25 65)⟩,⟨Z962,Z4212,(R Z7524 u108 108),Z962⟩,⟨(R u93 Z1534 93),Z5097,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5768,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z281,Z3570,Z6820,Z281⟩,⟨Z1145,Z4450,Z7637,Z1145⟩,⟨(R u103 Z1808 103),Z5230,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2528 49),Z6048,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z504,Z3762,(R Z7009 u108 108),Z504⟩,⟨(R u93 Z1293 93),(R Z4608 u102 102),(R Z7752 u108 108),(R u93 Z1293 93)⟩,⟨(R u103 Z2007 103),Z5454,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R Z2784 u102 102) u126 126),Z6238,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4080,Z7309,(R (R Z617 u80 80) u108 108)⟩,⟨Z1413,(R Z4970 u102 102),Z1413,Z1413⟩,⟨Z2189,Z5601,Z2189,Z2189⟩,⟨Z2942,Z6456,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3328,Z6664,(R u1 Z90 1)⟩,⟨(R u20 Z998 20),Z4240,(R Z7550 u108 108),(R u20 Z998 20)⟩,⟨(R u93 Z1590 93),Z5126,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2394 45),Z5842,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u103 Z346 103),Z3620,Z6840,(R u103 Z346 103)⟩,⟨Z1180,Z4496,Z7658,Z1180⟩,⟨Z1831,Z5252,Z1831,Z1831⟩,⟨(R u49 Z2576 49),Z6080,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z537,Z3823,(R Z7088 u108 108),Z537⟩,⟨Z1341,Z4675,Z7785,Z1341⟩,⟨Z2030,Z5494,Z2030,Z2030⟩,⟨(R u103 Z2829 103),Z6284,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z720 u80 80),Z4118,(R Z7346 u108 108),(R Z720 u80 80)⟩,⟨(R u124 Z1446 124),Z4997,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2238 u108 108),Z5638,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3018,Z6494,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3427,Z6736,(R u65 Z129 65)⟩,⟨Z1065,Z4349,Z7579,Z1065⟩,⟨(R Z1653 u80 80),Z5156,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2456 u64 64),Z5968,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3672,Z6869,(R u16 (R u8 Z368 8) 16)⟩,⟨(R u20 Z1206 20),Z4532,Z7691,(R u20 Z1206 20)⟩,⟨Z1856,Z5276,Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z6136,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z558,Z3866,Z7132,Z558⟩,⟨Z1369,Z4907,(R Z7830 u108 108),Z1369⟩,⟨(R (R Z2082 u72 72) u102 102),Z5527,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨Z2859,(R Z6376 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u16 Z784 16),Z4147,Z7383,(R u16 Z784 16)⟩,⟨(R u93 Z1484 93),(R Z5023 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2265 u60 60),Z5688,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6534,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨Z194,Z3505,Z6796,Z194⟩,⟨Z1121,Z4400,Z7607,Z1121⟩,⟨Z1736,Z5210,Z1736,Z1736⟩,⟨(R u113 Z2512 113),(R Z6002 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z471,Z3722,Z6971,Z471⟩,⟨Z1229,Z4571,Z7719,Z1229⟩,⟨Z1930,Z5420,Z1930,Z1930⟩,⟨(R u113 Z2713 113),Z6185,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3931,Z7230,(R u16 Z577 16)⟩,⟨Z1393,Z4930,Z1393,Z1393⟩,⟨Z2159,(R Z5555 u102 102),Z2159,Z2159⟩,⟨Z2879,Z6416,Z2879,Z2879⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4174,Z7504,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1500,Z5060,Z1500,Z1500⟩,⟨(R u109 Z2315 109),(R Z5721 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z6573 u108 108),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u128 (R u124 Z3307 124) 128),(R Z6630 u108 108),(R u65 Z29 65)⟩,⟨(R Z984 u84 84),(R Z4219 u102 102),Z7533,(R Z984 u84 84)⟩,⟨(R u29 Z1556 29),Z5104,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2336 45),Z5779,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R (R Z298 u66 66) u102 102),Z3578,Z6824,(R (R Z298 u66 66) u102 102)⟩,⟨Z1154,Z4455,Z7641,Z1154⟩,⟨Z1819,Z5236,Z1819,Z1819⟩,⟨(R u113 Z2549 113),Z6056,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z510 u66 66),Z3769,Z7027,(R Z510 u66 66)⟩,⟨Z1311,Z4649,Z7761,Z1311⟩,⟨(R u103 Z2012 103),Z5459,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2792,Z6246,Z2792,Z2792⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4087 u102 102),Z7314,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u20 Z1418 20),Z4975,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2198,Z5607,Z2198,Z2198⟩,⟨(R u62 Z2965 62),Z6464,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3337,Z6680,(R u1 Z101 1)⟩,⟨(R u20 Z1002 20),Z4314,Z7555,(R u20 Z1002 20)⟩,⟨(R u93 Z1594 93),Z5133,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5853,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u8 Z356 8),Z3637,Z6846,(R u8 Z356 8)⟩,⟨Z1186,Z4515,Z7665,Z1186⟩,⟨Z1835,Z5258,Z1835,Z1835⟩,⟨(R u49 Z2586 49),Z6088,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z543,Z3830,Z7093,Z543⟩,⟨Z1348,Z4680,(R Z7797 u108 108),Z1348⟩,⟨Z2044,Z5502,Z2044,Z2044⟩,⟨(R u103 Z2833 103),Z6354,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 Z729 16),Z4123,Z7353,(R u16 Z729 16)⟩,⟨(R u124 Z1455 124),(R Z5003 u102 102),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2243,Z5653,Z2243,Z2243⟩,⟨(R u124 Z3028 124),Z6502,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z153 8) 20),Z3455,Z6752,(R u20 (R u8 Z153 8) 20)⟩,⟨(R u93 Z1082 93),Z4354,Z7583,(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5161 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),Z5980,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3679,Z6896,(R u8 Z372 8)⟩,⟨Z1210,Z4536,Z7699,Z1210⟩,⟨(R Z1865 u108 108),(R Z5281 u102 102),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2634,Z6146,Z2634,Z2634⟩⟩,⟨⟨Z562,Z3875,(R Z7153 u108 108),Z562⟩,⟨Z1377,(R Z4912 u102 102),Z1377,Z1377⟩,⟨(R u109 Z2115 109),(R Z5533 u102 102),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2866 u64 64),Z6384,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z4154 u102 102),Z7489,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1488 93),Z5036,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2297 45),Z5694,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z6541 u108 108),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3527,Z6801,(R u65 Z221 65)⟩,⟨Z1132,Z4406,(R Z7612 u108 108),Z1132⟩,⟨(R Z1762 u66 66),Z5215,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u113 Z2516 113),Z6010,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z482,Z3729,Z6977,Z482⟩,⟨(R (R Z1248 u72 72) u84 84),Z4576,(R Z7734 u108 108),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1937,Z5431,Z1937,Z1937⟩,⟨(R u62 Z2742 62),Z6193,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u16 Z582 16),Z4052,Z7239,(R u16 Z582 16)⟩,⟨Z1400,Z4936,Z1400,Z1400⟩,⟨Z2170,Z5573,Z2170,Z2170⟩,⟨(R u128 Z2883 128),(R Z6424 u108 108),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4187,Z7508,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5064 u102 102),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2319 109),Z5734,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,Z6580,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3234 u61 61) u64 64),Z6596,(R u1 Z6 1)⟩,⟨Z927,Z4198,Z7514,Z927⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5072,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2324 109),Z5743,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z244,Z3536,Z6810,Z244⟩,⟨Z1137,Z4426,Z7621,Z1137⟩,⟨Z1789,Z5222,Z1789,Z1789⟩,⟨(R u113 Z2521 113),Z6020,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z489,Z3738,Z6987,Z489⟩,⟨Z1254,(R Z4599 u102 102),(R Z7741 u108 108),Z1254⟩,⟨Z1946,Z5437,Z1946,Z1946⟩,⟨(R u62 Z2754 62),(R Z6208 u108 108),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z594,Z4068,(R Z7250 u108 108),Z594⟩,⟨Z1406,Z4961,Z1406,Z1406⟩,⟨Z2182,Z5588,Z2182,Z2182⟩,⟨(R u49 Z2895 49),Z6434,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3318,(R Z6640 u108 108),(R u1 Z39 1)⟩,⟨(R u20 Z991 20),Z4230,Z7540,(R u20 Z991 20)⟩,⟨(R u29 Z1567 29),Z5111,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2359 109),(R Z5802 u102 102),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z326 u39 39),Z3595,Z6831,(R Z326 u39 39)⟩,⟨Z1169,Z4472,Z7647,Z1169⟩,⟨Z1824,Z5242,Z1824,Z1824⟩,⟨(R u113 Z2554 113),Z6066,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z525,Z3797,Z7054,Z525⟩,⟨Z1323,Z4656,Z7773,Z1323⟩,⟨(R u103 Z2022 103),(R Z5474 u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2817,Z6264,Z2817,Z2817⟩⟩,⟨⟨(R u16 Z683 16),Z4099,Z7326,(R u16 Z683 16)⟩,⟨(R u20 Z1427 20),Z4986,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2212,(R Z5620 u102 102),Z2212,Z2212⟩,⟨(R u124 Z2987 124),Z6474,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3392,Z6704,(R u65 Z116 65)⟩,⟨(R u20 Z1007 20),Z4332,Z7569,(R u20 Z1007 20)⟩,⟨(R Z1628 u64 64),Z5141,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2421 109),Z5954,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3645,(R Z6856 u108 108),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1198,(R Z4520 u102 102),(R Z7671 u108 108),Z1198⟩,⟨Z1844,Z5264,Z1844,Z1844⟩,⟨(R u113 Z2603 113),Z6116,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z548,Z3850,Z7113,Z548⟩,⟨Z1355,Z4696,Z7809,Z1355⟩,⟨(R u8 Z2049 8),Z5514,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2844,Z6364,Z2844,Z2844⟩⟩,⟨⟨(R Z774 u80 80),Z4136,Z7364,(R Z774 u80 80)⟩,⟨(R u29 Z1471 29),Z5011,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2251,Z5659,Z2251,Z2251⟩,⟨(R u124 Z3033 124),Z6512,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨Z176,Z3463,Z6771,Z176⟩,⟨Z1107,Z4376,Z7589,Z1107⟩,⟨Z1712,Z5179,Z1712,Z1712⟩,⟨(R u49 Z2505 49),Z5990,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3710,Z6948,(R u65 Z434 65)⟩,⟨(R u8 Z1215 8),Z4551,Z7707,(R u8 Z1215 8)⟩,⟨Z1871,Z5297,Z1871,Z1871⟩,⟨(R u124 Z2662 124),Z6156,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z569,Z3880,Z7203,Z569⟩,⟨Z1384,Z4922,Z1384,Z1384⟩,⟨Z2136,Z5541,Z2136,Z2136⟩,⟨Z2872,Z6402,Z2872,Z2872⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4164,(R Z7494 u108 108),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1493 93),Z5043,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2303 45),Z5711,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6550,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3246 128),Z6608,(R u1 Z15 1)⟩,⟨(R (R Z933 u66 66) u84 84),Z4204,Z7519,(R (R Z933 u66 66) u84 84)⟩,⟨(R u93 Z1529 93),Z5091,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2329,(R Z5756 u102 102),Z2329,Z2329⟩⟩,⟨⟨(R u8 Z261 8),Z3566,Z6815,(R u8 Z261 8)⟩,⟨Z1142,Z4442,Z7634,Z1142⟩,⟨(R u103 Z1798 103),(R Z5226 u102 102),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2525 49),Z6032,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z497,Z3759,Z6996,Z497⟩,⟨(R u93 Z1286 93),(R Z4604 u102 102),(R Z7748 u108 108),(R u93 Z1286 93)⟩,⟨Z1950,Z5447,Z1950,Z1950⟩,⟨(R (R Z2781 u102 102) u126 126),Z6216,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4075,Z7284,(R (R Z614 u80 80) u108 108)⟩,⟨Z1410,Z4967,Z1410,Z1410⟩,⟨(R Z2186 u108 108),Z5597,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2933 113),Z6450,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3325,Z6654,(R u1 Z44 1)⟩,⟨(R u20 Z995 20),Z4236,Z7544,(R u20 Z995 20)⟩,⟨(R u93 Z1581 93),Z5120,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2383 45),(R Z5810 u102 102),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z343,Z3615,Z6836,Z343⟩,⟨Z1173,Z4492,Z7654,Z1173⟩,⟨Z1828,Z5248,Z1828,Z1828⟩,⟨(R u113 Z2558 113),(R Z6074 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z534,Z3816,Z7085,Z534⟩,⟨Z1330,Z4671,(R Z7779 u108 108),Z1330⟩,⟨(R u103 Z2027 103),Z5489,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2822,Z6274,Z2822,Z2822⟩⟩,⟨⟨Z715,Z4106,Z7338,Z715⟩,⟨Z1442,Z4992,Z1442,Z1442⟩,⟨Z2235,Z5633,Z2235,Z2235⟩,⟨Z3011,Z6484,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3413,Z6723,(R u65 Z126 65)⟩,⟨Z1042,Z4344,Z7573,Z1042⟩,⟨(R u128 Z1645 128),Z5147,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2435,Z5962,Z2435,Z2435⟩⟩,⟨⟨(R u8 Z365 8),Z3660,(R Z6864 u108 108),(R u8 Z365 8)⟩,⟨Z1203,Z4529,Z7679,Z1203⟩,⟨Z1850,Z5271,Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z6124,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z555,Z3856,Z7128,Z555⟩,⟨Z1359,Z4719,(R Z7821 u108 108),Z1359⟩,⟨(R u103 Z2062 103),Z5521,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2852,Z6370,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z781 16),Z4144,(R Z7377 u108 108),(R u16 Z781 16)⟩,⟨(R u29 Z1477 29),Z5016,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2260,(R Z5675 u102 102),Z2260,Z2260⟩,⟨Z3043,Z6520,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z3496,Z6793,(R (R Z191 u66 66) u84 84)⟩,⟨Z1117,(R Z4386 u102 102),(R Z7598 u108 108),Z1117⟩,⟨Z1733,Z5189,Z1733,Z1733⟩,⟨(R u113 Z2509 113),Z5998,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3718,Z6959,(R u65 Z447 65)⟩,⟨(R u20 Z1219 20),Z4564,(R Z7715 u108 108),(R u20 Z1219 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5303,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2682 49),Z6180,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z574,Z3884,Z7227,Z574⟩,⟨Z1389,Z4926,Z1389,Z1389⟩,⟨Z2156,Z5547,Z2156,Z2156⟩,⟨Z2876,Z6410,Z2876,Z2876⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4170,Z7501,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1497 93),Z5053,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5718 u102 102),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6564,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 (R u124 Z3297 124) 128),Z6618,(R u65 Z26 65)⟩,⟨Z979,Z4214,Z7525,Z979⟩,⟨Z1553,Z5098,Z1553,Z1553⟩,⟨(R u45 Z2333 45),Z5769,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),Z3572,Z6821,(R (R Z294 u66 66) u72 72)⟩,⟨Z1146,Z4451,Z7638,Z1146⟩,⟨(R u103 Z1809 103),Z5231,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2530 49),Z6050,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z506 u66 66),Z3763,Z7011,(R Z506 u66 66)⟩,⟨Z1304,(R Z4618 u102 102),Z7754,Z1304⟩,⟨(R u103 Z2008 103),(R Z5455 u102 102),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6240,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4083,Z7311,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1414,Z4972,Z1414,Z1414⟩,⟨Z2193,Z5602,Z2193,Z2193⟩,⟨Z2946,Z6458,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3331,Z6668,(R u1 Z91 1)⟩,⟨(R u20 Z999 20),Z4250,Z7552,(R u20 Z999 20)⟩,⟨(R u93 Z1591 93),Z5127,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2395 45),Z5843,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z347 u72 72),Z3632,(R Z6841 u108 108),(R Z347 u72 72)⟩,⟨Z1181,Z4498,(R Z7660 u108 108),Z1181⟩,⟨Z1832,Z5253,Z1832,Z1832⟩,⟨(R u49 Z2577 49),Z6082,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z539,Z3826,Z7089,Z539⟩,⟨Z1342,Z4676,Z7787,Z1342⟩,⟨Z2041,Z5495,Z2041,Z2041⟩,⟨(R u103 Z2830 103),Z6288,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z721 u80 80),Z4119,Z7347,(R Z721 u80 80)⟩,⟨(R u124 Z1449 124),Z4998,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2239 u108 108),Z5639,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3021 u60 60),Z6496,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3430,Z6740,(R u65 Z130 65)⟩,⟨(R u93 Z1070 93),Z4350,Z7580,(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5158 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u128 Z2469 128),Z5974,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R u8 Z369 8),Z3674,Z6872,(R u8 Z369 8)⟩,⟨(R u20 (R u8 Z1207 8) 20),Z4533,Z7692,(R u20 (R u8 Z1207 8) 20)⟩,⟨Z1857,(R Z5278 u102 102),Z1857,Z1857⟩,⟨(R u113 Z2617 113),Z6138,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z559,Z3868,(R Z7138 u108 108),Z559⟩,⟨Z1370,Z4909,Z7835,Z1370⟩,⟨Z2083,Z5528,Z2083,Z2083⟩,⟨(R Z2861 u64 64),Z6378,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4148,Z7386,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1485 93),(R Z5024 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2266 u60 60),Z5689,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3080 124),Z6536,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3512,Z6798,(R u1 Z195 1)⟩,⟨Z1122,Z4402,Z7608,Z1122⟩,⟨Z1752,Z5211,Z1752,Z1752⟩,⟨(R u113 Z2513 113),(R Z6004 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z475,Z3724,Z6974,Z475⟩,⟨Z1231,Z4572,Z7723,Z1231⟩,⟨Z1931,Z5425,Z1931,Z1931⟩,⟨Z2731,Z6186,Z2731,Z2731⟩⟩,⟨⟨(R u16 Z578 16),Z3958,(R Z7231 u108 108),(R u16 Z578 16)⟩,⟨Z1394,Z4931,Z1394,Z1394⟩,⟨Z2160,Z5567,Z2160,Z2160⟩,⟨(R u128 Z2880 128),Z6418,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4175,(R Z7505 u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1501 29),Z5061,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2316 109),(R Z5724 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z6574 u108 108),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u128 (R u124 Z3308 124) 128),(R Z6632 u108 108),(R u65 Z30 65)⟩,⟨(R Z985 u84 84),(R Z4220 u102 102),Z7534,(R Z985 u84 84)⟩,⟨(R u29 Z1557 29),(R Z5106 u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5782,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u102 102),Z3579,Z6825,(R (R (R Z299 u66 66) u72 72) u102 102)⟩,⟨Z1155,Z4456,Z7643,Z1155⟩,⟨Z1820,Z5237,Z1820,Z1820⟩,⟨(R u113 Z2550 113),Z6058,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z512,Z3773,Z7029,Z512⟩,⟨Z1316,Z4651,Z7766,Z1316⟩,⟨(R u103 Z2013 103),Z5460,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2796,Z6248,Z2796,Z2796⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4088 u102 102),Z7318,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1419,Z4978,Z1419,Z1419⟩,⟨Z2199,Z5610,Z2199,Z2199⟩,⟨(R Z2970 u60 60),(R Z6466 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3339,Z6682,(R u1 Z102 1)⟩,⟨(R u20 Z1003 20),Z4316,Z7558,(R u20 Z1003 20)⟩,⟨(R u93 Z1595 93),Z5134,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2411 109),Z5856,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u8 Z357 8),Z3639,Z6848,(R u8 Z357 8)⟩,⟨Z1193,Z4516,(R Z7667 u108 108),Z1193⟩,⟨Z1836,(R Z5259 u102 102),Z1836,Z1836⟩,⟨(R u49 Z2587 49),Z6092,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z544,Z3832,Z7096,Z544⟩,⟨Z1349,Z4691,(R Z7798 u108 108),Z1349⟩,⟨(R u8 Z2045 8),Z5505,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2835,Z6356,Z2835,Z2835⟩⟩,⟨⟨Z750,Z4124,(R Z7355 u108 108),Z750⟩,⟨(R u124 Z1458 124),Z5005,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2244,(R Z5654 u102 102),Z2244,Z2244⟩,⟨(R u124 Z3029 124),Z6504,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z3456,Z6753,(R u20 (R u8 Z158 8) 20)⟩,⟨(R u93 Z1083 93),Z4355,Z7584,(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5164 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2491 49),Z5982,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3689,Z6923,(R u16 (R u8 Z373 8) 16)⟩,⟨(R u8 Z1211 8),Z4538,Z7700,(R u8 Z1211 8)⟩,⟨(R Z1866 u108 108),(R Z5284 u102 102),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u20 Z2641 20),Z6148,(R u20 Z2641 20),(R u20 Z2641 20)⟩⟩,⟨⟨Z563,Z3876,(R Z7154 u108 108),Z563⟩,⟨Z1380,Z4915,Z1380,Z1380⟩,⟨(R u109 Z2116 109),Z5535,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2867,Z6386,Z2867,Z2867⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z4155 u102 102),Z7490,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1489 93),Z5037,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2298 45),Z5698,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3087 124),(R Z6542 u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3528,Z6803,(R u65 Z226 65)⟩,⟨Z1133,Z4407,(R Z7613 u108 108),Z1133⟩,⟨(R (R Z1763 u66 66) u102 102),Z5216,(R (R Z1763 u66 66) u102 102),(R (R Z1763 u66 66) u102 102)⟩,⟨(R u113 Z2517 113),Z6012,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z483,Z3730,Z6980,Z483⟩,⟨(R (R Z1250 u72 72) u84 84),Z4587,Z7735,(R (R Z1250 u72 72) u84 84)⟩,⟨Z1940,Z5432,Z1940,Z1940⟩,⟨(R u62 Z2745 62),Z6196,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u16 Z583 16),Z4054,(R Z7241 u108 108),(R u16 Z583 16)⟩,⟨Z1401,Z4952,Z1401,Z1401⟩,⟨Z2171,Z5576,Z2171,Z2171⟩,⟨(R u128 Z2884 128),Z6426,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z883,Z4188,Z7509,Z883⟩,⟨(R u29 Z1505 29),Z5066,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2320 109),Z5737,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3228,Z6582,Z3228,Z3228⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3235 u61 61) u64 64),(R Z6602 u108 108),(R u1 Z9 1)⟩,⟨(R (R Z930 u66 66) u84 84),Z4200,(R Z7515 u108 108),(R (R Z930 u66 66) u84 84)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5088,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2325 109),Z5746,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z247,Z3538,(R Z6811 u108 108),Z247⟩,⟨Z1138,Z4427,Z7623,Z1138⟩,⟨(R Z1791 u39 39),Z5223,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2522,Z6022,Z2522,Z2522⟩⟩,⟨⟨Z491,Z3739,Z6992,Z491⟩,⟨(R u29 Z1255 29),(R Z4600 u102 102),Z7742,(R u29 Z1255 29)⟩,⟨Z1947,Z5438,Z1947,Z1947⟩,⟨Z2757,Z6210,Z2757,Z2757⟩⟩,⟨⟨Z599,Z4070,Z7251,Z599⟩,⟨Z1407,Z4962,Z1407,Z1407⟩,⟨(R Z2183 u108 108),Z5591,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2921 113),Z6436,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3319,(R Z6644 u108 108),(R u1 Z40 1)⟩,⟨(R u20 Z992 20),Z4232,Z7541,(R u20 Z992 20)⟩,⟨(R u29 Z1568 29),Z5114,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2362 109),(R Z5803 u102 102),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z340,Z3596,(R Z6832 u108 108),Z340⟩,⟨Z1170,(R Z4479 u102 102),Z7649,Z1170⟩,⟨Z1825,Z5243,Z1825,Z1825⟩,⟨(R u113 Z2555 113),Z6068,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z530,Z3799,Z7082,Z530⟩,⟨Z1327,Z4658,Z7774,Z1327⟩,⟨(R u103 Z2024 103),(R Z5475 u102 102),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u103 Z2819 103),(R Z6268 u108 108),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u16 Z684 16),Z4102,Z7330,(R u16 Z684 16)⟩,⟨(R u20 Z1430 20),Z4987,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2213,(R Z5621 u102 102),Z2213,Z2213⟩,⟨(R u124 Z2988 124),Z6476,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3393,Z6718,(R u65 Z117 65)⟩,⟨(R u20 Z1008 20),(R Z4334 u102 102),Z7570,(R u20 Z1008 20)⟩,⟨Z1637,Z5142,Z1637,Z1637⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5956,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3647,Z6857,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1199,Z4526,Z7673,Z1199⟩,⟨Z1845,Z5267,Z1845,Z1845⟩,⟨(R u113 Z2604 113),Z6118,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z550,Z3852,Z7115,Z550⟩,⟨Z1356,Z4706,Z7810,Z1356⟩,⟨(R u8 Z2050 8),Z5516,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2846,Z6366,Z2846,Z2846⟩⟩,⟨⟨Z776,Z4138,Z7367,Z776⟩,⟨(R u29 Z1473 29),(R Z5012 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2253,Z5662,Z2253,Z2253⟩,⟨(R u124 Z3034 124),Z6514,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u84 84),Z3464,(R Z6772 u108 108),(R (R (R Z188 u66 66) u72 72) u84 84)⟩,⟨Z1108,Z4378,(R Z7590 u108 108),Z1108⟩,⟨Z1723,Z5182,Z1723,Z1723⟩,⟨(R u113 Z2506 113),Z5992,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3713,Z6951,(R u65 Z440 65)⟩,⟨Z1216,Z4552,Z7708,Z1216⟩,⟨(R u45 Z1880 45),Z5298,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u124 Z2665 124),Z6160,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u16 Z570 16),Z3881,Z7206,(R u16 Z570 16)⟩,⟨Z1385,Z4923,Z1385,Z1385⟩,⟨Z2150,Z5544,Z2150,Z2150⟩,⟨Z2873,Z6404,Z2873,Z2873⟩⟩,⟨⟨(R u16 Z796 16),Z4166,Z7495,(R u16 Z796 16)⟩,⟨(R u93 Z1494 93),Z5046,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2305 45),Z5712,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6552,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3263,Z6610,(R u1 Z18 1)⟩,⟨Z936,Z4210,Z7522,Z936⟩,⟨(R u93 Z1531 93),(R Z5093 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2330 45),(R Z5757 u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u8 Z262 8),Z3568,Z6818,(R u8 Z262 8)⟩,⟨Z1143,Z4447,Z7635,Z1143⟩,⟨Z1800,Z5228,Z1800,Z1800⟩,⟨(R u49 Z2526 49),Z6036,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z498,Z3760,(R Z7002 u108 108),Z498⟩,⟨(R u93 Z1287 93),(R Z4606 u102 102),(R Z7749 u108 108),(R u93 Z1287 93)⟩,⟨(R u103 Z2004 103),Z5449,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2782 u126 126),Z6220,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z615 u108 108),Z4078,Z7285,(R Z615 u108 108)⟩,⟨Z1411,Z4968,Z1411,Z1411⟩,⟨Z2187,Z5598,Z2187,Z2187⟩,⟨(R u113 Z2934 113),Z6452,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3326,Z6656,(R u1 Z45 1)⟩,⟨(R u20 Z996 20),Z4238,(R Z7546 u108 108),(R u20 Z996 20)⟩,⟨(R u93 Z1582 93),Z5122,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2385 45),(R Z5813 u102 102),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u103 Z344 103),Z3617,Z6837,(R u103 Z344 103)⟩,⟨Z1175,Z4494,Z7655,Z1175⟩,⟨Z1829,(R Z5249 u102 102),Z1829,Z1829⟩,⟨Z2574,(R Z6076 u108 108),Z2574,Z2574⟩⟩,⟨⟨Z535,Z3818,Z7086,Z535⟩,⟨Z1332,Z4672,Z7782,Z1332⟩,⟨(R u103 Z2028 103),Z5490,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u103 Z2823 103),Z6276,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z718 u80 80),Z4107,Z7341,(R Z718 u80 80)⟩,⟨(R u124 Z1443 124),(R Z4993 u102 102),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2236 u108 108),Z5634,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3012,Z6486,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3417,Z6726,(R u65 Z127 65)⟩,⟨(R u29 Z1044 29),Z4347,Z7575,(R u29 Z1044 29)⟩,⟨(R u128 Z1647 128),Z5151,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u16 Z2442 16),Z5964,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R u8 Z366 8),Z3668,(R Z6865 u108 108),(R u8 Z366 8)⟩,⟨(R u8 Z1204 8),Z4530,Z7680,(R u8 Z1204 8)⟩,⟨Z1851,Z5272,Z1851,Z1851⟩,⟨(R u113 Z2614 113),Z6126,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z556,Z3857,(R Z7130 u108 108),Z556⟩,⟨Z1360,Z4720,(R Z7823 u108 108),Z1360⟩,⟨(R u103 Z2064 103),Z5525,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2853,Z6372,Z2853,Z2853⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4145,(R Z7378 u108 108),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u29 Z1478 29),Z5020,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R Z2263 u60 60),(R Z5676 u102 102),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3044,Z6524,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z3498,Z6794,(R (R Z192 u72 72) u84 84)⟩,⟨Z1118,(R Z4387 u102 102),Z7599,Z1118⟩,⟨Z1734,Z5208,Z1734,Z1734⟩,⟨(R u113 Z2510 113),Z6000,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z455,Z3719,Z6960,Z455⟩,⟨(R u20 (R u8 Z1220 8) 20),Z4566,(R Z7716 u108 108),(R u20 (R u8 Z1220 8) 20)⟩,⟨Z1925,Z5306,Z1925,Z1925⟩,⟨(R u49 Z2693 49),Z6182,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z575,Z3885,Z7228,Z575⟩,⟨Z1390,Z4927,Z1390,Z1390⟩,⟨Z2157,(R Z5553 u102 102),Z2157,Z2157⟩,⟨(R u128 Z2877 128),Z6412,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4171,Z7502,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1498 93),Z5058,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2313 109),(R Z5719 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u62 Z3176 62),Z6569,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3299 128),Z6620,(R u65 Z27 65)⟩,⟨Z980,Z4215,Z7531,Z980⟩,⟨(R u29 Z1554 29),Z5101,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2334 45),Z5770,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),Z3575,(R Z6822 u108 108),(R (R (R Z295 u66 66) u72 72) u102 102)⟩,⟨Z1147,Z4452,Z7639,Z1147⟩,⟨Z1815,Z5234,Z1815,Z1815⟩,⟨(R u49 Z2531 49),Z6052,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z507 u66 66),Z3765,(R Z7017 u108 108),(R Z507 u66 66)⟩,⟨Z1307,(R Z4619 u102 102),Z7756,Z1307⟩,⟨(R u103 Z2009 103),Z5457,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z2786 u102 102) u126 126),Z6242,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4084,Z7312,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u20 Z1415 20),Z4973,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2196,Z5603,Z2196,Z2196⟩,⟨(R u62 Z2952 62),Z6460,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3333,Z6676,(R u1 Z92 1)⟩,⟨(R u20 Z1000 20),Z4251,Z7553,(R u20 Z1000 20)⟩,⟨(R u93 Z1592 93),Z5128,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2398 45),Z5846,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u8 Z354 8),Z3633,Z6842,(R u8 Z354 8)⟩,⟨Z1182,Z4500,Z7661,Z1182⟩,⟨Z1833,Z5254,Z1833,Z1833⟩,⟨(R u49 Z2578 49),Z6084,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z541,Z3827,Z7090,Z541⟩,⟨Z1344,Z4678,Z7789,Z1344⟩,⟨Z2042,Z5498,Z2042,Z2042⟩,⟨Z2831,Z6350,Z2831,Z2831⟩⟩,⟨⟨Z722,Z4120,Z7348,Z722⟩,⟨Z1451,Z5001,Z1451,Z1451⟩,⟨(R Z2240 u108 108),Z5643,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3023 u60 60),Z6498,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨Z139,Z3452,(R Z6741 u108 108),Z139⟩,⟨(R u93 Z1076 93),Z4351,(R Z7581 u108 108),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5159 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u128 Z2475 128),Z5976,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3675,Z6876,(R u16 (R u8 Z370 8) 16)⟩,⟨(R u20 Z1208 20),Z4534,Z7697,(R u20 Z1208 20)⟩,⟨Z1860,(R Z5279 u102 102),Z1860,Z1860⟩,⟨Z2626,Z6140,Z2626,Z2626⟩⟩,⟨⟨Z560,Z3873,Z7139,Z560⟩,⟨Z1374,Z4910,Z7844,Z1374⟩,⟨(R u45 Z2084 45),Z5531,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2864 u64 64),Z6380,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4150,Z7390,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1486 93),(R Z5025 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2267 u60 60),Z5692,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3082 124),Z6538,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3515,(R Z6799 u108 108),(R u1 Z206 1)⟩,⟨Z1124,Z4403,Z7609,Z1124⟩,⟨(R (R Z1760 u66 66) u102 102),Z5212,(R (R Z1760 u66 66) u102 102),(R (R Z1760 u66 66) u102 102)⟩,⟨(R u113 Z2514 113),Z6006,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z478,Z3725,(R Z6975 u108 108),Z478⟩,⟨Z1236,Z4573,Z7725,Z1236⟩,⟨Z1934,Z5426,Z1934,Z1934⟩,⟨Z2734,Z6188,Z2734,Z2734⟩⟩,⟨⟨Z580,Z4050,Z7232,Z580⟩,⟨Z1395,Z4932,Z1395,Z1395⟩,⟨Z2161,Z5571,Z2161,Z2161⟩,⟨(R u128 Z2881 128),Z6420,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4176,Z7506,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1502 29),Z5062,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2317 109),Z5732,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z6576 u108 108),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 (R u124 Z3309 124) 128),(R Z6633 u108 108),(R u65 Z31 65)⟩,⟨(R Z986 u84 84),Z4226,Z7536,(R Z986 u84 84)⟩,⟨(R u29 Z1564 29),Z5108,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2338 45),(R Z5797 u102 102),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z300,Z3585,Z6826,Z300⟩,⟨Z1158,Z4467,Z7644,Z1158⟩,⟨Z1821,(R Z5238 u102 102),Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z6060,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z518,Z3793,Z7039,Z518⟩,⟨Z1317,Z4652,(R Z7769 u108 108),Z1317⟩,⟨(R u103 Z2015 103),Z5463,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2802,Z6252,Z2802,Z2802⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4094,Z7321,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u20 Z1421 20),Z4979,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2209,Z5612,Z2209,Z2209⟩,⟨(R u124 Z2975 124),(R Z6468 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3382,Z6684,(R u1 Z103 1)⟩,⟨(R u20 Z1004 20),Z4318,Z7559,(R u20 Z1004 20)⟩,⟨Z1604,Z5137,Z1604,Z1604⟩,⟨(R u109 Z2412 109),Z5865,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3641,(R Z6849 u108 108),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1195,(R Z4517 u102 102),(R Z7668 u108 108),Z1195⟩,⟨Z1837,Z5261,Z1837,Z1837⟩,⟨(R u49 Z2589 49),Z6096,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z545,Z3843,Z7107,Z545⟩,⟨Z1350,Z4692,(R Z7800 u108 108),Z1350⟩,⟨(R u8 Z2046 8),Z5509,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2840,Z6358,Z2840,Z2840⟩⟩,⟨⟨(R Z771 u80 80),Z4130,Z7356,(R Z771 u80 80)⟩,⟨(R Z1460 u84 84),Z5006,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2246,Z5656,Z2246,Z2246⟩,⟨(R u124 Z3030 124),(R Z6506 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3458,(R Z6757 u108 108),(R u8 Z159 8)⟩,⟨Z1091,Z4356,Z7585,Z1091⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5173,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2492 49),Z5984,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u8 Z376 8),Z3691,(R Z6925 u108 108),(R u8 Z376 8)⟩,⟨(R u20 Z1212 20),Z4539,Z7702,(R u20 Z1212 20)⟩,⟨(R Z1868 u108 108),Z5292,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u20 Z2647 20),Z6150,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z564,Z3877,Z7158,Z564⟩,⟨Z1381,Z4916,Z1381,Z1381⟩,⟨(R u109 Z2121 109),Z5536,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 Z2868 128),Z6388,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R Z4156 u102 102),Z7491,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1490 93),Z5038,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z5701,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6544 u108 108),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3530,Z6806,(R u65 Z227 65)⟩,⟨Z1134,Z4408,(R Z7616 u108 108),Z1134⟩,⟨Z1765,Z5217,Z1765,Z1765⟩,⟨(R u113 Z2518 113),Z6014,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z485,Z3733,Z6982,Z485⟩,⟨(R Z1251 u72 72),Z4588,Z7736,(R Z1251 u72 72)⟩,⟨Z1941,Z5433,Z1941,Z1941⟩,⟨(R u62 Z2748 62),Z6200,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u16 Z584 16),Z4055,Z7243,(R u16 Z584 16)⟩,⟨Z1402,Z4955,Z1402,Z1402⟩,⟨Z2172,Z5577,Z2172,Z2172⟩,⟨Z2885,Z6428,Z2885,Z2885⟩⟩,⟨⟨(R u20 Z894 20),Z4194,Z7510,(R u20 Z894 20)⟩,⟨(R u29 Z1506 29),Z5067,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2321 109),Z5738,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3229,Z6584,Z3229,Z3229⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38656 ok38656)
