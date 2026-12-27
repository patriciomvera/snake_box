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
private def s37020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 9002758795676143108132) (lf 57349)) (node (lf 7046750217) (lf 1008918479804039244) (lf 7046750217) (lf 7046750217)) (node (lf 12027736550504384708614) (lf 7527172407557188288576) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564517) (lf 1130538759688732742) (lf 7852564517) (lf 7852564517))) (node (node (lf 11208417415) (lf 3293521) (lf 1044926379995037734) (lf 11208417415)) (node (lf 97318524510351) (lf 8265105198911463276568) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886871749) (lf 1130531058946473992) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 6125057697579801018376) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1204243) (lf 3506557) (lf 1044943972181147718) (lf 1204243)) (node (lf 65424633159703) (lf 117659421818926) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775720983) (lf 137998642053140) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153054011731804336) (lf 747674509326467084) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 5972893719) (lf 16107462768) (lf 5972893719) (lf 5972893719)) (node (lf 499741) (lf 7822338316140471222316) (lf 499741) (lf 499741)) (node (lf 6241755165) (lf 1130531060959739942) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099734106334) (lf 747678907909849108) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335431) (lf 3506477) (lf 8560172045895129923620) (lf 1335431)) (node (lf 11745452171) (lf 1080987068958376032) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745223) (lf 8855446067257749012544) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 138004547862616) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 3473755) (lf 8560172052492199690288) (lf 1006739467)) (node (lf 3288719405) (lf 139648446742556) (lf 3288719405) (lf 3288719405)) (node (lf 16040648847) (lf 1130494775330652172) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735783) (lf 8560036922513145774088) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 83418980840614172431630340) (lf 810737553325326360) (lf 1099008059235991632) (lf 83418980840614172431630340)) (node (lf 105015642742935) (lf 116560447045686) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553853078) (lf 891797948437413910) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443662517) (lf 9076861010750892507148) (lf 16443662517) (lf 16443662517))) (node (node (lf 1946329101) (lf 1080971124496269356) (lf 1946329101) (lf 1946329101)) (node (lf 12953575599) (lf 7896071250339426730030) (lf 12953575599) (lf 12953575599)) (node (lf 1827031) (lf 96767425773616) (lf 1827031) (lf 1827031)) (node (lf 17249067249) (lf 6493992586751244533782) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 1107975676206120996) (lf 2483200005)) (node (lf 97318390292621) (lf 100065759117336) (lf 97318390292621) (lf 97318390292621)) (node (lf 110514274869385) (lf 9371900864724097204300) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 1071986461069115419) (lf 15503777959) (lf 15503777959))) (node (node (lf 11610988677) (lf 3309929) (lf 1153018270220746800) (lf 11610988677)) (node (lf 12953460909) (lf 7527136358968959959068) (lf 12953460909) (lf 12953460909)) (node (lf 12396716473473078755400) (lf 1130534357749841932) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946225) (lf 882780299661443080) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6641530511650192507012) (lf 954852741669879836) (lf 8781713156148537688168) (lf 6641530511650192507012)) (node (lf 516147) (lf 131954818023496) (lf 516147) (lf 516147)) (node (lf 12691792317210304249880) (lf 1130500274499485732) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577781975) (lf 9076536752677232869390) (lf 16577781975) (lf 16577781975))) (node (node (lf 319523) (lf 1008905279020490804) (lf 319523) (lf 319523)) (node (lf 565315) (lf 8855446057362144362542) (lf 565315) (lf 565315)) (node (lf 17181712604) (lf 1153018272033013808) (lf 17181712604) (lf 17181712604)) (node (lf 3285391) (lf 8707610882799672016918) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 3211591) (lf 792724799251415078) (lf 1543577607)) (node (lf 8707655931444491223180) (lf 7084360455804573614104) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921925) (lf 738675560167014408) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943819) (lf 5534689829625983565832) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171595) (lf 3309941) (lf 1062957271447371844) (lf 1171595)) (node (lf 64324987297813) (lf 98967589650476) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 137998239465486) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 111225898279995991998988336) (lf 9076861008551869251592) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 100615582834823) (lf 13087801408) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466523) (lf 139654083887216) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 1107975678689460260) (lf 1826971) (lf 1826971)) (node (lf 8658002029) (lf 675621313334919188) (lf 8658002029) (lf 8658002029))) (node (node (lf 1368103) (lf 954868679756505152) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 9371954894725486215220) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 1098986071620747332) (lf 1892515) (lf 1892515)) (node (lf 3260685) (lf 1062931982679998486) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286727) (lf 3277089) (lf 7305703376888051138596) (lf 286727)) (node (lf 7046832137) (lf 963886881576763476) (lf 7046832137) (lf 7046832137)) (node (lf 127008023060679) (lf 9371846814931498893376) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 138004279394384) (lf 15638241477) (lf 15638241477))) (node (node (lf 1122313) (lf 3424597) (lf 1044926379995103270) (lf 1122313)) (node (lf 131404458762415) (lf 9372026936926361485336) (lf 131404458762415) (lf 131404458762415)) (node (lf 130305886822541) (lf 1098963530357309448) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218401956012) (lf 738665111048454152) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 14161191059) (lf 3408255) (lf 9445777909713082318918) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 100067638165556) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 65426780905495) (lf 1130531059751780372) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 792710506137124876) (lf 16443662547) (lf 16443662547))) (node (node (lf 48929945329673) (lf 810742501865848876) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058221) (lf 8265096202707324796972) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 1130534359494672422) (lf 15101304989) (lf 15101304989)) (node (lf 9408965512754617893054) (lf 8560081965106489327636) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597579) (lf 3375413) (lf 9445615761434799013924) (lf 1597579)) (node (lf 26941055082509) (lf 6346382606463792283672) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874309) (lf 8265060189303468556360) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798663) (lf 138005084799064) (lf 7986798663) (lf 7986798663))) (node (node (lf 7453250302387237781643) (lf 3408225) (lf 8707755012281399296048) (lf 7453250302387237781643)) (node (lf 7583703087) (lf 8264916049926136627228) (lf 7583703087) (lf 7583703087)) (node (lf 130856783528078) (lf 1130511268005314572) (lf 130856783528078) (lf 130856783528078)) (node (lf 140203907735727) (lf 7231916385199915925512) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108257235091) (lf 954870333587488792) (lf 1062977062656868440) (lf 117108257235091)) (node (lf 12282405017) (lf 139650191573046) (lf 12282405017) (lf 12282405017)) (node (lf 48934106603545) (lf 1044920335768289302) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023543) (lf 6124994650483552600078) (lf 2023543) (lf 2023543))) (node (node (lf 990878240020267148) (lf 864786796906020910) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325167) (lf 7527172397661583638574) (lf 17114325167) (lf 17114325167)) (node (lf 6510338137) (lf 138000521166896) (lf 6510338137) (lf 6510338137)) (node (lf 141304358904001) (lf 738672808166719510) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 1071946878650351652) (lf 10000343173)) (node (lf 103915728511141) (lf 116558433779736) (lf 103915728511141) (lf 103915728511141)) (node (lf 110514207752328) (lf 8855401042256591503444) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175145191) (lf 1130537662727225452) (lf 16175145191) (lf 16175145191))) (node (node (lf 13758734477) (lf 3309933) (lf 9445777897618454413360) (lf 13758734477)) (node (lf 1080969475564880044) (lf 9371810766343270563868) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295916691) (lf 698139315632504846) (lf 14295916691) (lf 14295916691)) (node (lf 70926084202577) (lf 891787498916200456) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 7822230220957683957892) (lf 1080953531236483100) (lf 9076870070726705397868) (lf 7822230220957683957892)) (node (lf 417819) (lf 123158993305676) (lf 417819) (lf 417819)) (node (lf 778323) (lf 1130512369127571492) (lf 778323) (lf 778323)) (node (lf 2023669) (lf 792711605111881742) (lf 2023669) (lf 2023669))) (node (node (lf 1368227) (lf 1144013269854871604) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 7896071253637961613364) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 107757508788251) (lf 876647) (lf 876647)) (node (lf 3449251) (lf 792716003158392854) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617368583) (lf 3342663) (lf 9002803832771928522790) (lf 2617368583)) (node (lf 1433647) (lf 8264961083723387158552) (lf 1433647) (lf 1433647)) (node (lf 59928551710733) (lf 792718755695558664) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742797) (lf 666607517010395144) (lf 7315742797) (lf 7315742797))) (node (node (lf 11745222795) (lf 3252619) (lf 1071964470836396100) (lf 11745222795)) (node (lf 11363716799950764670996) (lf 112161729380396) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 134704470319301) (lf 1130533258372415502) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419363565) (lf 6051171644292049518604) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 118209782145159) (lf 13423370312) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056347) (lf 7084360466799689891884) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 792724797103849499) (lf 2056395) (lf 2056395)) (node (lf 1711438234393477180) (lf 7231862348601457147924) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 100617059360903) (lf 1144019869408149568) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377247941) (lf 7896071254737473241142) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 1153029265336860699) (lf 1990851) (lf 1990851)) (node (lf 3244303) (lf 8707908120375079010326) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 8707655926492527198244) (lf 77978150488493595035746308)) (node (lf 1333122667527831560) (lf 1080980469741125716) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1646665) (lf 9371864829330008408128) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 134150821412944) (lf 15906676901) (lf 15906676901))) (node (node (lf 13490004103) (lf 3178841) (lf 9445777892120896274470) (lf 13490004103)) (node (lf 131403384938639) (lf 100066027552796) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062962225558880396) (lf 1153006725885853704) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856929839) (lf 8781388844198808289288) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1220629) (lf 3539327) (lf 127550328864848) (lf 1220629)) (node (lf 16577388723) (lf 116560312827956) (lf 16577388723) (lf 16577388723)) (node (lf 135804116164807) (lf 1107970730417373204) (lf 135804116164807) (lf 135804116164807)) (node (lf 9224480056519836713138) (lf 8707754992490189996044) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893321) (lf 864785690951942188) (lf 10268893321) (lf 10268893321)) (node (lf 1564735) (lf 7084360467899201519662) (lf 1564735) (lf 1564735)) (node (lf 1008927826794610844) (lf 1130538757541249062) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 8658083905) (lf 81369766690836) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 1089541) (lf 3506485) (lf 8707755005684329529380) (lf 1089541)) (node (lf 59927477723149) (lf 7379400274593406222360) (lf 59927477723149) (lf 59927477723149)) (node (lf 57729259970569) (lf 8265096218100487585864) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 1071984265065775208) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887797112474035109892) (lf 3539297) (lf 1044931877553176624) (lf 9887797112474035109892)) (node (lf 62126769446957) (lf 8264925057125391384604) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 137998105182220) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943791) (lf 8560081958509419560968) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339658901) (lf 10940022812) (lf 1071986461069115480) (lf 99516339658901)) (node (lf 1499289) (lf 117660629778496) (lf 1499289) (lf 1499289)) (node (lf 53332287332425) (lf 1098963531296833558) (lf 53332287332425) (lf 53332287332425)) (node (lf 13798700558169410289718) (lf 6493992582353198022670) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 4362313753) (lf 1144009973803499566) (lf 4362313753) (lf 4362313753)) (node (lf 11806492703664705601584) (lf 7822338317239982850094) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 8657838169) (lf 1130533260654116912) (lf 8657838169) (lf 8657838169)) (node (lf 17248821441) (lf 9002749780780306956310) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 8781695104366632828964) (lf 11074117765)) (node (lf 130304812916909) (lf 139648178307096) (lf 130304812916909) (lf 130304812916909)) (node (lf 127556839309448) (lf 9372026976508780085344) (lf 127556839309448) (lf 127556839309448)) (node (lf 15638241481) (lf 1153059509154873452) (lf 15638241481) (lf 15638241481))) (node (node (lf 7527046286980775231620) (lf 3285391) (lf 9445804919216218685488) (lf 7527046286980775231620)) (node (lf 16308936883) (lf 8265060165114212745244) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 1130494775464869902) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722695729) (lf 1044909887320621064) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 47832447000599) (lf 11678277678) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548459) (lf 123159530176596) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 1044925280483049499) (lf 1827037) (lf 1827037)) (node (lf 17248985321) (lf 8560172033800502018062) (lf 17248985321) (lf 17248985321))) (node (node (lf 3557138469) (lf 963877534855512118) (lf 3557138469) (lf 3557138469)) (node (lf 1613893) (lf 7822338320538517733428) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 107762542116932) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 8781442895090918227990) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4765048839) (lf 3440973) (lf 882796791798988838) (lf 4765048839)) (node (lf 61026184060967) (lf 8265006119719660945432) (lf 61026184060967) (lf 61026184060967)) (node (lf 59929625468997) (lf 891797947497889800) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315497005) (lf 9445399573259522048008) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879440521) (lf 3449251) (lf 9445777908613570691140) (lf 11879440521)) (node (lf 12685058213) (lf 131952938975276) (lf 12685058213) (lf 12685058213)) (node (lf 134704470204565) (lf 747682760227078164) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363505) (lf 6493992581253686394892) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7896026202252887867526) (lf 14228414548) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575917) (lf 7527136367765052981292) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 1130511269750145062) (lf 6510321749) (lf 6510321749)) (node (lf 69826975227999) (lf 8560027921910960783380) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1035923583015338118) (lf 954873077803057219) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412634141899923931268) (lf 7896107283534492270646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 108862053744710) (lf 7315726437) (lf 7315726437)) (node (lf 3195157) (lf 9445795897723312766998) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3522857) (lf 9445525689442251440164) (lf 1335429)) (node (lf 7181017131) (lf 1008923977362178134) (lf 7181017131) (lf 7181017131)) (node (lf 40136939708425) (lf 9371900858127027437632) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 127553751547992) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110511187370117) (lf 3342681) (lf 9445831935316424818726) (lf 110511187370117)) (node (lf 8781505959783715651726) (lf 116558702215196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040681671) (lf 698140415009931276) (lf 16040681671) (lf 16040681671)) (node (lf 13503584176538450182190) (lf 6494001586253917896712) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 29138736029701) (lf 10201096216) (lf 1062977062656868432) (lf 29138736029701)) (node (lf 12282290327) (lf 139650057355316) (lf 12282290327) (lf 12282290327)) (node (lf 1108007568553951430) (lf 747682760361295894) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7852564533) (lf 1044912086343942156) (lf 7852564533) (lf 7852564533))) (node (node (lf 1286299) (lf 963864889196724268) (lf 1286299) (lf 1286299)) (node (lf 4228309039) (lf 8264961095818015064110) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 882802294390292528) (lf 8523604055) (lf 8523604055)) (node (lf 8657969249) (lf 1153002877057957908) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 1044925280483409956) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 9371648634557661675544) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333745161) (lf 8855446071655795523656) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 1108013062084804712) (lf 16040911047) (lf 16040911047))) (node (node (lf 11610988683) (lf 3178857) (lf 1044931877553242160) (lf 11610988683)) (node (lf 132503030849709) (lf 8264952078723155656732) (lf 132503030849709) (lf 132503030849709)) (node (lf 1513262256791060552) (lf 1130531059214909452) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 9372026984762366017710) (lf 9076590792574226530312) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117110136316053) (lf 783715955829489692) (lf 1099009158747635800) (lf 117110136316053)) (node (lf 105565331554456) (lf 112163608428616) (lf 105565331554456) (lf 105565331554456)) (node (lf 12691792317210438565960) (lf 747687708499165220) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577880247) (lf 738668410120208398) (lf 16577880247) (lf 16577880247))) (node (node (lf 158336117080088) (lf 954862087988478004) (lf 158336117080088) (lf 158336117080088)) (node (lf 12953559217) (lf 8265096203806836424750) (lf 12953559217) (lf 12953559217)) (node (lf 15101313244) (lf 1130537658700693552) (lf 15101313244) (lf 15101313244)) (node (lf 3195139) (lf 7305658333195195957270) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 9003074047650059616292) (lf 13221798021)) (node (lf 130303739076749) (lf 8264916047727113371672) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 698136016694919176) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 1153059509825962102) (lf 7449976939) (lf 7449976939))) (node (node (lf 1215997189164187654) (lf 3457393) (lf 891820484265033796) (lf 1215997189164187654)) (node (lf 8929043885775664726162) (lf 8855401011470265925660) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 1130511268139532302) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926084153393) (lf 1071931485487562760) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10256777044238889312262) (lf 12214362166) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1564843) (lf 131955757547606) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 1130533259848810532) (lf 1810587) (lf 1810587)) (node (lf 140753999134952) (lf 1071934784022446094) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1026919682631049378) (lf 900825489529700416) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926090784102505085681668) (lf 8855392017465150701620) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876131) (lf 1062957274601717828) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 8560172038198548529174) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3178833) (lf 891803991053746214) (lf 13355786375)) (node (lf 91277957880799342247591950) (lf 7822338305145354944536) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344827885064449117683724) (lf 74772696489992) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307900154029) (lf 7305586267904576503816) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96766553849992) (lf 3391869) (lf 9445804930211334963268) (lf 96766553849992)) (node (lf 16443154581) (lf 105564793733166) (lf 16443154581) (lf 16443154581)) (node (lf 1098995421161226388) (lf 882786895388696596) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419314353) (lf 738667310608580620) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1677910037) (lf 14362894422) (lf 1677910037) (lf 1677910037)) (node (lf 4094074909) (lf 9371810775139363586092) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 137999850012710) (lf 6241820749) (lf 6241820749)) (node (lf 14093889002892771967038) (lf 9445471637450629873684) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 2617548809) (lf 1080973874818842696) (lf 2617548809) (lf 2617548809)) (node (lf 12027736550504451858498) (lf 8265105215404137693238) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852630117) (lf 1062958374113345606) (lf 7852630117) (lf 7852630117)) (node (lf 3277079) (lf 747687703466000420) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 9076545771971115532324) (lf 90117)) (node (lf 3288637449) (lf 1080976071694614604) (lf 3288637449) (lf 3288637449)) (node (lf 14430052551) (lf 7822320312737077985344) (lf 14430052551) (lf 14430052551)) (node (lf 6778560549) (lf 1153059506604736582) (lf 6778560549) (lf 6778560549))) (node (node (lf 13355901063) (lf 3342673) (lf 1062940778772955174) (lf 13355901063)) (node (lf 105015240155303) (lf 8855401009271242670104) (lf 105015240155303) (lf 105015240155303)) (node (lf 112713566560397) (lf 1062934733338279944) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218402152652) (lf 6493992579054663139336) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1543675923) (lf 3539325) (lf 1071965570348023878) (lf 1543675923)) (node (lf 11437260579116744491030) (lf 123156980039726) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 65426915254343) (lf 85222083985428) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153054011597586608) (lf 9445480640251838119948) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 48929945346057) (lf 16107044931) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559221) (lf 8265060173910305767468) (lf 12953559221) (lf 12953559221)) (node (lf 761885) (lf 1062940781927301158) (lf 761885) (lf 761885)) (node (lf 9445881521099734106302) (lf 9002758786880050085908) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597575) (lf 3522861) (lf 8707745998485074772004) (lf 1597575)) (node (lf 15772016811) (lf 1144037461594194016) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964745) (lf 9371954901322555981888) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 130852286480472) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3490139) (lf 9445615768031868780592) (lf 9597722763)) (node (lf 35737416622125) (lf 6420241642551826022428) (lf 35737416622125) (lf 35737416622125)) (node (lf 130856783528134) (lf 792718755963994124) (lf 130856783528134) (lf 130856783528134)) (node (lf 16175194343) (lf 8707610875103090622472) (lf 16175194343) (lf 16175194343))) (node (node (lf 83418980840616371656237060) (lf 918817891968114712) (lf 1108015258624950352) (lf 83418980840616371656237060)) (node (lf 135801968320663) (lf 117659958689846) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 85222218137622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547861) (lf 9445795892225754628108) (lf 16443547861) (lf 16443547861))) (node (node (lf 85837127663780156267462668) (lf 1144008871808360492) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114341567) (lf 8265006131814288850990) (lf 17114341567) (lf 17114341567)) (node (lf 17114587351) (lf 138000521101360) (lf 17114587351) (lf 17114587351)) (node (lf 17249067233) (lf 7231862349700968775702) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 1153011673150914596) (lf 4630683653)) (node (lf 130304007577771) (lf 105563317338136) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147913) (lf 8855401037858544992332) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 1071986464089030764) (lf 1908841) (lf 1908841))) (node (node (lf 13758472325) (lf 3342697) (lf 8707908134668730171440) (lf 13758472325)) (node (lf 132504104607917) (lf 7822284264148849655836) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167571) (lf 1098963530625744908) (lf 5839167571) (lf 5839167571)) (node (lf 70926084202601) (lf 8560172030501967134728) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 7822122132367603810436) (lf 954870333855924252) (lf 9076861061328427384936) (lf 7822122132367603810436)) (node (lf 516139) (lf 139651399532616) (lf 516139) (lf 516139)) (node (lf 778333) (lf 882795697320525860) (lf 778333) (lf 778333)) (node (lf 16577781943) (lf 9445471634152094990350) (lf 16577781943) (lf 16577781943))) (node (node (lf 352291) (lf 1080962877555081268) (lf 352291) (lf 352291)) (node (lf 581699) (lf 9371954891426951331886) (lf 581699) (lf 581699)) (node (lf 843877) (lf 1153059505128341552) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 8781397859094644441110) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 792724799788285990) (lf 2617319431)) (node (lf 8707709976289488486540) (lf 8264952076524132401176) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921869) (lf 1130493675550572552) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943787) (lf 6051198663690790535176) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222791) (lf 3342709) (lf 1153029265336959044) (lf 11745222791)) (node (lf 11363464594523139899412) (lf 100067101294636) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 102762974726248130400632852) (lf 1044920335231418382) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111225898279995991730552880) (lf 9445795890026731372552) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 118207768879239) (lf 13422362659) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056371) (lf 7379481350381815316524) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 1153011673150554139) (lf 1728715) (lf 1728715)) (node (lf 7852630077) (lf 675621313871790100) (lf 7852630077) (lf 7852630077))) (node (node (lf 3691372583) (lf 963875879145463872) (lf 3691372583) (lf 3691372583)) (node (lf 125907840344261) (lf 7379562420672666271798) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 1130537660042870852) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 1098960780235833366) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3309861) (lf 792723699739787300) (lf 155659)) (node (lf 1333091880531165192) (lf 1008922875703066708) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 15503909063) (lf 7822338327135587500096) (lf 15503909063) (lf 15503909063)) (node (lf 15638241445) (lf 129752774836304) (lf 15638241445) (lf 15638241445))) (node (node (lf 4899151881) (lf 3359063) (lf 1071947978161979430) (lf 4899151881)) (node (lf 131403519221903) (lf 94568469331996) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306960629901) (lf 1130537656016338952) (lf 130306960629901) (lf 130306960629901)) (node (lf 1067481769849749676) (lf 738665111585325064) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013723795) (lf 3441023) (lf 9076861042636729712710) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 105565196386356) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103367511432038939215151174) (lf 1062934734143586324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880275) (lf 882782498684698636) (lf 16577880275) (lf 16577880275))) (node (node (lf 5972893705) (lf 810742495423397932) (lf 5972893705) (lf 5972893705)) (node (lf 12685058205) (lf 8265105209906579554348) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 1098969578946330662) (lf 14832804045) (lf 14832804045)) (node (lf 2105473) (lf 9076590799171296296980) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335443) (lf 3391797) (lf 891802891542118436) (lf 1335443)) (node (lf 59926672416805) (lf 6420169582758764707864) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120437257) (lf 8855355999663247949896) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 140754333728856) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155085) (lf 3473761) (lf 9076689893756261417008) (lf 1155085)) (node (lf 62126769446959) (lf 8855211860285916020764) (lf 62126769446959) (lf 62126769446959)) (node (lf 130856783495310) (lf 891789696731144204) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175194287) (lf 7305703361494888349704) (lf 16175194287) (lf 16175194287))) (node (node (lf 99516339626131) (lf 1008895936929988632) (lf 1071984262045827160) (lf 99516339626131)) (node (lf 1499317) (lf 109964048269376) (lf 1499317) (lf 1499317)) (node (lf 53332287348809) (lf 1062934734277804054) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975031351) (lf 6493929531958414721038) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 990895282651873428) (lf 954870335063883822) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1144019871287656622) (lf 7822320302841473335342) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6510338129) (lf 1044931880975925296) (lf 6510338129) (lf 6510338129)) (node (lf 141304358772929) (lf 8560027923010472411158) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11074084997) (lf 3473729) (lf 1107975676206186532) (lf 11074084997)) (node (lf 97318390243469) (lf 117657945423896) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044945627757707400) (lf 8855446078252865290324) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404873) (lf 1108015261108060268) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95118293049477) (lf 3342701) (lf 8781713125362212110384) (lf 95118293049477)) (node (lf 3691421747) (lf 7896107269240841109532) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 698140415144149006) (lf 16309215443) (lf 16309215443)) (node (lf 62129856716849) (lf 8560181037701221892104) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822230220957885309060) (lf 1144003926019784732) (lf 9076897092324469669996) (lf 7822230220957885309060)) (node (lf 11584834534455200006170) (lf 131955086458956) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778315) (lf 90170356006948) (lf 778315) (lf 778315)) (node (lf 17249001705) (lf 792711605648752654) (lf 17249001705) (lf 17249001705))) (node (node (lf 1400995) (lf 864791194952532022) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 8265006135112823734324) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 107762542051396) (lf 942183) (lf 942183)) (node (lf 3482023) (lf 792716003695263766) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764852231) (lf 3539273) (lf 9076590809066900946982) (lf 4764852231)) (node (lf 26941189349415) (lf 7379562404179991855128) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162629) (lf 1130500272620437512) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194637) (lf 666607517547266056) (lf 7584194637) (lf 7584194637))) (node (node (lf 11745222791) (lf 3277175) (lf 8707908145663846449220) (lf 11745222791)) (node (lf 12148170917) (lf 116559775957036) (lf 12148170917) (lf 12148170917)) (node (lf 117112149942421) (lf 1098963530759962638) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192107185) (lf 6051198665889813790732) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 819738705199775878) (lf 13691543628) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9224227824150015983770) (lf 7896017206044386557996) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 792724804284579878) (lf 1663131) (lf 1663131)) (node (lf 1711431637323710524) (lf 7305649324896429572116) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 127005875364007) (lf 1144019866924638272) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289221) (lf 8265006136212335362102) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 1153059506470518852) (lf 1990819) (lf 1990819)) (node (lf 3260687) (lf 9076843001849941131286) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 8781442902787499622436) (lf 1106053)) (node (lf 1400875) (lf 1080980466318344259) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 7896161332227578953792) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 138005084799056) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187370119) (lf 3211609) (lf 9076861025044543668262) (lf 110511187370119)) (node (lf 7010555477762724118670) (lf 105563585773596) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1062970472097464460) (lf 1153059502443986952) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856897071) (lf 9002749773083725561864) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 29138736029715) (lf 734172511369134104) (lf 129749620555856) (lf 29138736029715)) (node (lf 12819292327) (lf 117659824472116) (lf 12819292327) (lf 12819292327)) (node (lf 135804653068487) (lf 1153059503249293332) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007157) (lf 76971720179724) (lf 2007157) (lf 2007157))) (node (node (lf 10268876937) (lf 918828892922937388) (lf 10268876937) (lf 10268876937)) (node (lf 4362592311) (lf 8264952088618760306734) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 1153012772662198299) (lf 1826911) (lf 1826911)) (node (lf 70927023743073) (lf 1044916484390387732) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 872488965) (lf 3359031) (lf 8781541981979301953572) (lf 872488965)) (node (lf 90671650296583557193433100) (lf 7526974227183351070744) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57730333810761) (lf 8855392028460266979400) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257863) (lf 1130534363923857512) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797121270128132100) (lf 3162467) (lf 1062946276331094064) (lf 9887797121270128132100)) (node (lf 7583834161) (lf 8855220867485170778140) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192781) (lf 85221547114508) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 8707655911099364409352) (lf 17114718439) (lf 17114718439))) (node (node (lf 117108525703317) (lf 10469531676) (lf 1099008059235991640) (lf 117108525703317)) (node (lf 1581237) (lf 123158187999296) (lf 1581237) (lf 1581237)) (node (lf 53332287332377) (lf 1107970730551590934) (lf 53332287332377) (lf 53332287332377)) (node (lf 113039213249465437307715638) (lf 7231862345302922264590) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 6509797401) (lf 819754099167117364) (lf 6509797401) (lf 6509797401)) (node (lf 12953575601) (lf 7896125293534955274286) (lf 12953575601) (lf 12953575601)) (node (lf 8657838161) (lf 1071953478740197424) (lf 8657838161) (lf 8657838161)) (node (lf 1157564758318907584) (lf 9076536757075279380502) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 9003056033251550101540) (lf 13221601413)) (node (lf 130304007577741) (lf 6420241640352802766872) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 16844980251) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 1099009161364930670) (lf 16175145161) (lf 16175145161))) (node (node (lf 1171471) (lf 3342703) (lf 9445831940813982957616) (lf 1171471)) (node (lf 12282388627) (lf 7896161312436369653788) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 792718756098211854) (lf 1744981) (lf 1744981)) (node (lf 70926084186193) (lf 1152996279988125704) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10256632912558071889926) (lf 12080930868) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1548443) (lf 131955623329876) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 1044925283906158628) (lf 1810643) (lf 1810643)) (node (lf 2105589) (lf 78071231807502) (lf 2105589) (lf 2105589))) (node (node (lf 88255274414894044026257412) (lf 1008906383028650038) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 8265060178308352278580) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 138001863344196) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 9002803823975835500566) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3457357) (lf 882796792335859750) (lf 9597689991)) (node (lf 61026184060943) (lf 7527172385566955733016) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 1130512367248523272) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 6051207670890045292552) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11879424137) (lf 3187075) (lf 8781713136357328388164) (lf 11879424137)) (node (lf 12685058197) (lf 139649520484396) (lf 12685058197) (lf 12685058197)) (node (lf 1098999269653364932) (lf 1130494775867523092) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419347177) (lf 7231862344203410636812) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 963870386017198214) (lf 14227767363) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4362575901) (lf 7822284272944942678060) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 891803996086911014) (lf 6510321741) (lf 6510321741)) (node (lf 69826975227967) (lf 8707601874500905631764) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1035927981061849222) (lf 963880282359513160) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670170696942895236) (lf 9371846809433940754486) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 138001997561926) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 6494001601647080685604) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3375405) (lf 7305793448880598712356) (lf 1597573)) (node (lf 11745468587) (lf 1080981569252753494) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852103) (lf 8265105220901695832128) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 138004279394392) (lf 1892455) (lf 1892455))) (node (node (lf 13490135177) (lf 3359067) (lf 7305793455477668479024) (lf 13490135177)) (node (lf 8781505959783715618958) (lf 117658213859356) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13624729743) (lf 738667307118845964) (lf 13624729743) (lf 13624729743)) (node (lf 140203907735787) (lf 7231871349203642138632) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801155093) (lf 13087473688) (lf 1071984262045827152) (lf 46732801155093)) (node (lf 16577388711) (lf 105565330604086) (lf 16577388711) (lf 16577388711)) (node (lf 999917328870719638) (lf 792718756635082774) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7852433461) (lf 1062926485121859596) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269907) (lf 1008900885470511148) (lf 1269907) (lf 1269907)) (node (lf 8523341879) (lf 7379562416274619760686) (lf 8523341879) (lf 8523341879)) (node (lf 15101321431) (lf 1130511270421233712) (lf 15101321431) (lf 15101321431)) (node (lf 8657969217) (lf 9076861015148939018260) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 1062939679261327396) (lf 1409392645)) (node (lf 90673421238057828838834188) (lf 94568200896536) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 99135754491495030974873608) (lf 9371954905720602493000) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16040911015) (lf 1130538761970434152) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758472331) (lf 3211625) (lf 1062946276331159600) (lf 13758472331)) (node (lf 12953460911) (lf 9371756723147742019612) (lf 12953460911) (lf 12953460911)) (node (lf 1513271052884082760) (lf 1062934733606715404) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1974385) (lf 9445525674049088651272) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626117) (lf 810737553593761820) (lf 1108016358136594520) (lf 99516339626117)) (node (lf 499763) (lf 116561655005256) (lf 499763) (lf 499763)) (node (lf 12691792317210438565912) (lf 1130494776941264932) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 17114783975) (lf 8560027918612425900046) (lf 17114783975) (lf 17114783975))) (node (node (lf 158336117375000) (lf 963869287243235380) (lf 158336117375000) (lf 158336117375000)) (node (lf 17248559293) (lf 8855392014166615818286) (lf 17248559293) (lf 17248559293)) (node (lf 140752589668572) (lf 1107982275759226928) (lf 140752589668572) (lf 140752589668572)) (node (lf 3219847) (lf 747680006884605974) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 9076861023945032040484) (lf 7231862348606289805445)) (node (lf 130304812884109) (lf 9371720692151699734552) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925323) (lf 1130481580922486792) (lf 1925323) (lf 1925323)) (node (lf 16040960235) (lf 9445363544462503018504) (lf 16040960235) (lf 16040960235))) (node (node (lf 148437156880394) (lf 3482023) (lf 8560181070686570725444) (lf 148437156880394)) (node (lf 1482805) (lf 8855446047466539712540) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 1130512367651176462) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129454063665) (lf 1152996279988191240) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10256777044238822162438) (lf 12885426211) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564827) (lf 139652339056726) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 1071946881670430756) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 9076861011850404134926) (lf 2089211) (lf 2089211))) (node (node (lf 1026915284114751620) (lf 918839888039215168) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 9371900851529957670964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 1130533261996294212) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 8560181045397803286550) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134610055) (lf 3211601) (lf 891803991590617126) (lf 10134610055)) (node (lf 91277957943850287122169870) (lf 7896161310237346398232) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 85221278679048) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823949) (lf 675614716265152520) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11812323468) (lf 3416479) (lf 108857557385286) (lf 11812323468)) (node (lf 134702322458773) (lf 109962840309806) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 882790749048438804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011731837160) (lf 8560027917512914272268) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13745439023113) (lf 15033720928) (lf 13745439023113) (lf 13745439023113)) (node (lf 499765) (lf 7527172396562072010796) (lf 499765) (lf 499765)) (node (lf 761941) (lf 91269867700262) (lf 761941) (lf 761941)) (node (lf 14093884494345342271550) (lf 6494001592850987663380) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 7046750245) (lf 954875276826345507) (lf 7046750245) (lf 7046750245)) (node (lf 12027664485213765386246) (lf 8855401025763917086774) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315693637) (lf 1130533262130511942) (lf 7315693637) (lf 7315693637)) (node (lf 3326231) (lf 747687704002871332) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 155653) (lf 3178785) (lf 9445480653445977653284) (lf 155653)) (node (lf 7046832165) (lf 1080976073842098252) (lf 7046832165) (lf 7046832165)) (node (lf 15503794375) (lf 7896107289032050409536) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 16845045840) (lf 15906709733) (lf 15906709733))) (node (node (lf 13356032135) (lf 3375445) (lf 1071947978161913894) (lf 13356032135)) (node (lf 97318524477583) (lf 8855446045267516456984) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629957) (lf 1130533257969762312) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218402152620) (lf 7231862342004387381256) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10134659219) (lf 3359103) (lf 1153030364848652358) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 131953073193006) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106488855) (lf 137998642118676) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913395) (lf 7305703363693911605260) (lf 7986913395) (lf 7986913395))) (node (node (lf 1677893641) (lf 17046986878) (lf 1677893641) (lf 1677893641)) (node (lf 12953559213) (lf 8855355984270085161004) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 1130533259983028262) (lf 15101305045) (lf 15101305045)) (node (lf 9445881521099733975230) (lf 9445480644649884631060) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1204363) (lf 3359023) (lf 8781532974780047196196) (lf 1204363)) (node (lf 8633859947400709554314) (lf 1144046257687216240) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 9372026958916594040896) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 138004682096728) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476770955) (lf 3318163) (lf 891809488611885104) (lf 11476770955)) (node (lf 62125695688749) (lf 7527046286976412385308) (lf 62125695688749) (lf 62125695688749)) (node (lf 122059348295822) (lf 1130500272888872972) (lf 122059348295822) (lf 122059348295822)) (node (lf 132507192058031) (lf 9002758780282980319240) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86321931657363) (lf 954852741401444376) (lf 1153051255569743952) (lf 86321931657363)) (node (lf 9076653868811560468630) (lf 123157516910646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 137998776270870) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443416757) (lf 6051198666989325418510) (lf 16443416757) (lf 16443416757))) (node (node (lf 103914386137229) (lf 810743601377476654) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292335) (lf 8855301942174068244526) (lf 12819292335) (lf 12819292335)) (node (lf 2089183) (lf 96762929217563) (lf 2089183) (lf 2089183)) (node (lf 17249067201) (lf 7305649325995941199894) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 1044925280483475492) (lf 4630814725)) (node (lf 130303739125925) (lf 109961363914776) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 8855446073854818779212) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584161865) (lf 1130534364192292972) (lf 7584161865) (lf 7584161865))) (node (node (lf 11611119757) (lf 3195245) (lf 8781695110963702595632) (lf 11611119757)) (node (lf 16174686381) (lf 7896071240443822080028) (lf 16174686381) (lf 16174686381)) (node (lf 14430150867) (lf 1130537656284774412) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913489) (lf 9445615746041636225032) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822230220957885309074) (lf 963877533110681628) (lf 9445795942803289505896) (lf 7822230220957885309074)) (node (lf 516123) (lf 116561923440716) (lf 516123) (lf 516123)) (node (lf 761931) (lf 1130511269615927332) (lf 761931) (lf 761931)) (node (lf 16577650871) (lf 747675608838094862) (lf 16577650871) (lf 16577650871))) (node (node (lf 417827) (lf 1080962874132160564) (lf 417827) (lf 417827)) (node (lf 614467) (lf 8264961099116549947444) (lf 614467) (lf 614467)) (node (lf 876645) (lf 891820488761327684) (lf 876645) (lf 876645)) (node (lf 3326211) (lf 9445480645749396258838) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764803079) (lf 3260743) (lf 8560081975002093977638) (lf 4764803079)) (node (lf 8707709974640019669132) (lf 9371756720948718764056) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710789) (lf 747682759421771784) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 6124985639985762959368) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171591) (lf 3162487) (lf 1044942872669519940) (lf 1171591)) (node (lf 11363716799950764785700) (lf 105564659515436) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 102762974726246480931749908) (lf 1130531059349127182) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 111225898279994892218925104) (lf 9445804897225986129928) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 118209782161559) (lf 13423108168) (lf 118209782161559) (lf 118209782161559)) (node (lf 1400987) (lf 7527055302971760164908) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 1153011674963247140) (lf 2056403) (lf 2056403)) (node (lf 1711438234930479164) (lf 6125057704176870785044) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 3154436103) (lf 1008911880586788928) (lf 3154436103) (lf 3154436103)) (node (lf 112713432342661) (lf 7527136373262611120182) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 1107993270875504708) (lf 1925315) (lf 1925315)) (node (lf 3162383) (lf 1107967979624792086) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286739) (lf 3326245) (lf 792723700276658212) (lf 286739)) (node (lf 1333122666856742920) (lf 1008922871206674499) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 14430036103) (lf 7896125303430559924288) (lf 14430036103) (lf 14430036103)) (node (lf 16443613413) (lf 138004547862608) (lf 16443613413) (lf 16443613413))) (node (node (lf 9740205143286557491204) (lf 3408215) (lf 1153012772662607910) (lf 9740205143286557491204)) (node (lf 131403384971431) (lf 95667980976156) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472097464516) (lf 1107970729612066824) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080994217999302828) (lf 8560027915313891016712) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14161207443) (lf 3473791) (lf 9445795924111591833670) (lf 14161207443)) (node (lf 12282388647) (lf 109963242962996) (lf 12282388647) (lf 12282388647)) (node (lf 103366625961301253300994070) (lf 1071941933398343700) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880243) (lf 8560172032700990390284) (lf 16577880243) (lf 16577880243))) (node (node (lf 84122774184073) (lf 819749701120606252) (lf 84122774184073) (lf 84122774184073)) (node (lf 12684992669) (lf 8855446056262632734764) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 1130537658029604902) (lf 14832803997) (lf 14832803997)) (node (lf 8658083953) (lf 9445525680646158417940) (lf 8658083953) (lf 8658083953)))) (node (node (node (lf 1597587) (lf 3424565) (lf 891802892078989348) (lf 1597587)) (node (lf 59926672416781) (lf 6641530511643681980440) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333745221) (lf 9371864833728054919240) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 1062977065811017832) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217805837) (lf 3490145) (lf 9445624775231123537968) (lf 42334217805837)) (node (lf 4362477613) (lf 9371720694350722990108) (lf 4362477613) (lf 4362477613)) (node (lf 1071978770662473870) (lf 1130512367516958732) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718443) (lf 792708306576998408) (lf 17114718443) (lf 17114718443))) (node (node (lf 117108525670547) (lf 1008889885857701912) (lf 1108013059601662040) (lf 117108525670547)) (node (lf 12953510041) (lf 112163071557696) (lf 12953510041) (lf 12953510041)) (node (lf 53332287348761) (lf 1130533258909286422) (lf 53332287348761) (lf 53332287348761)) (node (lf 13798732086116386390102) (lf 8781325797102559870990) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 990895282651873420) (lf 1008901984982138926) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581121) (lf 8265042160611307880494) (lf 1581121) (lf 1581121)) (node (lf 70925010280529) (lf 1130531061630828592) (lf 70925010280529) (lf 70925010280529)) (node (lf 17248952545) (lf 8707601875600417259542) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 1153011673150980132) (lf 13221568645)) (node (lf 130304007577765) (lf 123155503644696) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044945627757707400) (lf 8855446079352376918102) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257865) (lf 1130538762238869612) (lf 15638257865) (lf 15638257865))) (node (node (lf 112710479093893) (lf 3162479) (lf 9076861030542101807152) (lf 112710479093893)) (node (lf 12282405043) (lf 8265042150715703230492) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 738675560569667598) (lf 14430134419) (lf 14430134419)) (node (lf 70926084186217) (lf 9445624753240890982408) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1237015) (lf 11544059948) (lf 9445840980998586548332) (lf 1237015)) (node (lf 1564861) (lf 139651667968076) (lf 1564861) (lf 1564861)) (node (lf 778267) (lf 90170356072484) (lf 778267) (lf 778267)) (node (lf 2105591) (lf 9445525677347623534606) (lf 2105591) (lf 2105591))) (node (node (lf 1466531) (lf 954863187500105782) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 8855301945472603127860) (lf 1663171) (lf 1663171)) (node (lf 843811) (lf 138001863278660) (lf 843811) (lf 843811)) (node (lf 3514795) (lf 8560081966206000955414) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617434119) (lf 3375437) (lf 9445525690541763067942) (lf 2617434119)) (node (lf 61026184060971) (lf 7822284261949826400280) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535388872717) (lf 882790748243132424) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 8559955857719852957704) (lf 7584194605) (lf 7584194605))) (node (node (lf 9597722761) (lf 3309943) (lf 8781695121958818873412) (lf 9597722761)) (node (lf 12148170901) (lf 117659287601196) (lf 12148170901) (lf 12148170901)) (node (lf 134705007206597) (lf 698140415546802196) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363561) (lf 6051207673089068548108) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 963853893275631750) (lf 13690830915) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548349) (lf 8264952087519248678956) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 1130500274633703462) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089087) (lf 738671708118220820) (lf 2089087) (lf 2089087))) (node (node (lf 819750800901554310) (lf 918844286085726280) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670172896167502018) (lf 8855301946572114755638) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 138001997496390) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326223) (lf 9445777883324803252246) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 9002803831672416895012) (lf 1138821)) (node (lf 3154485291) (lf 1144030862041055299) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964805) (lf 8265096213702441074752) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 138005219033168) (lf 16443547813) (lf 16443547813))) (node (node (lf 10268778629) (lf 3227993) (lf 9445795906519405789222) (lf 10268778629)) (node (lf 8781505959783715651750) (lf 109961632350236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854107422429315212) (lf 1130481581190922252) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574767) (lf 9076536749378697986056) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139004497941) (lf 702645109250031640) (lf 130849266401360) (lf 29139004497941)) (node (lf 12819292311) (lf 123157382692916) (lf 12819292311) (lf 12819292311)) (node (lf 122609976533143) (lf 738675561106538518) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852679253) (lf 1044912086343876620) (lf 7852679253) (lf 7852679253))) (node (node (lf 84122707067016) (lf 918841537910636588) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362592303) (lf 7084369475098456277038) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 1153012774474874918) (lf 6510338135) (lf 6510338135)) (node (lf 70927023743041) (lf 1044916484390453268) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 9076689887159191650340) (lf 1409359877)) (node (lf 90673421238059478307651620) (lf 8264843990133075312664) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933703852041) (lf 8265105225299742343240) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257831) (lf 1099005862830047336) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887797121271134789636) (lf 3195235) (lf 1071953475720052784) (lf 9887797121271134789636)) (node (lf 106114751783085) (lf 7084360458003596869660) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192777) (lf 137998105247756) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 8781442887394336833544) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516071190661) (lf 13087506460) (lf 1108015258624950360) (lf 99516071190661)) (node (lf 1482905) (lf 131954281152576) (lf 1482905) (lf 1482905)) (node (lf 48933972287513) (lf 1153006726825377814) (lf 48933972287513) (lf 48933972287513)) (node (lf 17114783987) (lf 7305649321597894688782) (lf 17114783987) (lf 17114783987))) (node (node (lf 6510092317) (lf 864790095440904244) (lf 6510092317) (lf 6510092317)) (node (lf 17248559295) (lf 8265060175009817395246) (lf 17248559295) (lf 17248559295)) (node (lf 106390194929471084095537232) (lf 1130534360165761072) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3162371) (lf 9445471638550141501462) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 9076843009546522525732) (lf 11074183301)) (node (lf 103915460010125) (lf 7527046284777389129752) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679563) (lf 698134917183275016) (lf 1679563) (lf 1679563)) (node (lf 1080992019110461640) (lf 1108016360619688046) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1215997189164187654) (lf 3375473) (lf 9445840948013237714992) (lf 1215997189164187654)) (node (lf 16308953267) (lf 8265096193911231774748) (lf 16308953267) (lf 16308953267)) (node (lf 48933972369477) (lf 1130500273023090702) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129722499121) (lf 1044909887320686600) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10256777027746147745798) (lf 12080144436) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 2056381) (lf 139652204838996) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 1130531060825522212) (lf 1810635) (lf 1810635)) (node (lf 2007273) (lf 1071934784022380558) (lf 2007273) (lf 2007273))) (node (node (lf 99517413499013) (lf 1080963977066709046) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042086981) (lf 8855355988668131672116) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990885) (lf 1044942876092203076) (lf 1990885) (lf 1990885)) (node (lf 3227913) (lf 9076590800270807924758) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134560903) (lf 3490125) (lf 8560172046994641551398) (lf 10134560903)) (node (lf 61026049777679) (lf 7822320290746845429784) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 85221278613512) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873101) (lf 6124994647185017716744) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 96766553849992) (lf 3219847) (lf 9076861041537218084932) (lf 96766553849992)) (node (lf 12148056213) (lf 98967723868206) (lf 12148056213) (lf 12148056213)) (node (lf 990909030104334484) (lf 792718756500865044) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507057856689) (lf 7305649320498383061004) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 963870385950048390) (lf 14362001443) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532541) (lf 8265006130714777223212) (lf 532541) (lf 532541)) (node (lf 794717) (lf 1130512369261789222) (lf 794717) (lf 794717)) (node (lf 14093889002893308969022) (lf 9002749779680795328532) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 8486322024707295297670) (lf 963880284506996808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 9371864823832450269238) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 1044943975603830854) (lf 7047258181) (lf 7047258181)) (node (lf 3326229) (lf 7231871364596804927524) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 882795692287361060) (lf 1138823)) (node (lf 11611234443) (lf 1144031966183538774) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 8855401031261475225664) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 129749620555803) (lf 7449944167) (lf 7449944167))) (node (node (lf 900803497552822404) (lf 3391835) (lf 882802289357127728) (lf 900803497552822404)) (node (lf 8781505959233624260750) (lf 123155772080156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040845511) (lf 738675560435449868) (lf 16040845511) (lf 16040845511)) (node (lf 16175194347) (lf 747672310303211528) (lf 16175194347) (lf 16175194347))) (node (node (lf 46732801187861) (lf 774708756306296856) (lf 1153049056546455632) (lf 46732801187861)) (node (lf 16577388695) (lf 109963377180726) (lf 16577388695) (lf 16577388695)) (node (lf 1108007568553951382) (lf 882790749182656534) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13724904574675183108148) (lf 1071933684510818316) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1269899) (lf 1080958479508570156) (lf 1269899) (lf 1269899)) (node (lf 8523341871) (lf 7527136368864564609070) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 891809493645049904) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 9445795896623801139220) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483134469) (lf 3440955) (lf 1071946878650286116) (lf 2483134469)) (node (lf 90673421238059478307602444) (lf 95667712540696) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 99135754527527676485877768) (lf 8265096220299510841420) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781959) (lf 1153049058358591592) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049483) (lf 3228009) (lf 1071953475720118320) (lf 95118293049483)) (node (lf 132504104607919) (lf 7084369465202851627036) (lf 132504104607919) (lf 132504104607919)) (node (lf 1513271053890756684) (lf 1130533258238197772) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129856946281) (lf 7305793433487435923464) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525670533) (lf 864780749122306076) (lf 1153052355081388120) (lf 117108525670533)) (node (lf 499755) (lf 117661166649416) (lf 499755) (lf 499755)) (node (lf 12691760790363645214744) (lf 792723697592205339) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114783959) (lf 8707601871202370748430) (lf 17114783959) (lf 17114783959))) (node (node (lf 1297089473536032792) (lf 963869282075697204) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 17248559281) (lf 9371900848231422787630) (lf 17248559281) (lf 17248559281)) (node (lf 140752589668572) (lf 1130538758212337712) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227907) (lf 747680007421476886) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3342661) (lf 9445795905419894161444) (lf 1105927)) (node (lf 6936768500368374268044) (lf 7527055291976643887128) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663115) (lf 698139315229851656) (lf 1663115) (lf 1663115)) (node (lf 15906726091) (lf 6051171642093026263048) (lf 15906726091) (lf 15906726091))) (node (node (lf 148437156880390) (lf 3195253) (lf 107758045757508) (lf 148437156880390)) (node (lf 29140480991253) (lf 9371954881531346681884) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 137998239399950) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926083956785) (lf 8707908112678497615880) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 100615582834835) (lf 12886237248) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056383) (lf 131956428636256) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 1130537657895387172) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 6051207677487115059220) (lf 2056435) (lf 2056435))) (node (node (lf 1026919682161262724) (lf 918839882200670272) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115941660810297348) (lf 8265105214304626065460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 1071964473856475204) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 82469278318614) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208351879) (lf 3244369) (lf 9445624769733565399078) (lf 11208351879)) (node (lf 91277957943850287122137102) (lf 8265096191712208519192) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939107644646129676) (lf 137997836812296) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823917) (lf 675614716802023432) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11812323464) (lf 3441021) (lf 1044943972181082182) (lf 11812323464)) (node (lf 9002857884217955877012) (lf 112161863598126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653250196) (lf 1130511268542185492) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1085498367919587504) (lf 8781388846397831544844) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 48929945346069) (lf 15033172035) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094009373) (lf 7896107278036934131756) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 137999850078246) (lf 6241820701) (lf 6241820701)) (node (lf 141304358953199) (lf 7231871355800711905300) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 3288653833) (lf 954875282128011340) (lf 3288653833) (lf 3288653833)) (node (lf 12027736542807803314182) (lf 9371909859828724056118) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693605) (lf 1130534361642156102) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 8560036937906308562980) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 286725) (lf 3244321) (lf 7231916400593078714404) (lf 286725)) (node (lf 7046733833) (lf 963886874261880867) (lf 7046733833) (lf 7046733833)) (node (lf 13490512007) (lf 8265042170506912530496) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 127553751547984) (lf 16443580645) (lf 16443580645))) (node (node (lf 7305658333200028598407) (lf 3391829) (lf 1153012772662542374) (lf 7305658333200028598407)) (node (lf 131403519221927) (lf 9371954879332323426328) (lf 131403519221927) (lf 131403519221927)) (node (lf 121509793800333) (lf 1071941932593037320) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855504637150434525356) (lf 7305649318299359805448) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013707411) (lf 3383707) (lf 9076843028238220197958) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 139649654702126) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65426915254295) (lf 1044920335634071572) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986896947) (lf 792710505600253964) (lf 7986896947) (lf 7986896947))) (node (node (lf 5972893717) (lf 17046683715) (lf 5972893717) (lf 5972893717)) (node (lf 12953559197) (lf 7896161321232462676012) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 1071947981182058534) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099197104318) (lf 792714904183635988) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1335435) (lf 3457327) (lf 9076680879959936892964) (lf 1335435)) (node (lf 1417261) (lf 85772107743256) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 7822338331533634011208) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927751) (lf 134150821412952) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476787339) (lf 3375457) (lf 891809489148756016) (lf 11476787339)) (node (lf 4362477615) (lf 7895981168451274506268) (lf 4362477615) (lf 4362477615)) (node (lf 130855441318030) (lf 882790748511567884) (lf 130855441318030) (lf 130855441318030)) (node (lf 17114734831) (lf 9445480638052814864392) (lf 17114734831) (lf 17114734831))) (node (node (lf 99516071190675) (lf 954846689523949592) (lf 1153055653616320592) (lf 99516071190675)) (node (lf 12953510069) (lf 131953610063926) (lf 12953510069) (lf 12953510069)) (node (lf 48934106603593) (lf 85222218203158) (lf 48934106603593) (lf 48934106603593)) (node (lf 1103514964915290292) (lf 6051207674188580175886) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 846763051944411276) (lf 819750800632234030) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114325175) (lf 9371810776238875213870) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 96767425839152) (lf 1843297) (lf 1843297)) (node (lf 141304358904033) (lf 738672807629848598) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 1062939679261392932) (lf 9463472261)) (node (lf 130303739125901) (lf 112160387203096) (lf 130303739125901) (lf 130303739125901)) (node (lf 127556839325892) (lf 8265105231896812109908) (lf 127556839325892) (lf 127556839325892)) (node (lf 13282160193960349040712) (lf 1099008061853302892) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13758603405) (lf 3244397) (lf 9003056039848619868208) (lf 13758603405)) (node (lf 16174817457) (lf 8855301932278463594524) (lf 16174817457) (lf 16174817457)) (node (lf 16309199059) (lf 1107970729880502284) (lf 16309199059) (lf 16309199059)) (node (lf 62129856913457) (lf 891787498379329544) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822230218758660702340) (lf 1008895937198424092) (lf 9445831971600308535400) (lf 7822230218758660702340)) (node (lf 417835) (lf 117661435084876) (lf 417835) (lf 417835)) (node (lf 761883) (lf 891802896575283236) (lf 761883) (lf 761883)) (node (lf 140204310192311) (lf 747675609374965774) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1351843) (lf 1144013272338382900) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 7822284277342989189172) (lf 680003) (lf 680003)) (node (lf 942181) (lf 1130512371275055172) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 7305703369191469744150) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543626759) (lf 3293511) (lf 8707655927592038826022) (lf 1543626759)) (node (lf 8707709976289488437388) (lf 7896026202248525037592) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 1130494775062216712) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 6493920521460625080328) (lf 1941613) (lf 1941613))) (node (node (lf 1433743) (lf 3211639) (lf 1062957271447437380) (lf 1433743)) (node (lf 11363716799950764785684) (lf 109962706092076) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 102762974726248130400518164) (lf 1062934733740933134) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192107241) (lf 9445831918823750402056) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782145171) (lf 13422362691) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056363) (lf 8264925065921484406828) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 1153059504323035172) (lf 1728667) (lf 1728667)) (node (lf 1711438234930348092) (lf 6493992585651732906004) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 88859811120685952352403462) (lf 1080969474624847936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377215173) (lf 7822284278442500816950) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 1130538759554515012) (lf 1925283) (lf 1925283)) (node (lf 3211535) (lf 1153003976569585686) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548883) (lf 3162407) (lf 8560081973902582349860) (lf 548883)) (node (lf 1333122667527847944) (lf 1008922877850550356) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 8486466154191170060422) (lf 8265060184905422045248) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 138004682096720) (lf 15906676933) (lf 15906676933))) (node (node (lf 10268778631) (lf 3424599) (lf 8707908129171172032550) (lf 10268778631)) (node (lf 131404458746023) (lf 98966515908636) (lf 131404458746023) (lf 131404458746023)) (node (lf 990904631520952460) (lf 1130538755527983112) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1957999) (lf 8707601867903835865096) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 9445804931310846591046) (lf 7748434236364146507923)) (node (lf 12282388631) (lf 112162266251316) (lf 12282388631) (lf 12282388631)) (node (lf 103367511432038939215151126) (lf 1098963531162615828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16309182643) (lf 891789697939456012) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268893333) (lf 864785697394393132) (lf 10268893333) (lf 10268893333)) (node (lf 864795044384964764) (lf 9371954890327439704108) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 14832738461) (lf 1107976778201088038) (lf 14832738461) (lf 14832738461)) (node (lf 8658083937) (lf 882786896194338836) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 7158066364012550996100) (lf 3473717) (lf 8560181053094384680996) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 6715317487938654404632) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166948361) (lf 7896161336625625464904) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 1130533264412213352) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887652997285959254020) (lf 3514795) (lf 96762929479728) (lf 9887652997285959254020)) (node (lf 7583703085) (lf 7084333436405832597532) (lf 7583703085) (lf 7583703085)) (node (lf 53331750395977) (lf 85221547048972) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485231) (lf 792708307113869320) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 86321931657349) (lf 1080953530968047640) (lf 1153049056546455640) (lf 86321931657349)) (node (lf 1581239) (lf 116561118134336) (lf 1581239) (lf 1581239)) (node (lf 48934106505241) (lf 1071941933532561430) (lf 48934106505241) (lf 48934106505241)) (node (lf 13798732086116386390070) (lf 6125057700878335901710) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 8117414155484147122316) (lf 1080959579020197934) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8657575985) (lf 9371846805035894243374) (lf 8657575985) (lf 8657575985)) (node (lf 6510288977) (lf 1062946279485440048) (lf 6510288977) (lf 6510288977)) (node (lf 17248952513) (lf 8781388851895389683734) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 8707908128071660404772) (lf 10000375941)) (node (lf 103915728511117) (lf 131951596797976) (lf 103915728511117) (lf 103915728511117)) (node (lf 127556839325832) (lf 9371954913417183887446) (lf 127556839325832) (lf 127556839325832)) (node (lf 16175145189) (lf 1153051257381847148) (lf 16175145189) (lf 16175145189))) (node (node (lf 112711552966797) (lf 3244399) (lf 9445795912016963928112) (lf 112711552966797)) (node (lf 12148170899) (lf 7822338307344378200092) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 1130493675953225742) (lf 16309182611) (lf 16309182611)) (node (lf 62129722695761) (lf 74772696924168) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47830433718291) (lf 11543273516) (lf 47830433718291) (lf 47830433718291)) (node (lf 1548467) (lf 117661971955796) (lf 1548467) (lf 1548467)) (node (lf 12765570287955020955674) (lf 137999715860516) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 2023657) (lf 882783598196326414) (lf 2023657) (lf 2023657))) (node (node (lf 1351717) (lf 963870386754863158) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 9371810779537410097204) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 107758045659163) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3547567) (lf 8707655918795945803798) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 3391821) (lf 7305793449980110340134) (lf 4764917767)) (node (lf 26941189316623) (lf 7896071238244798824472) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162573) (lf 1130511267736879112) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 9002677715489687502856) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11879440525) (lf 3342711) (lf 9076843027138708570180) (lf 11879440525)) (node (lf 134702322573477) (lf 123156845821996) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510330671253) (lf 738675560972320788) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192074417) (lf 6125057699778824273932) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 963870386017198226) (lf 13691805772) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4362575925) (lf 8264961094718503436332) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 882796796832153638) (lf 1810525) (lf 1810525)) (node (lf 70927023792239) (lf 738671708655091732) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1035927981531652258) (lf 918844288233209928) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7822338331541218279556) (lf 9371810780636921724982) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 108857557303323) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 9076861016248450646038) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3457321) (lf 9076590807967389319204) (lf 1204357)) (node (lf 3020251147) (lf 1008923975214694486) (lf 3020251147) (lf 3020251147)) (node (lf 57729259987013) (lf 8855392024062220468288) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 140754333728848) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490004101) (lf 3277145) (lf 9076870032243798425638) (lf 13490004101)) (node (lf 8781442908838841073806) (lf 112160655638556) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062970472097415308) (lf 698139315498287116) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503521126143666995246) (lf 9445471630853560107016) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 46731190542357) (lf 10939990040) (lf 134148203937872) (lf 46731190542357)) (node (lf 16577454263) (lf 131953475846196) (lf 16577454263) (lf 16577454263)) (node (lf 135804116066455) (lf 747680004065943574) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852679221) (lf 1062926485121794060) (lf 7852679221) (lf 7852679221))) (node (node (lf 237595) (lf 954857684640227372) (lf 237595) (lf 237595)) (node (lf 8523358271) (lf 7896026214343152943150) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 1153059504457252902) (lf 8523620447) (lf 8523620447)) (node (lf 70927023611969) (lf 1071938082557329428) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2483101701) (lf 3473719) (lf 90165859713060) (lf 2483101701)) (node (lf 90673421184014633310388236) (lf 8855139800492854706200) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729796874249) (lf 8855401035659521736776) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 1130537662458789992) (lf 16577847527) (lf 16577847527))) (node (node (lf 10537246859) (lf 3342691) (lf 1153018270220681264) (lf 10537246859)) (node (lf 11879702701) (lf 7527082315773431414812) (lf 11879702701) (lf 11879702701)) (node (lf 12396716473473078755400) (lf 1044920335097200652) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 17114718383) (lf 9002803816279254106120) (lf 17114718383) (lf 17114718383))) (node (node (lf 117108257235077) (lf 774708756574732316) (lf 1153051255569743960) (lf 117108257235077)) (node (lf 1581209) (lf 139650862661696) (lf 1581209) (lf 1581209)) (node (lf 53332287234073) (lf 1153059503383511062) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577880279) (lf 738668409583337486) (lf 16577880279) (lf 16577880279))) (node (node (lf 6510092313) (lf 918833290969448500) (lf 6510092313) (lf 6510092313)) (node (lf 141300197744817) (lf 8855355985369596788782) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589668572) (lf 1098975076504469552) (lf 140752589668572) (lf 140752589668572)) (node (lf 3187075) (lf 6494001593950499291158) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 9445777891021384646692) (lf 13221666949)) (node (lf 130304812884133) (lf 7895981166252251250712) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 1130480481410842632) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 1153059509691744372) (lf 1925227) (lf 1925227))) (node (node (lf 148435076464646) (lf 3408241) (lf 891820483728162884) (lf 148435076464646)) (node (lf 16308920467) (lf 8855392004271011168284) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610181) (lf 882790748645785614) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926084153425) (lf 1062924286098604040) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 84023517546404981246148614) (lf 12215148598) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564851) (lf 123159664394326) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 1062939682415673380) (lf 2056413) (lf 2056413)) (node (lf 2105577) (lf 1044913185855569934) (lf 2105577) (lf 2105577))) (node (node (lf 810742502000967812) (lf 1144014371850010678) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115943860034904130) (lf 8265096207105371308084) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876163) (lf 1130531062973005892) (lf 1876163) (lf 1876163)) (node (lf 3260681) (lf 9445525681745670045718) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208302727) (lf 3539277) (lf 9445615762534310641702) (lf 11208302727)) (node (lf 91277957943850287122169894) (lf 7896107267041817853976) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344237589254090412032012) (lf 137997836746760) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057873069) (lf 6493929528659879837704) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9530605704) (lf 3375485) (lf 9445795923012080205892) (lf 9530605704)) (node (lf 16443154597) (lf 100067235512366) (lf 16443154597) (lf 16443154597)) (node (lf 1098999269653364884) (lf 1130500273425743892) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419347121) (lf 738667310071709708) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1253401) (lf 14362001475) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 8855301941074556616748) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 91269867634726) (lf 6510321693) (lf 6510321693)) (node (lf 14093889002893308837950) (lf 9076536755975767752724) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 3288653861) (lf 1008916278633300040) (lf 3288653861) (lf 3288653861)) (node (lf 1630279) (lf 8265096208204882935862) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 1130531063107223622) (lf 7047258149) (lf 7047258149)) (node (lf 3162391) (lf 7305658340891777351716) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 882795692824231972) (lf 1204359)) (node (lf 15772000427) (lf 1080987066810892384) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 9371909865326282195008) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 129752774836312) (lf 7986815079) (lf 7986815079))) (node (node (lf 1138699) (lf 3440987) (lf 882802289893998640) (lf 1138699)) (node (lf 1450033) (lf 131951865233436) (lf 1450033) (lf 1450033)) (node (lf 14966907023) (lf 747682759690207244) (lf 14966907023) (lf 14966907023)) (node (lf 132507192090799) (lf 747672310840082440) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 83418980732527781374738436) (lf 774702703288090648) (lf 1071986461069115472) (lf 83418980732527781374738436)) (node (lf 100617327796375) (lf 112162400469046) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108003719927611542) (lf 1130511268676403222) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443662549) (lf 9445777877827245113356) (lf 16443662549) (lf 16443662549))) (node (node (lf 1286173) (lf 1080958476085649452) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 7822284274044454305838) (lf 12953575607) (lf 12953575607)) (node (lf 17114603743) (lf 1130512369932877872) (lf 17114603743) (lf 17114603743)) (node (lf 70926084087873) (lf 6125057705276382412822) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 4630618117) (lf 3473723) (lf 1098968476817162276) (lf 4630618117)) (node (lf 97318390292645) (lf 98966247473176) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147973) (lf 8855392030659290234956) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 1153059508886437992) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537246853) (lf 3260777) (lf 1107982273275953200) (lf 10537246853)) (node (lf 16174686383) (lf 7379562406379015110684) (lf 16174686383) (lf 16174686383)) (node (lf 1513271053890756680) (lf 1071941932861472780) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129856946257) (lf 882780299124572168) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136348821) (lf 900809546141335580) (lf 1153055653616320600) (lf 117110136348821)) (node (lf 499739) (lf 123158724870216) (lf 499739) (lf 499739)) (node (lf 12691792317210438467608) (lf 792723704772952100) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783927) (lf 8781388847497343172622) (lf 17114783927) (lf 17114783927))) (node (node (lf 303139) (lf 1008905283517022260) (lf 303139) (lf 303139)) (node (lf 1153027620231151792) (lf 8265105211006091182126) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 17181712606) (lf 1153018270220419099) (lf 17181712606) (lf 17181712606)) (node (lf 3260675) (lf 8560036930209727168534) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006706695) (lf 3162439) (lf 9445831934216913190948) (lf 1006706695)) (node (lf 8707709976289488486564) (lf 8264925054926368129048) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 698140414741495816) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 9445372551661757775880) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222795) (lf 3277173) (lf 1044942872669454404) (lf 11745222795)) (node (lf 64324987412517) (lf 95669054717996) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 85221681332238) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111225898279995991999184944) (lf 9445777875628221857800) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 118207768879251) (lf 12885450816) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466539) (lf 139653010145376) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 1107975676205760539) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 6493929535256949604372) (lf 2056427) (lf 2056427))) (node (node (lf 8412526040113556504708) (lf 954868685058244672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 8855446060660679245876) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 1130534361507938372) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 1044917583902081046) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3260753) (lf 91265371340838) (lf 13355835527)) (node (lf 97318524510375) (lf 8855392002071987912728) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114897932) (lf 1044920334828765192) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057627309) (lf 8559964864919107715080) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11812307080) (lf 3473789) (lf 1062958370958999622) (lf 11812307080)) (node (lf 1499191) (lf 116559910174766) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 85222083919892) (lf 1761367) (lf 1761367)) (node (lf 1153054011731837104) (lf 9445471633052583362572) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1677910025) (lf 15033983072) (lf 1677910025) (lf 1677910025)) (node (lf 499757) (lf 8855337969871575646252) (lf 499757) (lf 499757)) (node (lf 761933) (lf 1044926383417786406) (lf 761933) (lf 761933)) (node (lf 141304358887615) (lf 747678907372978196) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 7046832167) (lf 1008918473160097859) (lf 7046832167) (lf 7046832167)) (node (lf 98531217821732469624815622) (lf 9371954895824997842998) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 1130537660177088582) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 8707610890496253411364) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p37020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29d2955c18300c24aaa954c1830c524aa295ac8f5116a173a399c629078649e428488670e664ace45288eca56307240f947c38f86216a472c8f311c94abe15f8654a55b215447a87d303160232955c03924264886910808ca52f4a5c81d52a980ca0f0c28283ff10be219447988d10fa21fe495252a790c248a2952c08d000a055a907c4d3241d4a8e138826f207a128479b52a1863607ca94fc3c100720f728e2c18f23894a5e3ab8755252d483e26b84db203a483c7b6529d81ce03f2910d22110a94a6e01c9212a53318d48e95297a0861d8481f5295a3463db2949c3c30c52140c1ff5291850e472a947c3010e9a4102946c24f04820daa945d18b10c14a264338647114a2302943c31d2081484e1e085ff09ae0f72290c3cb0882484a28fc51f0ab61482942c4c50a3902a62d0804d039214742b184cd098a039c01783ef044202ec054528380ce039c79b52818016035a93fc4d907b949ee1e0806f082e142493c927b02ad49f61e183ff02aa49ee9348864a4f318a428483fea4ef01d404e52758c7a01e4207527380ce0552938c06701420042937c8e90fd149b600b801302d549ae009816ca4d323443fc52678e7a1cfc0b752658b42100c28c52638b0a49862cd85b8a31302148c4525f8266163427b525d8b3a16f292dc5cf0e5a22d447a88e6a4b316943538780a3330ea48cc4b6986ea0dfc5b441738aae15441d3878482df05cc00f816ea3a31cfc8e8472f8c3e17cc3828647117223cc472872ea4af071c02881d6a4ab11542525253820a0502928c7ad0b7d1a362c285b88d131a342e98688a49f08e4926c8ff103f236c40f482390a2208a0efc61703bd13ae275856c862f196c35c4311862e0c441b5524b820a05b2924c5d10ba61ae2923c7b10b7d457e2af84a484f7457c13d52458c1e45f2921c105028d49062d0856ca47f42cc85a86bd216148f6096923083eb18fc0fa523b8b0e47e291bc551246d48e62ce85b9246f155425145c1879216142c383f48b7f17042a885be908724441a58851108548d61839233921620d64788834a46316348a841ad833206b2917c4c70e2148b643088dd91ea2372915c1cb043a00ba914c62d07fb0f0c1fe428985121dfc35c5227878601c41ff48df91a2237a912c1c90c7617b2911c63b00ee07c2910c8f50fa522064528880a43f482443c521d90be486e47987d0a43310dc20e8c72a42f137c90ac8fd111323c44445213809a0fca385c5ed0eba1c2c2b6521181ca00ba907c05707e5483647987b4901706fc40581d2a4170e541d8476586ea1d921edc3c107b50fe61e183f8a41323cc42f52078ab215ac247520580e601e4252520380fa47fa900c37b0ec947fe04284a48e131d7438451fd878217d421483daa3f7061c26c8a7ca3f316742dc47098e1215b28fbc105028547d62c583e1091d47be3ad85a30e8e1e122a2c37f0ce21da223fc59f23dd11e623c854508fd47ce2b885310b6947c62bf866b22b147be3ad87ab23db0e8c3c351eb96be1e345ae51e9950a1e345434c5198a2308c3c68c2098a31e6c3c88c50a3cf2a143cd8a708297116c3af85a50d5a1e1c1ac8664828b051400b814a8f77071c025861505ee07723dcc0110f761ee28f2c75b0e6a1e142ad8710a3c7455c45351e187521e228efc60907d947763058654a3b746bc3eb51d9839207c28e9c1c923a5475e14291d5839219040f851d3863207ca8e8c3a70f05473e27484ed0ad9473631a81f2a397072431a81f0a3930b541b551c78b16124a44bc057028d1f063e088970a79471608281708f131d6c3c451c3839207b28e0c3c9038e016401751bf898a15b28dec4d30a7946ee307848507e946e62c5856c8fe323d43f848cd91e623323e1c7c311c146de30b805907e146d6452885aa36713fc29e480d820e0daa3e3c7c710191fd63e387f4a36306740544283850609fc1b551af91a2225a8d4c1c9235146b62c391ab88aa123a8d4c1f30c6a190422651a78c7e07ca8d2c10b02d5468e082816aa3430e340d5519f827a04b40174137825204dc017519d84360a620d5c58d0355466e2c584f4a30f06648c351998eb6169435b8786a32f072432081f4a32b0e1c1df519390ae464647487dea31f163409984fca30b06648c2518d90b21fce46887f2918f23a4463518b91ea21528c4c64103e5223e46388e910ad222e483888a903b23ec40e47c98f92223a8c3c58f230b0e1c0d6480b90b622944055183870a45d28c0c85511ea224a400c58f100145562e7915510a51e0e3ad8782a2ff215447a88baa2fb196c34248d591aa1b82482c82d11e223f246cc21b05292356482890711a91f2e3e588d8a2df0df48b7517ba2ae23da8bcc33b060d45de0e581cd06d545d610d8262a2e7459c1d8482b91f620aa287c4c30a1d235e46b86e4a2e319b411c516f8b0645b63368768a2d70b348b4c21b07120daa8b3c8f91091459654a8a45161a458e1c5813122a145860d681a90716051a459c5830ecd203e479880e909f24441d887cf8f9e213a3dbc7b71166173a8afc779121a209e46d8826904b241c412515d820a00ba8adc4c509ed4566370876911af235c47cc8fb11f1455e4838904a2ab23cc45948018332033c1c681ac8f9b1f3440051538bca178c2e984e909a2005c1fa41ab833204cc0d55151833206aa8a7c45b0945) (ReplayFast.packedGroup 6 0x13ae27784eaa57713741eec3c107b90a0632f8280a547474c0f6863b050a129a0fac08103920c8c0fa5297850e4a5a950c62107f920660e48818a4371d4c82151cda61e1f4281dc50507fd003e0078e8890d7018c43581c91ff140e60e4831b231121ae03180611ff23e9c40cc31923111f9631f92a08a2719742b644fda4361f92200c65b0d05083635b91e0801f0824006d03909fa104420087570eaa40dc821800d1f4e020c0078e89095606447b6809d009a407427c85bf0b6247ea007c40109fa104481c86330eaa40fc1068757208640dc217901d0c1219540fe900b0dea4c0a006d0390eaa40fc3a790410e0a08343159037080213f4208806d0a0e0c0439888ef108a1fec4088f6d001a3a2403c84aa801b144c80590390e9e410410683010c5601b43aa903f0e0a40dc283873111de21143fd84010c6613f4208842f030640740ab8609001e195437786f5207a40ec2fc800c9023040c0be81568a27083403690390e9e410431581c106021d5481f8705206e141c39888eb11a220440f392a3080112ae0c992ec887b144c95d443b893e15b21f9c3cb0106145c207420da072100431983cb07ee13f42088ff9039202148e9840f03e207cc3aa8fa70b420c6c81f83f31d12083440c885110d610f421d84d70a3a158c2628331065e027402480e71eda12a40be92910d5629b480582b314fd0fce81c84010c6602140e481f3063613f420883cb081e16848e990370a3a10bc2a98563098a132c80e860907e6477c2f6865500a612aa50bc58b09ed22d600580d8801b189432c873111ce23bc47a8845116a1fec2e7800d02ad100681c902b0786285c02e91cd1d1201d403b8fa71ff218b43a78755206e410481f85050602100298bc6ef0ca910063828731080223aa8e6d02b09fa108c81b48c591ea231250bd02b09fa104481c87570e9e40dc8219041084610542818e89203a013404e819106623e9c28f85bf0b622fe450b8301239a3fe298ac4550ad912ae33a8492894f129c2ae84aaa62717fc26e871ca623027400b816c880323444328400a61f0364986c8f30fc9233e47488cea61708b42fd847325954c263d393078b3e16f295fc00b02a54a9607381f09073241c41c834a89fb40e427e805d257e021404180791ff23e9c744874f0eaa40dc820903f03060c0431585070e0a1cc447588ef11a221143eb87fb25494c16002808ca6071d8481d52bf89fa017481c902b257e01d403b8fa71ff218b43a78755206e410481f850525261c1418092b2a5c70604971530187461ea41df52ff820605f426c804302414afe81c902b1d121d5c3a7903720864104955850310be23cc44892bea5fb062426d853ca5ef4b7494a520fa41e023297ac8450ff54a062e183fca41f1f64422886907f70f0c1fd4c31a502054a27ed20f1d1240e427e83cb0c66110c20784ff0b421d5c3a78755206e410c820903f0e0a30c40c89299013a3fe4026804925ea18ac80e8f6d10b6215426c88a511ea23b444992f70e5930c682190371f4e14742a984c50b6e30c404e804d009240747b684d902fa29d2618c1931eda136c2d88c30a5f707248c452f9831a027227ed20f1d1240e481587570e9e1d5481b9043208240fc31485030e0a13f47d3819125323fe4038929310c2219c42f88f5114a23cc42a88ed11221cb497a809d088a407426b92f78f1e14e297ac031009a484c80e44fd8c520f0c037927910ce2294476873105fe0c047fc81c9239913e627c855309f94bce3e1871ca5e30e1412e52ef820613640ab853d0ff6211444c52ed80920272975c7450a3d4ba60c38f6ca5cf061c81b52e5830240da943c4ff0a064a1c0b852e380d60f0c28283ff24fa218c00588e90fd20352970c3c907e54b7e1fe92dd81b24b6e9378862a5b316340d452d78ac6157428c52a790aa23d403892a6a5ab010c26c810307ba055c42987f791e61fda969c5630a314b061e4805325814ace43392b30e614b4617982ed06d54b3e22a84a8a59b215426c88f511261502965c6590ce5455632c9154a5930be40a252c7850a472a962c5df2587178401752c189120fc2243c487090615b295dc5110ad94a5e81e92958c4e0ff2907d039252e170c2e385ef0e9e4104960903b0eae1d549079037208640fc7fc85ff00c6407494a86330c5e40ac81e92930a061dbc95d529583fa402c37a80630caa10fc81592930a06219c42f8863114a23cc47488ed0fa21fa4398872d05fe078c180876d0ede3e9c81e865b25294b062fc8755207d4afe0c592bd8b6214fa140c2810486029c11252bb90ce4acc39652b98e6a17b295bc73105fe07ca955c06525254aa62d28788a52f40e494b86050e9e1d5481b903f241e3fe403181fd20161bd4955901d255240ac31992ad887e1952954d2970e9e4104302920f1ff218ac0318755207e1c143ab9043206e4a4c28192a910ce18bc452903d11da1dbc39652ab80724ab490952a9a52e18143a7920f1ff207f480586f5208218ac03181c10eaa40fc3828757208640dc1e192930a062184433885f10c623d445288f311d222d447687d10fd2173c39687310cae1db43b782ff03c60c0481e8fa7252b1ae41458f3701b2000c046817703124a52907c755207e40dc82081c90c6a07cc8e982ff06623e9c0c192a920560f2c955901d087e103c90785a1250a)) (q (ReplayFast.packedGroup 6 0x3b477b87f900da01c47fc831900ea468c7b681a102d6043442a83231a9614642a881a9144d21563fc800d20560a3c0388ff9260a01b20f8c02f0bbe07c23efd30d10a500363ef9037001a05dc20192e9001e01b403a924a8fbf0034007806d00ea12ac9738f6c801b1f7c81b800f00da064403a8d4b001a0274255804d008e3db480e8ef709b210b40d08a7525b228c2409c075032202723fdc07503224c423efc7df1ff2206403647df801e1fe403680750806492c208800f206e110480e800d0c4607043fd8f6d11da216c0ff88a52016204c3ef81e700d24c823efc411001a003c220901d0bea188c81b8f6d11da216c45288c10c8e1aec26c885511ea224c2a0885711d21f7c0ff900b008609a44358f37001e03cc77b85b10142068482180af077a089c16447fb88060bfc036816f0ff301b40c8800e89d30384017426780ee072414281f084c309841a8826683e7155425441ed809a0f2c309852107e213b4274931482b3072495240a98d561bf2036d03700da003c0e48fa7015201bc81580770c824a0c0f840a99f4e06047d3800f00da217c820850703920a3c8c482ff00ee19040f882690152003494b8411088240749778f6d0092187c2fa81ed1e6e40f480581590ff21fec4688845117e23bc0f9503d801e03cc77b80a102b20354420c7f911a21faa0f6c28f0796003c036807703923e9c00682850522037c805903d005e1b1c080864703da055a054c06d001e0724147918905fe01dc32081f10796217c8208fa70a0e352c00681931eda49fc80e84410152103a036cfa7206e06047fc800d108248347d38ff910d63cdc007903700da40fc82080f30a0e3bdc05081590ff223443f580d6a41b3e9c7fc800d06024104420903f801e3e9c7fc806d051e4834220901d082240dc07987490e9a3bdc81f9043007e135c2d8921323021502435c00d10d62102938c6bd0c8d171e2a7834b0b8e228a906c00d108240dc007920d03263db4990810300da0a3c938800f24e61fe446887eb01e64cba906d037001e01b41478079001a0704420800f001a027402680f1203a3cdc216920ca52f0a3c938800f00f20034255809d1eda013480e927f878217d421692d4a4e30f2c00784ff0a0e49d4820520d8782003c00680310092011c7b68ef7020649fc938920d10a54a1e355870091db010c93f47e981ce03ea147c7e9206e4ba44768fa7020a003c03a828f001a40ac81b84210fd205dc31083c301e603c49438ef71e6e0ffc947c0a125d9486e2a8916b8aaa1292476d03703021fa2147c28f001a21060ff900a8db3183c96046c3874a45aa2e3c8af10810a3e7fc87e911da171c7b641f3801e217c82080770392003414790430ea640fc2f987050c8e1cc436382ff03e640f22e3c00f00ee05dc97293291f4d0a3e00780770392003436c86c30c8e40f42e3863b256d0a3603b81c9244618ec146828f264d23b697387e890bf01dc3f24815908a20523f4d297001e064c3f4800d205640dc2108621078623b47d3850507fe217c43288f311a222443fc853f0b620564947904291db003481590370842003c94b80490c420f0c03a8105250e0ffc42f88f3112214f426981470656468a3f4c00f1ff201dc006902b206e108494b86210fca4104281929310ce218c45288e9118223b43f493290a3e486c323932b201603c40798f37265f3bdc996c0a101ad486e00780770fca410400685c70be61cc481f82ff24354cae00780770392003415986c714de40f419781f38c7607ca994c31923454c9e0f99325861a0daa976c86311d21fa406b52bd834202c294bd037252e3fe47b6902b001e4bb47d3819125794bb600684210c420f0c28283ff10be219447988d111221fe429e881109b60c0497652bda05640dc94b8ff91eda003c6a592bd20821d343a49043207e136c992900b01e616fc77b85b1034229f496c8a34a64b07fc00652bd801a1084281929310be23cc448853d09b640fc3a992bd20854c8e22a8492a64303c479b531f8cb6453a94bcf6d001a40ac310800f00ee1f9482090370842140c949886710be219445288f311a2230447688910ff214f426d903f24360bfc18c88111f4d486e00780770fca41040e4800d03e618ec81e921b0d871b0c3b786470b8e1cb293dc86324de03728f0c10324f5469e2d191e09d1301dc04e486b81e2003a191c1c90646469a0f6c7f71171003e744800f00ca21ac815400f801a3a241008ff9001e20647d390370872060c0f6929708062912951c5a10a394a5e0f68e89001a08047fc800f010a1f94820903710323e9c0c18507149507b6744800d04023fe400781c906624622007ce89206e062c006902b0c420f0c744842503da13fc1ff886311d21fa442f88f30fa208047fc800f010201f428f8f37011a4c74001927d84d20362007c00d1d1208047fc81c9001e402c3f2851f06324a8a0f6c00d1d1240ac21282011ff20724007900b24fa0c6404091c503da3db494b803510be23cc3e8931f02ee023298fc00d1d1208047fc9305863205ba93ec00d1d1240ac212862107863e9c81b81830a0a0ffc42f88f30fa24c1493e531d83920c6c31f81eea63711542515319839207cc0f8830d05054c3e42f88f30fa202323f2c1c90fc94c0e454888791f6221a93fc3c10bea49fa976d0410e9240fa81dc3c32075) (q (ReplayFast.packedGroup 6 0x3cc42f81930392011c0bb800d094e45c445b863b1f4e4ac435582ff061a0cb499e810f00ce40dc99f8c051ede411482591e1203d4cfe982902ca67b3ea47d58fa10b5e1b6c61c533b87fe4ce64329337a35e14fa963d335090619843fd80f3001a22dc963930525eb4bd48225335890601e490688db11a21984006890701e64c148228ffb25eb07fc806527f9f563e7c0ff8fa089070034911800d090647768ee8f3508363ce28eec07911a2477293cd00d08364022241c193090546ee0e4863b256200bc169810e8907120c3308047001a23a430492e107e2162c8b888d38eaa13da241c6610db2011c3fd800d00f2402c46888db241a103c30d85d107e2120c254859d032605dc93c927f2376040c469904520aa16bc2838b5691a7019c2199047209641243678659060209d434b815325ea234a988c58f03514aae95591b69ebb02845f8c62125da0ff24b1c0d712c61ef693787bc8cc319843fd800d24463d747748f331e4e3ce45f88f3500de141499a8f3b001a488c9885335807e18848db928b07fd4c862c584f50ac6123a7aec00d1eba4a0c33092230ff6129c45b808f01f64a449638069260a40b497292db1ded3d760c9866126423d72999c5050a0e40d27aec00d24461fec45b8f5ca6630a1c7d3532f8b5e4cae2369329807e46dc25c932790fa215a990c00d0cc2488c3fd8079241a003448381931ebb3d740339305203e411498bcef925ca00fc3ef91b6a60b16bc59f4f5d9dda3ea47d58f5d25ce3e8c0508851007611b4955d1930161488e478807911a2488c80f8429208919863fd92ab0cc2003479c93051e764c4679c87fb1e4e4a0c79a8505261700342d788b718694c16793817717e24bbe79a806f0a0a18841ff8865235e16bc29f4bf19e4e01e480588db1e823cbc180850706622fc296cc3f107de184c27b4c379dda141477c4c058a0a0fec6028c3710ca0acc93488111ecd4aae9558193116e4b62974cef503423daa96cc00d0cc21fec04780fb094e4b6447a92c6a5b301a4006921b03524b6477b886324de4b942d78c35159a1414973ceed03423d72972d32d1df14b6677a92b71ed6068456652d591f603ea963cf9f1fee3fec2d7850518694b063079322a56f16bc81652ab8cc201e4906840f0ba201341f884550952167402692e1095640ac19b8b3f152a06d4595528380f22342330d2ab00f2008402692830c124b841f8858b0792129c31786550dce124c2b186610bda1c7c0c984f6a55703ec94188d10c124a9645284a6a5333ea420d8fa4a5070034941807911d14a0e006928311d14a5e22c91b0a52b351c6a4856ca50701343fd800d081e402c46d920d0ba24b841f884550952167425591bb24f240ac198927f25060c0482a843320954a0e5918a91164a06842958ef8a4ff3ea42198faaa4f33dc42198f6ea4eb11b41ed5273a5020f6a92cc7df01ad48be8178ff703fe4022914ceef08da3fd28cbd197205e10a480d52238866109c81051dfa3be3bda440c8811181483631c840ea3df01ac2d791ed8c421b6c1fe91dfa43e12fa8eecf3908663cea8ddcffb08663ff2828c6db0d9641428dbc46d23f9465e20e84132041237646e871ca313183c1f851718ab6158c252516b88ba00ba81ed03d2019458605b802ea08716241c581aca0831e8c2df503f8b1206a2474c8e9205a1074822503d8a06405a81bd21b079200bc05d845d07e20fbc25286130ab613da483d1f90b3a07ca47dc4a711eb0a1c479c63b23b123c6478902d0826407a478c4270836406a476cf6503423bba475c2ff02dd00463f9801091d310cc20d902e91b7190420748d18c66103a45bd1f90b3a45aa0f6c44103d922be0cc91608e6701bc39948ad86fe45c2452c62f262d228e360930a91430f0c93c42898de20a220e9c1bf03a5068e0cb81a287af0f041eb43d987820f621efc3c107bd079e0e081e687ff0f0c1ff4851885a23b2401c851100520fe457883e90eb22bc4564845915e21d23e2c8450f891fb642287ec8fc721143f147d9908a1f62433c8a510cd21ce46d8872902f236c40b482d91e220b241ec8fb10791efe47d87be90df23ec437489b920e226a419c9071065227e46888ea90132344404487d91d221f2403c8e9100d1f7647a87dc8f6b23cc3da45cf916e173a2a7c89f0a9d2276450854e9137226c2a7483f9146153a41ec89d0a9d0d2e41e834a907720fc1a547bf90760d2a008c7bf00211ef63de80108f6b1ed400847c58f8a0042815c19925b140760359294a0170f2c93a4ff988464aaa0efc1c703bd3e9e0e492229edb1d749174f378eb6496277bc0712451352e3ad91ec94eb0f248dd48ef8792477a459c08123a51e1e31a91dc821f066c08747118eba1c42112c1cb04491e063ad87808f0b1d6c3c246658eb61e1a0f7c1c903dd069e0cc81a6835306640d441af833206ba0eec1c703b907660e381d883b7071c0ed43ef87920fba1fac3c907e913463af8664881f0f2c20742d9839a0b621e7c3cf09a1075e0e381d690d70e0445943f187920fc21f6c3c907d90c8e0408322841b169410643f38c7a0fca42dc08125310a060e5828090ab01f496347f9874e47ba147c085232d01b61e491b6801f01ac0388f2e801b003c0368075001a40ac14780711ff21fe418c91a31eda40dc0c3800d20560a3c0358f37001e) (ReplayFast.packedGroup 6 0x3bb677685af08da12e27b9c5af0972150423684d91dd53bce22280f3265a3bca3edc14f01ae11142218411001a40b480d809b012203cc95b8ef5014211b43ed924b193530c62c385b691d3135498687f718611f6e77a803f1ed64ba426c80b123260f6206bc7db1e721f6c06b88e9029d3da6050925902b523a62088ffb205a01a477b886324de205607992e48fb7035c0a784470fb63cbc79d8f3511d2003c0a78411001a16bc40a8f270302141499d4f3da35e219240ac075001a01340a78411102929ce9498503267120562d783fd10c62194904887d235e22e425c858108be3cf430783f509a6150429c81870a063c9440a8f408fb7053c06b8447082200343ed8ffd1fee01ac31083fd10c62194904887d235e22e42c08fff0c1e01342d784b908be0fd426985410a7206040c385031f3e3d948018075102b0c748e247db829e035c2238411001a07040348815205e3bdc431886510d221f48d783c30b5e1f6c5398f731f5529ce03a80f31df602840b6924b02023dc401d87c4902b00340a784110ff620540268a7319363bdc431886510fa46bc25f84b90dae1b3c22f8f691ee70604282853e9ed33ed47d6860f07ea134c29c874d206d326e7d28181116e2932539c5af00192056026807501e6205477b886310ca21f48d785af097e12e436b86cf08be492c53985410a72061c2818f790e9a3dda539c4d307ea183c3098f7309b6416240ad24b1029220e1a881ac902b3bd405092b700d207049748f6b030e00ec44187e3102a117c237889120621504307891589a60fd23fec5f30c8d1f6e0bb804d0b5e12e429f854108be14142698fab07ea06343098f7109b6414a2c0c5f10d9e191a06bc14f0822003422080d71ffa3fec07985af1fea3bbc914932881af053c2208411001a035c79d8f391e6603cc9978ee881af053c220800d00d2035c822901f01e64c5a06bc069029e104400687db0ff603cc48a8a730222160477d80a108da16bc06b933509711606034932f1dda326c280c18109aa4c343fb80d701ba002c0f1815289ab16bc0c0880510f222440dd81b90972150429f83730b02068c23084d50a021ff27aec85710fa16bc25c4a7381e601a40e08f5d1f563dc45398efa9ebb24b49978eea922b01e4925891494630be4279491580f203cc03481c1146203cc48a4a3194623bea48ac9151dd624b62d7818714ed24561e080a102b600fc40a88528fb701a40a784410822003481087fb01e63bcc05087db1f4606042d780d70fd64c348d788790a7e12fc28386d7204e1d3481447db80f2492c03c80f31de63da401d80a100d207042d7818703421f8c22f846f2046220c40a87db10f202bc25f82270d761a22441c915207e24b23f1c4b901621f8c4414a3188da00fc05083c11462205426984d90fb63dc40588049033e47da518c3c1014211b440a8a3094e7010c050846d14e51ff644d87fc94ef4b344284a738782040c26c87b51463214c1ec48158f6a04040b647fb8136053a3efc4db0a8112f63f591af0a810cb606c87df07b1053e0a78077065a027402388db25a9056e01f91b6829f1fec0ad814f250612f41968f2714e63cd453b85090e9e3d020adc4bd065a1fec7ae815b001a0cb43fd84bd029e28c49778ef710d22054316806b148a30dc17f81e704de06048064faf8bfe0f720adc14f25061fec19684bd02b528c625e832d0ff628c47aecf9f148a06047fd4a318ff60cb425e814f2506056c035800d01e618b477b886110c621a48c5926f102a28c452284a70c5e229437785d3186e0bfc0f382690d72169439f83a70eae1e1261bcb3d02a22c72518ceed0142036413a8faf114a17bc3048fa3007e49d20add2991f49053e0a78f2f1e76056c0ff8f3082b7053c3fd8f27097a0cb4006815b1e6a28c4539c1811e7128c653b85051e71056e03c80f3095602747748f25009a3ccc0bc81a108da28c49888a72829f1fec25e814f02b649fc196922f148a06047fd806724f5056e19680f3029e12f494780672532056c7fe8f5d1ddd056e3fd832d097a053c94780f32532019c77b886310ca49bc93480d701ba002c05081e3186e056a94cca45030240b2947c0f3029e12f43fd8fa51f3e3bb4035928f1ded053e25e832d0ff6003403c809d006201340238049029d258e822850720a9230e8068507202d053e4618067148a2cf44b3814f12c602840bc8eea91873eac7d18eed25ce028423692aa8fdb1fb44615279836e2cfa911c34d06491ef63de80d8a3bb013430483f091d3188c316902e897b0cb400688e9097a4772474d223009a3a2225ec32d001a1fec98588e92446013430483f108be4a6403392a524f203ec36c933d08363fec823826f0daa12f42d9933f8eae413299ec067001a3fdc95b903104de1b5425ec0dd097a4cd63f68882a54b003495288e8a617488c02680790139198635591d889070e1c8a8432da66a0cb479a87fb1e4e3ce4282848326150cb6196808f0cc24b1e31a8c0586624ac2330c6610ff6120c99a80f3065a301403592c71ff649ee8068ef704de49ea963d2c700194bbe7d48f9f1f4216bc77b886310fa12fc36e87571f6930163a78c04a58f22dc982432da66a120c0bb87fb001a0cb47938f3b25de3ce28f0c509209540de7d485031f6530167d2902d26662cf2196d2c70ff6120c99a80770cc2)))) (q (q (ReplayFast.packedGroup 6 0x158c25441539176191a005c00f10be054c005806b00ee053c20885c50c6a216c82591d91f5209a43f545c5801e054c00580770b8a053a3f5c0dd25b6228236bc5610ad612922e2c06b001a0fdc2088447208a18841fe8863241221f445c8581208e183c2e2904d0dae23b22e2c00d0c4201ac1fe9209117216048238863119e21f41fb88fb201a1b6c32384bb0b8a117c3f590490cb61ba434147eb84e61a5a278c605080112f627883f482a7003c00583f7029e054c1e8844710b6217c03b800d0c6a4764134806b082216bc25e8fb3206e4a4c43291af0a72135c3aa8fb0897b141425e80dc82a700340a781530b5e003c005806b00ee104442f87eb0c6a111442d91d9204e3e8c134862925c51fae82a8a730302061c7d58f710632471225ec7eb235e3dca0a9c00b00d6053c208862107fa218c432887d235e00340a7841110fe003c42f814f00ee104400686db02a618ec47a92b1207a0c647b98fa082a70fdc25340db8bb61a0a06bc61d1229002e0a784bd01ae224c06d87ed1a92351c00686db0bea003c03b841110be40d430f8647117622e48c5930d0fee056c77a8047094e18ec7d3828d256209a417f83191f4a019c06a809f0006002c8fe815308be11ac0bc90311ed6096c0d280d0902b198c05282248fdb0034007814f0c821b6c2fa80770822206442f8fa923b2412c134861f01ba1fb432344bd801e12f440a902f0ff6216c42f8a76902b003c0a784430ff6206442f8fab12c6205225ec7fb029e003c00680db0db612f403b841110be40d430f88ea94ef3e940c09333149523ae00692b7097e326c43c887d0632233445e92b12386191c31d82690b8a1a5c81948e9a6663e9225ec00d01b61b6c0078077029e1044220864125f6476417f82690b5e12fc43d887910fa462c98688bd097a17d40ad88510c8e187c40c885f1f66357c033818111d112f606e88191f45037603380dc81b7053c06d84bd112740b42219044897b053c06d80d7001e003403b8411201a23d4079904911263be206dc00d029e003c03b841101b634f4804844308824bec807900705fe3ed449684bd24963e8407d8067030202ac47444bd82ee401c80785af1a7a3ed453b818d1f42019c7b488e881b700340a7800f00ee1fec07988eb0b5e036c8178445097a326a06dc0770822110c22086411df640848ec80a108da09a425c8879261a036a475c00f00ee03cc47a84a7001a053c007807711ea16bc20884410c82476413488eb1aa3187436284bf122b21e443e88cd117a1a5c2e2864691d740949958efc91271b14407c15b08da1f6a0ddd17f0c8d003e0dd8f39001a053c20881bb1e5e003c798880f1e6a224c2d791de91271b6c36e8f3b0eae3d0a407cf31088607fc79d45c3917a21f443f45019dda14e422f8914837706ec035800d0ff6003c0a784110a023fcc2e18ffd1ff616bc40784bf10f248241fd9293200614147cf831d02dd203e00686dd0eae40122e1c06b0822188436d83fd10c621f425f85af1ff51406006800f037601ac3fd814f08223bdc431926f0a0211142e1880e90ff16bc25f480fa01a401c2d7880f1f42141440ac1811495203e035807524963d9c0c388148a03053c20881bb1dee218c937806b0a02170e13780dc8a03003c806800f201e053c20881bb001a3bdc43291af10c621f41fb85af088e3bb425f804d08be1b3c36b90112032183c1fa84d30a721d3481e41e78bf6028401f822d0166464c1ed41bb8ff6003c0a78411001a079c7f98ff71ff616bc221807908823ff47fa86db097e21ec43c887f23164c3440488511eca492c7cf80670302037415381ba897b492c80d902d001a4adc7b588b71de647ea0f3c14f0ff612f4221902d001a4adc0f38fa50302293426ac7570b7d079e0a7800f0ff612f4221900904de003495b80750886111480d902d0822079c0c384d483cf079c26ad24b1ed5079e03481e6897b003c97a800f029e104491784410b8601a400684bd022203ec055850104de07fc6a88fab2042203c26a450180d234f47d08501200d203e98680dc897b16bc0348fb504de07fc7d590211ee2060406e84d90979170e006800f029e10443fd80750882492c2d780691f6a09bc0ff90211ee2061c0f3c4d90086150444988912316203c1ee85c311d6079a7dacfb5200d408e2c291f89f6b403c4968f669e6707fc8224ef3a43645c427a4eef88d647f2476c5b3097d1f6e99384ba81af40b4220901e801f053c06b84430fb63cbc79a800f0c5a23b2774c4d902fa14f2476c14f08863cd479c8411001a23b479385051ee63cf41ff48ed801a053c79c85af088a3ccc2218f35082201d447680f31dd200fc2368eef030e3bca777c0751dde1364779d24b1e493bbe2a0918107b13bb677b921f097123b60bb818d102a3c923edc14f01ae110c3ed8ff700d600347fd841111da3e7c28283fb1e7a3dca476c14f0fb6035c7fd84451fea00342d7809b082201d40798eef2452028401f924b11da1f8a40ac04309b2150444988912316482494083dc8fb7035c40a87da9dd713641ec4815829e104477b886324de01a440a800d029e01a42088ef710c649bc43e8865235e3bcc04d809101e63bac77685051ee716bc0c0853e9dd73bdc43291af10c621f42d784b908da3dcc0c3924b1dd53dce9258f729eef010c050846d2579) (ReplayFast.packedGroup 6 0x6e482d804b16fa0272565c6fd0c722b2a5bec1ff21260ca497d4acba286433405491d916fd1fee01d80790372416c025860b08861fec0ee4a85819212420f6c03b00f206e482d804b226a39347258411013a2a148a1860b250607742d09123084e43d403692e103da162c09c915a950b44d42199122823f057c087403b807644d48858a85228610840de90cd01da3d6c8f791228077047c0dc905b00963c8401d81dd07122b2a01dd13522162a148a184210c4200ec0dc905b0096185c30a90f5229600fc90988532412003c5be4acb823e06f48ba8a85228600ec0dc905b009643345658b7f83fe424a565c07723860ca404e4a85a21644d4542841b22452a160dc905b0096182c0ee803b150a3d6c03980ed013a3c8408f83890076442c0dc905b226a0bd40c88f9b034e3fbc28f81a10a0a2b2a542d10b1c9639340dc905b150a424c316804b007644d40de90cd04de4b8c5bec8131fdd2a1602580770fc529de30581da823f00ec88581b920b6012c0eb81db023e1fee19a809c823f06e482d860b2286188489a861721ea10540de90cd00ee01d403990931fde3d6c13792e28077442c01d80910372416c0258e4d1c96111c3f1860b2126077401d90f5082206e482d91350f760bd48a58f9b0bfe010c53b403ba26a448c01d8f5b00d616bc6a8403b888a450c31081bd219a448c36d81b920b6012c30b81db03ba0e241e48091082244d40768f2104c648ac3fd81010b5e22ec45c88bd0fe2482443e800f09823fbc22f810507ea3e6c2698187034200ec08f41b9837a43340dc8a85088a08148a14a85a26a357c89181b901da06f40e78261219a3c841148b7f16fa2a125bfc04d037a11042508b7f0c12477440292e096ff433489191490d96450c37e843316fd357e0de90cd1abe2a165428fee9dd713149204d5f9eb606e40269135029a019c89185af1aa2357c8a1860923ba4b842c58eeb0836442c9418eed898a4a8a775d1f92609357e0de8205219935460de90cd08221104222910b23da450a5bec14d226a442c28f850508362df2402c58b264506e66a88fef226a43d40c081bd219a07dc8498077040a450c31a92b105fe476413480450c06073c891842703723d6c0768f2104c212446af822908da026c5bd41b9a26a16bc213818101aa201442981b9159a0f74909819f1f36134c8a5819325910356033930d0fee4afc06a4d5fa1ea073c8668f2104c21244114846d14a935460de8a8521992b3626c83dc950b08140fb914310b6424a43fc6db2245202612a81d6900f141420d83fe8ffb012c13047fb80e606f486681ff040a424c82d828d0f7645248a586c70ff91f8e31a860b256247640ee86c303b51f8630b81dc87f70d6413141bda24644d41fd8411037a424c03b8433084e450c87a91cb0c6a182495743fb837a424c998914900ee03c47ad83fb221601ac80e886324de21f40798f210142448c06c82692396450c362887f2269140630b81da87f71fec89183fb0b5e44d21fdc3fb1f3606840788f5b224606f4849803b014202ac03b87e308be11b487a804d08820fbc46d902b24c62b320dec3fb1f3603c47ad8501226a03cc8918f21030e06842d7803b037a442c54288070fc220240dc480787f63e6c0798f21007603c47ad80a10342448c7bb80b121ea117c03691dd20b607ec8a141bd814201a477b886110c6477c3ee926f100e1aec05780d9037a089c13483ad0591333e12581da99371f044324bf18096075a280c5012245004602183c10206004497f4501882203c489a84330836109c8a1910b21ea01e4468860923ba22942d092ce87f744d40788f5b00920fec7f7818d17e2442c035807501e6448c79085af0836028493b850121264cc48a4901d10c649bc43e80d9097e09a436291cb2285140620d818d00ea012477b8eed10ca11b48d790f5088a450c92584ff03f6416c30b850097e301d407991231e4216bc04e8a85a2461044220844321ea4cac8a143fba2462a148a185af01e23d6c0a680f31e4202841fd910b00f2110c46885a10a3a154c2b191f909262cfc8ee842721e90fee033841b0a0a4bb41fd4a858b5e03c47ad818100ce10cc0798f2101422a145f8910a950b03c403c8c9b21264cc4320914923b21b1415f8a8508062d02542c07911b6026c4838a84993701e42558441092d29de26c92a707b9048e42c87f30342048a496c131071623ce2c79150892f448c87a849722691fee0798f20892f07fc0fd90cd20b6012c4968f9b05ea03cc07881d71e423d6c113803f014211b40ad9193016512462488555092d0bce0218eea82b319040ac42918cfe1bf2146c29111e5053e81b850523c1003e037903a8017002c007814f082229dc79a87fb19363c9c0378f390a0a217c7a088a110ca49a42538ccf199a01dc31d9331051a4ac417f88111e4a012417980fb030206940ab81010281352638292130e62227c42c4c9b801e01dc64d8a77094d326e31d91d294ef1fec00780770c82002c0a784431e763ce4208800d10323c9c0c091d904d229dc99886ab1e621b6c54185070fca3d0253bc00d1e7216bc6a88f3e865b028401f832c92c70284196c46d0659245601f846d11f712ec43d88792316482493948ed80d6407413992dc91d71b6c3629012912718fc8ec47ed8c8e1cc444f88be8fd7088c2f645c58ab6)) (q (ReplayFast.packedGroup 6 0x1bbc7cd832d0eae44d48a68189092e07748918335066616b42df91e6892f1d548a58d5f1f3644d426d803b1dc206243ab914d00b243d4726849710b102be01d8ee1015e424c29e81f910fe015482d4e4d80763b8401c8755226a484c8a54c339072206c11c487f8a7a02bc849803b1dc207e4100905b10fe450a5bfc035085e2b32565c61503b11fc630492ac8a7b3e6c29e9143015e424c01d82011dc11f7e30b8c328a7b00ec77080351eb6017c19687570eaa453489a914b0312136c04687d7092f46bc2a085ad224502be01d8ee11eb6017c05790cd092e1fc48a18b7f10b61d547f7914b0fbe3e6c0bd820320b61e1c208808d226a1f4c3eb84db231646bc29e92130a0a2b2a3efc7f1228602bc866803b1dc21f7c6afc05510fd2b2e87a843f22151fc601d8ee1015e082486647e3a3b21b0c95842fb80aa185417d81dc8ba7014c1f744fd8c2e01641fa44978d7600ec7708f5b015e433424b9143224613f42e987df8406416a2e9ce4d1c9600ec05787e300a203e227ec85b1fde2dfc01d8ee100be004c042910b083e080c82d87df0c1621fc0ee808d1f360b6c17b87d30faa040c8a587f110fa048425d84d309ba117c1fa90f4892f00ec1048ee0815f017431d8f5b00763b847268e4b050e47640f7801d002602bc3779143040e416c189830d15960dac11f8663044902be02e82870c764764042910b010207bc01d8ee100be13f42e986b90b4a0e9c3c28497015e450a24bc05d050e18ec8ec801303de00ec7708e4d1c96081c82d830d077a2b2c24b82c889fb0174143863b23b20204042801303de00ec7708e4d1c96357c8a1820720b60c4c18684fc9abf442c01d8ee100be02be0578fef221600ec7708b7f0eae0cc419791350a3e45342828183150629bc046879f266e1f5a057c03b1dc2104420c80af0ca9354617b81dc98670164970443b893610ea5bfc03b1dc200c401b803520b63e6c43fc60b10130bd40ee47fb8c060f6a179c45709a10a0e3198654815f182487a405da29200ec770805d006202bc8a1832d05063c840298051009e43d482d8f9b03f2080c3019093219a215442d8f5b1fde017c3fd808d0fa6462c5669134850702bc8a1803100763b8414190cd03fa080c849905b10b6016402a8fef21ea3e6c030817b011a1f5443e91230d9611b425d4283815e450c018801300763b84404909303f2416c02c805521ea3e6c4049093050600ec770806305e60232141c03b05063b82179c7d32316448c23682f32269202601d8ee110aa472c7ad826900be028440491cd0119202601d88091dc102be018801300763b841008209040e424c866905b00b2015402890f51f363c8421880af2216019443f8fef0632470c13482851eb6028497b487f80763b840bd80d4815f17d401d8ee10862081c82d8209219a08048498e4d1c9621fc40c86411eb63fbc98c805f02f60924178808d03b21f4c30a918b2576452a02ed14900ba3c8419680ae96fb18d419581ee865b44d401d8ee1086a448a057c03b1dc20cb405791430fbe416c0fc90931013216c0bf8fee8fbf182c0ee803b1dc20bd47cd8283831244d2057c03b1dc20cb40bb80331c9a392c1008209040e424c866905b0506007c042808100fa442c7f78f5b02f6028480e8f9b10c20bd43ee81d70282089c0cf80ae85072b2c98c85d103ba076c175823f05060dac18991c2865b00ec77080331c9a392c404910b065a3d6c02f808d0fa61f443ee930d0fbe450c1008209040e424c866905b010a190498c8acb84920bc40eb47df80763b84050805f0fbe416c0fc9093010a49f48e547df80763b84019860b03b6089c059845f0fbe43d423691228fbf10fc1f8432d80763b84019887f22860cb4866912310aa424c0fc806320b6023430587d703ba46bc17a82f71f36452c3ab9135229a16b43ef487f80fe00ec77082010412424c8eb90cc901300ec06a8ee089fb07740ed82f1092f08fc1b5432d80763b847268e4b03fa080c849905b00fa1f8a06ac62700ca00cc98783fc80bb00ec770805d20b607e48498203219a081c8a188551eb6017c42d8fef006e452406a860921ea05fc24b8269224610ac06e84fd0119035601d8ee110aa3d6c02f885b1fde18d48a4817f092e09a419692b105fe03543e8808d08224aba24bc85b1fde00ec770817f10aa472c042910b1eb600ec770805f2246107c24b47fb807605fc770432da29221547ad8085221600ec770885b1fde09a4891841f203a218c93780dc80bb00ec770805d212608040fe90cd2286092c53b405da2923934725832d219a0174891432d865a092c0ed92570ba2174c1759319050600740f7822506260daa02ec03b1dc2393472582092286182c3f1885b03ba0174042807d1fde0bd48858f5b1f36107c01a817b092f4c3c80e432d85e2202212ac87d097507b6444854e837318540ee403b807606e40f6909306564bea0f6c03b10fe11043fd914303da125a0dec5510a3906e601d887f088243d489a81b920b6012c0ee86152296135c3fd91430ba2075c0de90cd224607b403c8e4d1c9607fc849881925f647640ac8fef061a0c4c134821b1eb6019c1b58255065a3c8243fc7fb228607b401d80790372416c0259135037a433443f8b7d03ba185c30a90f522962b2c26b84ab09f230ca5bec1bd219a00ec03c87fb2286) (q (ReplayFast.packedGroup 6 0x2cac23f83a10dbe4abc336837f065e0cdc58e8a4505960abc0e8923105c620bc416881f11fa3b8411e52318222045408d8a9516760e1c91852678f4a466268bc47b0a9616d236fc78b0f1a1e645a18b3f065e0ccc19b859f161a29143c28f3b0e921cf49338b3b167a30dc38d85291fc511fe573837f15f6085415286df16860e8c956878b0f322cfc1978333066e167c23f8b1d161a29143c2868f0732078c98e873d24ce20ec61b8d16a55b2b9c336837f255a2bec336837f256d4aee08881a6a56f085415288ff103e08d40e892af86662c3236fcafb054a19b41bf878d0dbd3b863b4916f015615d454a8ee1167d3eae07382988dbf3eac34a86df255b1da48b78a95070e4ab236fc21511ee23fc412881f0f9609dc11a81fb0dbd4ab62b7857f035a031c59c52ab8f4e2cac0d98a95230f031c8c342bd87420af41df5279842a0a9411c51658ce215fc3b54fb38afe1512418c45509191e9e3d38b3f036a2a54418817709d22b9c1b8927916820ac43cf92ab1676163409991650352074405580c716723ecc2ba8545249a08f2955cae7167e2d043cf82b106e215c4336876911fa240c41687cf25560cd458652ab86e2074438d83b106820b92952c2cb24f71c6c8a4527989d22b9c955927915f60e5410a82a3106205dc3d38b3f036a459454a84e915ce1e740e883710762212440e88f9046602ac0d481330aea49d459d5279906205dc3d38b3f036a4aac8b28a9509d22b9c1b892a524f206a409985750f3a2cec156927aa4f320c40bb87a7167e06d49559165254a0afc16d8a9509d22b9c06380bf167215cc0eb82ad03a240342d8837124f14aae3d38b3f036a2a542748ae706e215442aa856f0b1e2ce4338879d0ed2240c3e79299251e2bea952c39707262d0c58e92a38f421aa48e8529986e20a8c905528f8d564a0607384a8a423044427047a7a4221e443cd8b430f4e2d02908c4e915ce47e42c38b390b122a54056856f06e2151447f8903103e1f3c9288b41056222b48f7c34307613ed634791ee90630eb47da8a45036e2cfc2748ae71062484494052838d1e1de293cd1730a8948469088b43072e0dc4158866d236e15fc91d8b38a42316248494831875a3ed452281b7167e16243c58791260e2d0a274c831075a13a47da8a4520b249e28f0c88909c5456622e91e0a04f19f433b85ec92d3025407f4965872e1dda274c83112d225942748b3f036a2a541c691a11e4a031459d856f034e04c41ba879d161a49d448187cf24220a7c15b920b15f513a62749041168513a6418879110620e5c274829f22b22cfc941837324a22d048fc9173204d4a0e8ac8b3f02ee20c454a88012342162459d916506de2ce42bc829f072e49ee8b99274a2b30a7c41881b5152a0e344008f25056e0b1459c856f15f62d04259869506ea3ecc8ac44e9906225a44b284e9167e06d493d44e989d24a069288b4089d325a44b284e924f72a54908c38d018a069c098812f024a490407a80e1242113a6418839706e606d459f84e9121223e48fc90278ade161c59c866b0ed113a64b489650b3a47e42a9927b0ef21dd42cc8729167a409c28e815f23ce03fc07d809509d149ee3478695120e039c57d4831965649ec54a8831167e06cc93fc337148920c693d8a9516560e142c182c10f620cbc1df8b1d06660d6458682cb1062408c59d527d87460e141608ff4a4f72cac1c28337058203140d380ff01f60124039809ca4eb0dec38d8766a4e71a548f8525985864c02920c38d018a069c092812f1e4a1554047802f2456414c07891b0a45f1a9c33252298b0e16e28f3c0c123cd487610d82b701ce1adc1d48298a3ef0acc1d851ef81ce241a8f6c6950ef1479e05c802ea3c303848d851d78aba124a230c46109bd474e30792e0907f20fc48051cda2e61d9a8e2c66b236f0ec48b38768860f1cac18351939e4e11d28aec30724661dda8a6c78b0b7d452e09c84f68f4f1e9c2df514986f63e943b351438c260fc289ac1ef051e1acc25351238c7607ba885c6a907520a5487ac07d053141661c69058a19b455c3bc50938b3e16e2832c4c9021d416e0fc9064a0b316247925053818a069c8298262a0ab412c12e505384ba04bc825c61103b940f633387689ed70e1415a8f6aa077131428d5037881617b2182c1e3060940d606281a6a067154c8fc502f80fa00ba814c69511a9409e20681630a3d20de4138836a04b240443a85b4a037015440450038cfe03241314ff787463fd63d283be9fdf020c8d148d591aa1de27daca95165606c45224fb3968219ac59c4fb18f1a19b48b78fafa49a08d241dc2cb03c620ec41382769f570e7457d483186f61c6c08e82e7106220b43e688fd03461dac055866704c53e9648282e69f47131427947ab87461eac1df4f9f827e45427cdc88909bd3dce15d8f6b87420efa7b4c72b0eed3d6e2cd85ba9e830ddc2bc80ad1e7f04740d14f3b8b0a16ea79ad17b0eed3cc631a81ee9e5f012c04e4f27908a2402792c0c503593c8612e8efd843e1a0a77dc05503ad3bce30581d89dc316248c24e4d874a4c9414e487fa43a0ffa2e3c60b0a7b012c0ed449788864a0a196c07b22b9041e26185c6815f041c16c405d89ba3eba01dc0af00ba00ec770828d212607e4196905a851b01f4146432d80ba00ec770820103fa450c8668d5f0c16) (ReplayFast.packedGroup 6 0x1b260cd819d258919860c4808c880319846cc885d18d2369c21780310032006c2fe860519463684903846d16d61b2437384008d93309c6d38d99078218142ac83610ace36cc32986c90ea21d2c6db84f30e2236ec2ff84d724261c142f6862513f6214c32b87b68d9336846d385610ab237042db85ad0d923112613cda11b4e18142b085590caa1bcc6e085b70b5a30a25c3c76f18592dae2b585610c5e18cc251485d8cc221746d34aa788260c1a52bc5db0d1521766cc804919ea328c2ac856709b213d46d0920708da109c04b8c268cc3016402680571a7e31a467a85610ace07e46b587e510b618d49588dbb1a360bfc0308da70a3a141c408926910ca3fe46ce843f11a117f61b2835304c64c642fe8daf194619846cc804d18d2015c67a8da70312016469f822f033215842b3820703f221746d58d6b0fca216c31a8dbb0a3a346c9588507154e295c5c3811d06522daa42ec04d18d2016469f80570ab2159c27b82070eaa36aa330c5fd194636bc98c80310bf619841178d3f009601546348cf51b4e10bc0c48b7f10ba1f64046806500c6017c6ce8d6b02b2334a552c615262d19862ac856b07a212542fe8ca31b5e0d4c1b2826308e62ba22fec5fd06a60d9413193190cc237645528c830096012468593290ab215ac24a8cbb1c1611b465f4aa58bfa0d4c1b28263154a08247164aa58406355c30581fd03b2360c31a832b2561198602c804d266e355a059c0a1016517f61a9836504c64c642fe8aa501fe325c1168199009a012433088cb19f6068404a8a2903ee08140bc8d6f1baa216c68e46618ab215ac02684950092012c1168473197e33bc67f86d5170a07dc678863b0cc132fe0cc9348992f15ac2ac8c55009a012c024849526524cd464b8ca70ab2159c65984f509b22e025b2c2031aa52a9604480fe83cf11cc0f348c9919246d41ed4a558eaa1c422fec36506b63eac2fe48cb919601640268c60919731b40258d428bfb32fc2fe88cb18c24cbc10491d90c6a354a465c5fd197e4cbc101820523b218d463f45fd997e17f464e820503ee32dc8e58c9e8bfb15642b59319009a12541a9836504c632fc9a09329009a1b042fe8d4308e62d945c28271268a34e22fec04d040a07dc2fe84731baa472c6b745fd83ee17f402486c10cb200c40cc8aa50ce62e1446587c7012a4d140e98a55022a33c29a0cd5b040a07dc9a34cbfa6320d4c1b282630ad6066c0cc8559033a470402a84952682377465f8d0d08e608b49a4c1a115494d1e6c391cb1c614d062ac856b033a066c8e084952632012c018835306ca098c9a08c5503fa327c8ec8635041232da9a0c6c1045a4d0423985fb11462d945c288c904e246d41ed934518ca10ac6bb5345a3b218d437e534198da07f46b791d90c6a08246ea53378406320a0f8c1c903e14ca699b932919754cde114822d1aad4c661a9836504c615ac2ac93191b5e328c9a084931a7e08bc99b846f1b414d0e0fc8c68a6830d4c1b2826326554cf62b0933987961292995c19b033a4ce298cd31906a60d94131932b0ad61564249933d193e07dc0ff8c9d14ee32da99ec19b033a08b499b933508de47046bb933b83ee003299cc1db038e175c0175337833606744c98995005d4cd699a846f08d6329a99accaf08e6372a999d32d088a4cbe99781f704063192997cd3903fa3182996d32d040a07fc69c532d9aa607dc6bf531986a60d94131932b033606746c19319005e071c996531986a60d94131932b1b064c64996c1f71aad4cae2b5819b0ab206740e4802f0792175c24a932b19764cb40ed8d56a65b0f246ec8229132a11b4705532b8ab215ac1e48495265615642b583c9092a08ac4ca932d194e11ac657532d879211cc2378dcaa657175c1e4932b045a265423981db1a854cae0ed8c9ca65308ac64e53198bae076a64dc50319364a4a98bc2f703b14c4633a867b0bd94c2e307860d09e54c1e0e581c90525307e1108298867b16542cb8c1e847b03340d74237847a0cf411b53058b2e2cda97bc2b107614bd6072840d094d4bbe34586fca57b1e6c95e52ed8af61c6c3b59215098614a427152e98e7e0e9c95fc5a50f09413e1b882a3257d3a3e747904f04023ffa482c90505d14b9e8e991aaa5cb0ea414dc73d0b461e1214bc29b06b20a5a971c5a102be147296ec13320552d0e1c58b42a5b7039c35582bf05314b563d0873d1e6d4b3639e820c8a8b15cc8128544a5930a8495fc21504714abe35492aea57b20fc3b452b7826613d2957c3a90cc94ab606381a8a55718fc0f7527f899a043a412c40d24a9206e412881aa46301f48e151e1854a085433780ad04713d6e10a81e304ed3b8697d84a6986f478447e4c3388ba46c25a1c131034d2d0630881da90070df47a0871b1006240c8b24b3f8afe1da259ec58923f12c7610a8c32961b0a94814470d8e1a02ba54ac839103608d2417c5a51a9520a680c90cf0f4f18440ec44e98e7e1e1216ec2dd03450c1e3d38b2b060e49fa23fc90505c90c1e23f8b4109d22b9c1bf87a716560cbc3d78333163a2c3491882cb03a20b8c414882d106623f41838b3f0aea06cc9558a9516720e1c163854526021e3c5a14307963a0b2c7708b390b0e20bc7ad8b43167a30dc1cd83069dc30dfc8b2871b1676161492e482f8b0e4c2236fc5851eb511fe2748ae70f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x10a47164e4380f201349a484410bb20fc26a8c6611906034c2b580ab0ac201dc2fe933109511986069856b015615843308d5123fe00f26a8c66101a615ac2b084a901a615ac2b0828726a612925fbcd5103ba0bd427b46619b0600cc02f80a101a615ac2b0936103fa07e46d78d571abe182c6858bf701b249bc3ea84a90c5e1bbc32a84110cc2387a5fbcd0b0ac20d6c2ac856703c609d472186ef0eae1d3c3aa8e4f0b6e1e1472384f71c3e16b426d8c51065e2fda9b0cd83040238b29a6c07301e217f29a3d32707b538f62b5856126c121462b58561268e4d344288e3d050a4d869a984a29c7b15642b088510dee4d342de86f5268e1aec16280f126ce4d842b581990ab24da465b8e3d1afe16cc0fc8d530c22076c02c8055091e3754683846d03422b429b4c4370402081c6c38c9f1a721874308931703b6362c02c85f31ade45fe323917f02b54d9e6328c7f18ea066c0ce8c7b08660c1c227845100fe47049b2c1fb18c14d8e0fd800ca6c3381c1008d7690a34d349a38850a6bf160c1c08768a6bb37040fe8d94a6b736cc0fe8d8690a300f403f8850a6b336ac2128d9ca6af10c421c8dd0927b06649ab893d122606dc4a3535792ba4d560d88916a6a702148ea5351903e212a9a7c7e50a3938c66ad82071c614d3699c93478dd603ec375803d00e603fa5f9cbf31ad608246bf4bf383fa08046d54baf975e30241538d6b03c62fca99cc56b0ac212a299ac021004618bc7745329807a4ca40728c58a653034c07a53198c764ca26f8c6050ca9371636389f897370c1c6e28b9b082e10b46f84dc59b8a37542108dd097372e6c6fa52ed8bae17640174b9b882a38624fac06b13e900f601e8b9b051a03ea6e5d339005d2e6e01e836506b64c644284b6b8796128a200c11b25d900f607f803d0bfa0d941a9835b0ab2372c200825d266a4d1c14a8851265a18145b584970886195493086f3077e2e6c9a5c2ad15bd2e6e2b5855913522e6c5d19349095e123c5ce5347807a10049a35335880200f499693350bfa00f407f840106a60d9412e932d16d618141ad885108860a9c15086550de60efc5725349833606741e4804d005d4d1e99693358bfa196c1a983650802097430293349287179c34544019b9606740cd91c10ad6156424781c701fe012c01785fd080215842ac8cb30b7216bc4bf4401833a066c0e3804b005e47043088401009606642ac85670f7637840ee82f519f613ec0d0894309b63742708c1c7009600ba6e5cd77195e03fc01e819b033215642b3819d03fe07dc703800d038e47040258d5f0f7600bc6e58cff1c2213ec26e81a112854cae025932aa68b039c07c53419bba343402e93171ca54cd637386849a1b356c6af8d0ca65307247745319a3aa056414c52df84ba1a22962c74f0a393ba630283610ace196c2f687550e9e1c4265fc6e70d05326e30280db0ca930b602e929b1a0527ee4fd8423083237424fdcdc5085e37c2226c44d060d27d605092de928b31c420b8c6c91db178c34548518ad6158425147c1814223b22fbc20518c1145e32d9224807b369c01e8dab1946066c0cc819d0f8217dc61688511b76145c68d89f501fe217c0c98d6b19ea06844fd802f079625142828d9c93f7071c65f49f5994600f46d587c11b4e17dc61688511b76145c2b085670a3621fe20183068a2f05dc0cd8191063a31a40ba803309fe145c6ce862100ca21fc04648519b56066c2b08567033a1ca4428833102ea14641e589fa90a31ca46d5819b0ac2159c0ce8d1b0a3a141c42889fb02ee0f241e58d991b3a11340378c9b0326136467a4851833606744f989f5005d17de3e08da7007a36ac2b0856710a235ac3f28dbb258a346c28e85f70822108446d8d9c8bef141c2fb8c6901320c1a2fbc5f7033606741038d3f238201546cc8cf516fe460477452c5833615842b38fab863205d440c85188f83369c01e8dab03361f040b6816b063a159c6169265060d1f066d3819b033a346c3e0892907923eac01781c91ad524a60cd85590ace06746cc8a3119ea13d426c817d125224940174a31833606642ac8567028628c40a04fab807a36ac0cd819d238232fe0fd8d3e985b10cc6d047c19b4e00f46d587c11ad621460fd82011a7e012c63447c19a3636ac616804d0092217c4288d9919ea36ec42c842d09b205f428387c0985b30b46ce8dab0ac2159c6348cbf19a71f9428e845111b532fe02c8c97840e34fa616c0311a3636ac3108421001e01bc430886923161f644288c6903060232428c04d009236644288cf48bef17d42fb8d9900b234fa614c1d504b9309e032806300c236746b588191a35202610388091a7d27ee01781c7039225be69f81fb1ad51006236896e807b328c2fe856b033615640ce8401007a00bc1e48d991b42123c2368da70bca18144fd86f30d0527ee6d085610ab237042db85ad140121766d383cb1b3a0f246cc85610ab2159c3aa874f1b6e13cc6dd851909ae140c504403d9b4e100436485fd0c0a15842ac885d18d200f46ce84430caa1bcc6e085b71b4216b44bd403d807a106c6d0403d90ba31a465181c71a7e00f420085fd0c0a27ec4298c271b32484c3aa8db6984f15642b384450eaa4b8425584f693f707246b580710c5a066c904800f25260ffc68d8dbb09fe0c740ba485d838e34fc0e481f91ad5) (ReplayFast.packedGroup 6 0x3c6a980371c32060c03085610ace1f9471c851d089a1f4404684110846236c6fa444d8a0e060c0309209261a1fdc7fc8df526a64bec134828505fe29ec45a8156806b066c2b0856701020c8c7d5400f840e3534330896f089a334c6778189087215ac2b0800f0026014c47a8c9d1c6203546a38cff26a5003e03082071a9a19844b7844d19a633bc0c48035079210e42b585610ab2159c68592950c424c3c0074cd38792353421c81c90ad6066c2b085590ace067402b8d0b005e4a5404086211a2a060c282800f10ca46bc8de844f23a511361038d4d087225bc2b08567089a021440c8cd29a4713640914ccd9b0e07e46ad4c839aca07e46ca49cf81ce03da4b7c9cf12de31fa5cdc04f01ed1f0e3e1931294f7338c1038ccc93eb34a41038d1493a3093434249cf939e35fc0fc8d52939f08041038d3892df4d94632493d8dea18d46f849298c2209640ed487f99ea13646cc46c9833606744e789d1005d19862b0856710fe0644494866103921f949a4851d258e026c46d8b9a8cc321fc0c885610ace24f433092c5092d1986494893d0796198443f89f50d9225bc04d8307084e10b470346c9925221fc0c881930ac215642b3860f009a110429086c909ee103c3a4851c927b24a449e86d693eb34ac6a6496f94f635ba49ec0ed01e200f2494c08f10ff15ac2b0892910fe24f4039807700f201d468c8d1b03fe34d249ec87f1252066c01e8047013a1b244fa896f088a28c4641816d02d60c7449e4c838ace156427a85610b72348c68e8d2719da16bc8fd496f92de22cc68a8d1b040a34a24fac259265521fe494819b195e27d468a807502da05ac18e80f310a2320c6a9800d1a863534219887e9a8715842b3851893eb350c079885113e9350e494856b0ac201cc03b807900ea34640fd8d359a524cd425649f593ea350a673c0f1094927d64948c8313ea34d46a88319063a03cc6578d2b1aae35dc04e8307009a339c2138a7a9aef07ec65b8d2b0ad615842ac8441091e16e46738a7b08da35ce2d78b489aaf159c6bf9265060e10cc6bb4d518ad615842b38d2903f6346499887e50a464a048ea4d35833615842b3816b1a5207ec68c87e525f6148a4fac0f3033605b46948c9903f6346499887e51a5e34cc31289f5266215ac2b091d519ff0a1425449f583924d2468e8d21082e0c1c67f826723b2332c13489f499ff025c3644c8383361d3c641849702da3484699856106b615643ab8d350f0a349c2dd85b10a0631343c68c4e995f012c4524c838ac2159c49e82830a3124f62b0856708861462494c929127a15842ac85b8927b011c024804d0ad6156404b8307091e24f46a88cff02f206646418cae9aa329342578a4685071bd43028282927b06040bc8d02925315ac2ac892901e2354404e80f31aae35cc428893d091e1a0c0cd819d25d924f62b08559269216e449e4d738ad6158416382c10d12481c22084a49aaf066c0ce85e50bce00ba6a8c0791252350e07886d69a5738640fd8d7a99cf35dc0fd8e069253350c6958ce7029a15842b3809d007a03b46a8896f0886146c5188607001607dc4948da69aa315ac0cd8561033a07246e54d2b99ce350c04e9349039234aa6a1c56b0ac248124b7d32d12dd34ae222933312df25bc6d54ce78ad6158430888a503b60964902803c9977176c3424c838342289a5a0c415060d29ee6a181fb1ba922961268b408c0f159c2ac84f50ac2053428d8d7b1ae635bc678850509b205f453d40b5816a382a2fec41907f902d62b585610c0e129405a8cbb19ce014c1e485fd1aae342c6c188a503ee36ba452c0b5197603cc64188a50c0e1b5a685c19b033a0724042802e99cf181c36b85fd0ab215ac24680b51976339c4528c8299cf0d941a98199033a011c079825f01a1229630385fd1aae15ac2b0820303f236bc6c1808511ea12a2303c0b51976342c2fe8d57016a32ec07693368bfb02d465d856b033606642ac819d00a217f46c1860723821234068824b1b5e339c07688a499cf02d465d819d00a215ac0cd8607038e4cf401746078c0e15ac2b084a5016a32ec6738d0b81de36ba673c073190617f40fe8d82914b07f464147d381a61292303c079190617f46c180b51976181c12581fd1b5d17f62b58561240617f2303c0510ad606642ac819d01a2140424645fd816a32ec02881c70ad6066c2b0819d005e0f2c25280b519760674028856b0336071c01783cb0ac20a3425140b58156181c67387d3016a17f46c147d39aa22294641856b0ab202ac2498411085601b46ec40b5914a320c03181e11aa200cc3038ce726c2357c68580b500fe01ec6fc8d2b02f602343e8920911421d3c72540b59aa2357c685860b114a320c019819b033a47046ec846d0342061404687d323161f7402e80b51c8e089c98b4d51914a320c6ab8d51040e38b22fec07d0bfa3846142807d11ea38f26a8c60719ce02ac6a88d8310aa01f401e4d519aae22940fc8c82914b181c67380ab269919860cd819d1c21181e303856b0ab202ac24986611906158406984a51c8637642368411088638b470f8f5d02b5181e2b585590156124c3308c830ac2034c2528e431bb211b403c85fd079612a46a88d8303360d4c1b08567033a393c01780490096342c6ab81fb1c5a22943038e4705fa13ec17084dd17a1393e2ec89ed114a)) (q (ReplayFast.packedGroup 6 0xb8409044bd80ae12f2226c5f124e10a0e24b85a10886182429091dd0b16131498a418f8b16115477540eb81921a0a043c0ed094900d60da8a26801f02d4007803501d62fcc0c7805f007a021401a80eb031e017c01e8bf300fa021a0c7c18f192e36aa0c7c20916c9021e075856b0ac2021c25640eb806a19849948c6918fe017c2fb40878cb600d41b0856717e618ec45980870412080c6fa8ce31a52354c1e180650c22017c01e8cb70046004c01980a1244a07740ed82f505ee089c683871102f6040c98e826901b21f9c93787dd0f72218c3ea80b30b9a17f4046845f1baa10440364087806a4d6468d8d9d1b56309c10386211a7e0ff4308805f10d200f465187d9002600cc046880902f633d201ac74f031e00d402f803d002618140ee86612652021c6dd81fd1b1e4cd431a832b01d5063e01a805f007a4cd401e80830ad6158403d84ac82470cac19a816e810f198401a805f265200f40438d1b193207f468c9335010a01f46978d211996349c21187c0810f021c1b0835b0c6a0c942b0862f0f1200d4302805f007a004c0ee8661265218d417b8d5f0c5e4d6c1b2835b052a18cc2ac85670c9a1d5c19984f723a64d744fd876f175d021e01a805f007a004c53b860503ba008c3309329038e15841ad855906c2159c28e87571abe4cd417b878509ee1c442f686770cf237c427e832b066a03ac9ad935d0ede021c03f860703fa0c046ce850917f9021e01e8407010d03ae1b2835b00fa0a640f7405f80a224a201ac661002200d4634885b0cc21d5c6488c5f0ac20d6c2ac85670e9e147463d8c8d0f0a141c02f86e718ea16dc64385ad0ede313a02fc66118f6141c3ab8c910ac215640758c74806b198400885610ace00d469f885b1a2a1d5c3a7851d1a9a3584283805f1a9a35942b08559001a03ae2db86dd0b5a313202fcd4d1aca15842ac8653001a16dc21a85ad186900d610180eb00be1d5c01a405f86ca0d6c98e90f50fc900d61ad856101d619946e08db310b6346c0df8635039218141b085671b7600d43aa86250ede36742918db70e220f0c28487050c02017a075c63503922174774405fa4b6287432b85ec806b37042b087551b76216c68d85590ace0f2c0428d0b007a369c28e8053009e368443f85070b5a16dc2798c4680234cbc6b593431a7d003e05a800f002200d4075812306b615843a7805f0d1e1e2437a8757190616c42ac8c83024615840c783370b76062c8f4418f8ab2320c2b085bb18a1048e6bd81f91a9903ae12688a5006e014437a92070d11017e37a86050ad615841ad855900be196c3178df10eae1e1435c86830d0a0a2c12984a5087e46aa02fc035002218146c38ccd1c4639540fc88a5049a00dc686803103b2377498b82db085e394c2269340806b15ac2b08e11095223d401193188023181433083610ace00440e48e11127a18d462c84110e9e216c3aa8757191a317c3888c9100ce00d417f92fb256207bc6388023266a09a431488a10bda321c43186570ede233c34c40358cc21d3c64680110eaa322438287571922216c62f893d0822384401a8085266a31c4643876f0e6500d694893388023198401a801118be317463d817d18ca15841ad83610ace1d3c28e8325191a0c04283819514cd0046330803518be319463d86f506ca15841ad83610ace1d3c28e8325191a18ac180850717f600443649335190e1e245fe8695172e03ac14e40118cc21d3c6468c7b0062015c6368011050500d63308c65006a198463d819b0e9e357c0c78c8d18c218ac02f82ff024631b45188011008a004c0b684ff05071d546a48c888247066c0cc80570656050202fc5610ace468c0b780830a3100d63308c7b0dea0d4c2b0835b0ab20d842b38c5d006a00dc630874f0eaa0bf464484f709b60b845ec875719221e143c68bda806f016445240358cc231b43aa80110cc231ec62e8043078231940e086f50c0a32242ff921310a6216446f874f191a18ac38293130f6e0b8432b89d118c100463308c7b082210541418c70801f02d4330819b001e073c30888a5049a01540289317002600c402c81d905b6004401a88cb18fe31ec62e8c890bea10b456684d910b21fcc8d788df25fe4c4c62f8705191a0c740b5817502ee46ca01ac035006e341c65b8e351baa062426c85ff02462dfa01bc20126ae327c6788d8b1ade4a6c0c48d22806b38641008d7a802302d40078611049a076416d9317114a016402a84f90062004c02881cf0cc215842b380351c221f9428e803700be00446718cdf199233ac66b93570f6a4a6a02fcd291a3a33b46938d331a6217d45bf84d90e0a4bca008c05f002238646e88d031c4e4d5c0bd92211859004600885071c72379468885f516fe1ed68c692fe802325d43da8d110022331a3dac4f90f6a343c67d84d7169d1ed60088cb71986329c9ab929b089b1c143e140118306017c05080111baa37849ab92fd23b6023201bc5610ace147401888cb18f6317462a8c5f18b232341e092ff09b2040c05080670a0e1fbc50387b4801f19844b7800f18fe00dc63d803518be1f9464685070ac2159c28e81c9033606740c08a4b12f20654017833100ae46a497d8945060d00de330896f1c22021436b400f8cc225bc01a89f5001e386422680851bea14142118d53006e060c030920e889b19844b7803513ea) (q (ReplayFast.packedGroup 6 0x4be09781a69c870e8c72151658942111a79fc1cd005600840b6832485b30b641b5457d86f215f479f514b832e2a728a4c1d11d2d44d62a992649aa343440f18d509f63163c0978fb0909f213c3ea50f586ea22d482dd1672415033e1c680cea09f0804836503783f63b423bdc39b0ef5394e08a8e52a05f085441d500384ea41b2173c36f05cd3ec606681a89f570dd43b44fa59f4a00927cfc737099614627b6c7370e82409a7b4c58d1dd51c2e266810f06c615b231ec63d0e151efe10a83770f7d00961bd876a802b005401281469ebb20743df82df0469321e8be865b1c9531163848726971b2e343358c86971b31145c64f278c221a0a792c73d25093bb639f8788993f0e9c64f4e39822a0de40cb8e3905c53ba63a392848e1f1c3c26682d89dc30b2c17241f38aa207ca76fc75d05ae0daa758c71b0af6046c8a4477b8b321dea74cc7130ed53956201844e9ca7046c56a4e4f86f629ea725c5d10d71391e0a88e2c9c870e141df4e3d8c6617b271cc82d069535866b08b9907362f0a71ac7a50f0938c61d3873f0f4a4afa716c39b0e5648d43ea4e2784ba387e308827c9c33097c0288e118c160772705c2d51c0f1c7c7b6427d8096077213cc27d068609e26fcc60b04c137d60b28eec98b318d462c4de58b06047493d4de197961e445f047e180b21f826eec7230bd93766131825f037301440dc4dd586e208d211cc3710471374632e84ac9b9711e47938fb29b831aac9674c458ce2311267dc4030b4233ea6ddc791171d36de0a88b569b673b8414b4daf87c2466a6d5c60d0d09369e4f28791144536760e581c9052908ee926823a8ef71cac3bd4d499a920a626ccc58b237d12de99384b69b2b1e445af423d8b1e0e2c11e4d8f8952129c22d9036827f1c942c6813e89d30e9c2744d8ba49a1daa09fc13f22b5361e0248142975f1e2c5d74d8380f605aa6a9c3a31aa535fe10a82329af70e6441c4d7788d61fea6b7c58b091935ae9a984a69ac30e641ce8bfe9ab70e745af42f38d360bca6abc5650aae13d26a9c7a90cc9350e6a1900f20b63ac26a1cd430402081c7f94d51a24641b26a6c8c71179352635a92b105250bbe1af82ef04bd351e12c81ae9a673aec83681f920310bae1c482eb1a65350e74181fb1d311c8631d86b885a3132c39b872105a1134681384d10bd90a7635b829c9a73155c50e4d359d4e3aec0ff8ede9a6709141b54d31871204ec06581a69a5f23dc695d1570fa934a603a816a9a4f100c691c5a1094533ae6758ea698db16846364309a4660c22690d12325561e0a68ec299052618ec68cc0772561344685e90b90d7a42ea687c59912e93436353870097b716345ed4d0b8d4e3272669c5a1074e1d1c6694d07a24633b2681c57f08de1da267fc58f264533ee8b8851a99e34aac14791c30102147a676c28f2462129a675ce9703f63b7a671c7a10cc90c260a8872b0611337e3cd8a1e99af0dd43b34cd38d4e1e22179c67505e5333e329844e999b19fc130422384461342636cc6d0a35332e201844899930d6413246658d4e1992663c5a5259d330e20184a6996f073463d4cb383d62362653c55123ad328e3af821f06d5327e3c5873f257d31c633682150469033e0678c70993b1e848e846658b4a199264cc4c524bd325e0cd82cf22d108f609d823c992348c489a4c8d8e0a1f0a447c88f0ce53226095813b005d2ff62c58bfc94430e5458147eb86be0d441b287ea85a30b4438847c38f86017250fca1f144217b2643c66d1705320e2bf858315a131fe39e91a689a3116c2684c7b859e00ba566c58b07c22b342794c758ca61bea638c58f035d31b62b184a298cb0a5462c829898c3014c22847eba2ee1fac1b54c5f87262c9262ec05114ed313e1ca8c4e98b301f49584c558ca61e843804c4f87262e62626c3c90796111a518ca3105f92dae1e68b6a986b4d8c8414c2d80a60fd2613c07723852ff61f0848c97f70bac1b54bf38af645b25edc13f035d1f9e2c687e6975f1cfc79b4b978e7e08325bfc71309f12d9640f904e967f01446674869871621a2586c8d714f52b362b1848c94f719ac59f4a678a02076c025845094630d7c13247158e2a4ad23a1c7390e8617b234ec69d0d4617b250ec38b22a1281e201844693f7168425446a58806147a34fc69f0d4a17b24fac39d161927461c08fb092f31ed4920491588262452090c041024125d61ce91ec8f7311543dc450f8b2a143a226c61d089910061bd8400928b1334971493d898a4ada494c2c52005035620f80d4900f01bc4034159810a056246fc04315991f561cd87d491b7167496748cf8b3a30c232bc5a50cad232e2c393228ff701143fd48b58af649d23f8c6330fe12296217929a80bb010c02e48a186fe459243fc38d1e4921a62c68f9e90c701bc450485da2e6480242cc387035512f630984bc8a0301642804809888a47723f9c08511b5077e02c81de8fdf01b436c825c8fcf45440d680a3233d1f562cc8f688fa3167c1d387848a2318f4288840e8f734b0424747b5818a2d0a399c0c725b91b7665a8cb30ad91b2616083be8a1f149428746998e4a452a330c2950532028c81746578d661cec3c046078e7a1e022fec05709d6474a2fbc58f035917361d486a90f05120639d92b886171204242856c86130c2c1a083088ac30cfc44e412189b6) (ReplayFast.packedGroup 6 0x95445e529f882e017263ecc77086631f2218c5f508624a7a9aec6391bed38f63af875d079638f29adc47307b54d669ac8dd3085238129acc42d086637329abc035149a4d3659981b115394d2e3a08518a69335e40388deca68f1d7c3ae81c70792185c2f645f98bf2135c23583d6a68717d42f98de29aef11ac2fd9347098112de6bb846b096d4d061158ef892cb1e5c4b2533d870e069a99cc4d70bfe1c7299bc5030c521cc2000c41308d617ec1fe800107b52e6e0248b9aa66b0e1416183be9c6b0e8c71a51b988aa46e2405c603101506e617b81b8a5f301d402492f8a65721f444a532984961402913c24b18b923263169226914711cc01f88c91145074e02281d2a58b0e1c8b6516b8ac615542794e478b1613ca405c80b07bd367603b91d89a8f032416082609a73156c2dd485d86de0ac4336885c8a274c2c341875f0a2533b61658e46990707440064843842a210c4ba4c37916a1c6c61b4c0380fa472a529d2c5094d1ac60eb81d90026174495840a7a6521e8435883bd0df20afc378832b014e02fc05b80ef071607cc8a8812b05ea129c1e592f310d233b40cc83ab22ee4a048b58407060e4cac8ed40a7871603dc0d692370756029a358d329066a1e843d787570656294c355912301fe031405f80c7102a03f425083ab10d234e422786b107de48c41834a538eae1d4c99486fd01fe031405f80b7018e017c29e80fd01ca300a175c19905d6155c6a346b194d6294c6a143658aea320a111c6b104450d4e1b2800f0cce0d4c131483b873220ea330cd9d0cc14af61ba92bca0a70e3482948fb882623ea999c07b249534e60cc82f51a720bc2601d1a90716322465b82fc94d74ccc601853314d54cce29b853114d9294e15382ad14a54cbe10281f721013b7e0cd8edea41f0bb49074935926a06cc48d532d954206cc528502f8b4240ba995c52b0a622d3a994c7af066a00d28d4c5d70bca1a2a85ecec108523b527a5ca4103662a427a3d0bd1e8e3d641388f4aa17b46a485e9062a64f0dfc3b35319836e245a98bca910faa2a828ffcb1b0faa2cda504d1ff12b9016e0ea805a824f14ac2988a08823f049c08f53139d5a07e4830530f8b2e16545ad52ff8c260fd297ec7f3094d45ae1e589fb081a45aa979c55f0ad212a2976c5a10a3512b62ad84aca5c7020c20752d38c8217b2963c05307e14b164fd840e97f712245fd52c386461462518c20703f24202268ca3107dd087e2f6821f09a14b063b488f9072e49d642483b09a8f0e2417a8d46a46349c476092751da93a7e9188ed503fe3a7a95fc5d1081d4ae62b1855509ed4ade0fb82031d3949ee0e3927aa537350c1788dad18d608046b652958abe15a42514bdb87162f6a948c43121b94a066449150a4e349c48728419220149ee0e5825ea4eb105c7645271884a10c486c526f8c221a2a920c7df092148d6333800e823f133408f523388e63c1a78bc22b04523c5a918c1fd04124222910d22114da14b460952218a6614945374a3180b228c2177c38905dd04ee1c5813b00a6069a907d00d20c607e475748ed8baa23b2176c2ed1d3e07dc74542ed840607f47fd40a78716066403f83cb034e06b4176855706d645dc0538c8883eb07d428c520395da19c45a340c3818600ba4a1c58b031e46ac21d840f07d61324961453d8bb2250a167c6110a79047e167811e94af174452b520182de043a8eac2f523a9224e03e8892a3ff06d449851fb869a1e228f6c09d23d7011c07d51e9802e0fd2648d0fb2222109476748938b4a324444983a70f11477659681b5152d40be96984a2806b00d452181b3152500d60db8034985b183c1f64bfb8c1e30b209acddd205d016e09a805a85e30bc45fd51dba3b647740fd82071d3d477674582011ff5476e8228ed503f24222518c38900a6015c51851d7888e183c34551d580da0bdc27c4c7ba2ee31ec1b551a984e609bc84550bd84ea42f22fbc0c70bed40be57c82a115c93c26784822f20192d8e53a845094a72d8c29b8a52860b0e641824fc1818a03fa6eec2a7269512b62b184ac9ac316542a2450b8b2a142a6a8c58d10fd352e38f8ddc9053115406491c690370e5c5af46c9962a206c1d188290d920e1c8c391950582466c3448b8d0746466469085a50f0a0a6c19b874f02de45f47e08fad03f63fa2364c81b07461b2440d91990b4a352c4148b5d0d1e452c54e8aef16062c941bc82af073240ba364c3850d9109de150827690534ba440dcb1516be20a41c38d51065e2d744148387230e3dcc6b08aef055e206a4e8c78d12e9206e5778b03164a2d240e8837713a20854337881a9eb70b048ca4e3986f646a26a8c0c50582069c8ca835904ba2b761318055209520a64148b1493a30abc34a8f5a84ef085413b482996be20a45ae89d1065e2c948f58f6b16060aa434a8d5090532d744e88828950f07441578f66905347ac4148aee93a30cbc14f82c105762d7419b8d6113a22b745c78a8717862ffc0e88215059638e24e8c9d1153940be577902f1649470628087a724ae12428dfc00b01ed206e40d8234a37b07441579018905307441579019105214043d3925709222e324e8caef1606074410a89d0a36725d48d4d17b14f5469e16587bea337495c77d81a6a31b19b4200517d9b6e2c9249ec58d127945b62c681ac9b6f36dc52651698196)))) (q (q (ReplayFast.packedGroup 6 0xf0c212824b1b4608240ff8c771af2217c70a8705089a22ec45c918b256a482402e800907fe218c80e8d0109fe349466e81932665112e0008e0d268601ac70485f50c4210942258cb10496368c10481ff0da231dc6bc885f0c76385445992191a49112e0008e0d044e4d0c0358e090bea0fdc21283670ad20d542af80ab007e11cc9ad826310ae4e0c8c88d79040231dc07880b319b903662fa84250ad2157c30a844b1b464e1c59f8e0d196211cc9ad8857118e2a94113936d1c1e4e0c6bc820101b1112e10480d98f7631da035c755000210949bb860b00d6000c70793871b46017c65887c119ba1d7c3ae81c701b218d403e92b10bda006c19581dc81b3000470993770c1601ac0018e0f0ebe1a0c3798e17270e368c3339343084a0d9c1ae85570eb615946bc829504e2357c68084fb09ba2ef45d589ab0ede4df2035c3f7252a0004706860b07ee1d7c1b3875d06aa071c31785ed003629dc03586ef0dda098c70b800103721d84709406b8ebe18bc2b4855f0eb60362000d34326ee0fdc212875f0ad21d742af875b038e4e2c000860b0c5e17b400d8a77000601ac06cc6b901ce1292035c36706aa1bbc131806b08d64de2035c6ef1b624e141468d8503fa03b464240038ebe32fa000d343000211ac23680031c5e017c65c400380064e2c9a1800108da4e32001d38b26860004235846d00061aec9bb8425270e38bc65e8b3f01de185467486692541000e9bb83f70ad2157c7938e2f197a31049c64001a7164d0c9bb83f7084a000479380031c5e01ac8af8dad0daa30ac22580ed122a32e2035cf271c5e17ec21286991b024e1407792a71971000e000937707ee1094001806b1856112c078938480d74e2c00080030d324ddc79383f70ad2157c3678d850402339c6424003a6ee0004793938b26860fdc212915f051a33440ad885310ae482443e8ef709761b3c6c24001a7164ddc2ff800100be4e1c65c87d319a23252000c5ff0d764e2c9a1842518b61bc49c78e2f1b5a32e40008ce5051a36040fe80ed190100062fd806b097623ec43d8879000623148c59209261a000406c85c9054219ca9c7d38b18b61bc42ff938d87ee15a42af84a519a30a34668938d1ada08240768c66a71b08040ff80ed18d5334665281ff1941316e2ff938b07ee15a42af870327064e343e98c5b01de328410080f118ad316e6688c95040203cc62d47d387ee15a42af87d2a71b0fdc2b4855f1972310607784a48bff1aec9c5934307ee10942b4855f0bfe4e0c6208e2f1b0217ec953d2a726b531069a1842522fd2456055836706aa0a7c13183f722fe38bc116844716f517fe9a186bb122a00fc9c59377084a18449c386e922fe36b471f85ff19ca0a346c045ffa6864ddc21285570eb615940fe8c810f76406c2ff8e3709f634241ed84dd10ae310443e878f098145fe31085f522fd2456035891499ab339466a81ff19a14e262b4855f27054de632989ee9e4f1d7c7934c8d85b632329a1d37707ee1d7c9a18dd70c164e249bc8ddaa7134d0c6eb8dcd07ee1d7c2b4855f0eb64e2435d86bf0daa377c6cd828b8c5e1ae414584a4a7134e249c5c3f725294e269c286672686375c3058dcd26ee1d7c1b3875d06aa071c31785ed0036076c9c48ca904c611bc3778a04a7134d0c6eb860b051a35c459f8d9b03fa03b4637538587ee457e2b4915ea68737349bb84250c424e1466c92a110ce23049a18d9b270e16046ed53878ebe1844126868aa687109410486db18de1eec9a18646a70b18846e68425270a366c10481ff0db631bc6b880730f761f949a18de70c8e22e490483f90a06374a9c2c3f701e231bc1008d71051a4a52950c06b25414e0e14684a4a70318bc94a537f9c42017c36e5225a44a4a529bec75f0eba071c30585ed0c62192c341803a8bff17d42ff8e36a6f70d542ab82f50326051407981aca6b700fc9ad53798d061b9c94a5365818a0512626c65318994a2617b8d570e4d36462818d908cd34d0c3109288886317d438286471176462c21883dd07ae19a46425219a512218a390c8bb08991a663af875b050e1c82212c4110d321094036921926ca107c20c8dcca6cb31dc2098c6ea4331a64208842500da4d946398dc7085637b2212c42526ee1f8420887df1abe48629bbc5690aae123c02f848ca433155c2b2872509ed1096212869926ca32046fb841f1c1110969b28699243231dc2128dec8d331a64039855f26ca15a42524df39ae207fc6cd46998822012c04e93650aae15946f987e10d321f7a9b7c433083637da6f9d36f26ee37cc2098e04a6ef109c20a8deca6df371c6e6841b1ba54dae1b3835503ae07743088262a6cb10449b2936f26d64dd49ac841126de4dac0258079013a155c2b286170fc2148409c87bb09ed4dd60258079013a4d8c1b3835506ba071c6eb85010c2e1f849a3852100da1ed49698639027203244948d811c66342465c93291b5a0a541388e090d960684559536fa6ca4d8c208936f1bae01b49949373a6c6071c30b92d326e336040fe8daca65315a42ab80372652124a9b7d365086e08046e681c70c2e4b4c6bc536d8cb21af4339536ba6c631f4640536998ce07fc63553679b5207fc6be5365a6ca0f449ac5365a6c638242138e1aa6c7071c3058e3ca6c300e477752d38ebe1d741e592d28cd319a400392b484ab) (ReplayFast.packedGroup 6 0x4dfa0f3c4250c3a002436285f50b86191a028c5570aca355c17d84f28087001c1e5800926ee10943af83670eba0d742ab8565038e38bc6eb8c8100be18449c38cb925a617b46d6846d1b0218e4719829504e22ea4204809b1c362ecc52e852901b213cc5d84007879600249bb875f0eba155c2b281c7000e01440218dd71c6611ac31c85ed0c2a38dc70d84f309ae386c2af85570b7211c2021c0431bbe071c3ae875f079618e42f686151bc6002436785f1084a155c2b28dd309e6079c6b886230c8e22fc8d781ff1b360024212937b19fa16bc26d81870a81079e0e3875d0ebe0f2c31c85ed0c2a374c6f180090d9e17c403c842525f60bfc40c87e51a3e379c30f87050a0e1fb2021c07900864d4c0f3843191ea0f7614292f283cf010c004846b03ce071c96986151c5200249bb855f0aae16e46b941e7838e010c96986150aca155c279800908d61b3c333937703ce1bf42258e2483cf10942b4855f0aae159414683d709ba135c6828da919c2079c36e819305ea4d9492b43d7a6a61aac61f42558abe159440c934e8087002423586cf0be2199c1e59377084a1d7c3ae85570aca071c02181c30c7217b430a82551ada36346be84f30bf2135c1258857187e172446387030f5e19cc1568c0a84ab188c0ff8db91b52092e31e85f8838736240ff8db4808700243678425008638940798cc1007e16bc6bb4043801211ac36785f107964ddc3af875d038e18e42f686150086041e6c685570aca13cc6be84d7187e1bc43b08d968087188c0e3875d0ebe0f2c31c85ed0c2a00242128043037647f2021c425008600fc0dd842507ae134c08384d70cd1041e9bd8d0480a300242128c8118de1b3c235805104aa1602028cc810c46187c6339039191d001e0048425000e3204637861d00a231ac0838c570c7a056a083c68f01de4bca028c009000e31bc23583c1190218742f886bf0d1e199c1e59377084a0d9c1ae83630aca0a7c08388a30dfa2edc62b8465052a014403f88190fca198406c810f191e322c17a84310e362f52003c0090d7e1a3c3339377084a0f742f88007053e1bf4125846b1146119407685ff196a18540e18cc488cb0a7c347836706ba0a649a98bb704e63352125c29f0d7e1a3c1b3835d049603b414c935303fe35c2125c29f0cce0d9c1aa8263195211bc1168b84800f0f7430e80090d7e19649bb8425049618542328007089a22e445e88cd10fa172c66c80ef195211bc25d45cb8d2e09a413a93531ae1001e212800926ee092c30a846507ba18742e584250012001c0e1918b02b619a60798cc48387070c2fc4007801211ac30e85f1084a38a400383d70c7b462c2e54007878218742f88659084a113445d918b0e2a001c77744658d7e1a3c33385570aca366c37e8db908d611946d4424b87ba012c00486bf0d1e199c1e59377084a1d7c3ae81c70bda076c2ff824b1b361bf42358405185517fe02581db044e17c400484250bfe32a4237844d1a9a4db22ffc04b03b6089c30e85f100121094235936d118a172e45d858087bb012c00486bf0cb2199c2128dd70bf611ac1ee8dad0b96076c59f82270bfe32e22e5c6151c6e00246eb846b0d7e1a3c33393770aae159470d84f309ae30fc37d84d70f5a11c62d78c3c87bb375c34793770aae159414f86fd1c360f7430a8e3708cb13cc225c4d7187d0f76212937718560a7c347835d038e4b4c5338d8111b209c45db41c58c3618bc31886351bfa38046ba86590e0a07043db41c3a3161c82083c26904e24d4c633406b83fe35d202ec2091b3d002600081c726ee37b49b18e0900123834308938725a6368c0ff8d78801300046f693631c1203647098009044e37342fa8c53084a01746bc92fb010a206417f831b1a4a3854382861f00d6383c47a8da30da2191c45c88e50e62141c702406b8c3e1c142fa83c10cb21af4226872f117622e43b98771118a462c95a88e526da070c00381c50e6211942388763020e0f7202ec0011bda4d8c70480d91c2600246e685f5078210940e0862300ba17442258e0f0cb2113445d92b50e0a1d84035444ba6c638242fa8425089622ec8c5935b1962092c0ff8da28897188c3af875b0c8e1aec36886b9056e368a02ed3631c12188c0e085f507820f2c212875f0ad21d741b4855f0aae071c31e901b0bda385468086390e0a01748aa8e0e81b31d7430a82fb251100260008ded26c638249bb8425001232c40a98e0d01b22a9470941538ebe49ba06ccdcd0bea4d6c8c588bb08e61c4c2ab85650ec2385c3a68e151c0a13cc30f84d70cd100260008ded26c638246e6842500be014492b8e0d03b60b6c30a8e1305ea34043e180090e0a1b34035ce150e9a385a004c5f500ba1f0c8c585cb02a5000621283f726ee4d0c000806b1c1218842fa80d91c26112c70680090dda32c492b82f51a024a7c8c588bb0f82368c36886468f830fdc2b4855f18811bb69bb9343000201ac70483f701b2384c22580091c1a188421286ed05ea3bea376c5f526b6462c45d84731c26155c2b28d0109f61374334cb810cda191a225c42500be18449c38da3041207fc63b8d790096217c80d936b1c2a32346804009844e4d0c000806b1c1217d42128e0d0896383c32c86bd001232c423985ff911e4d6a004c0011c1a01ac704844b1c1e19641fb93772686036470985f50c42)) (q (ReplayFast.packedGroup 6 0x3f2a06cc15b085206ea06ac313264902ce03b84aa810f0e1c15e406b86fe19b42ba876880bb0f2c3ef894300d9014626e8f7708da464442b83de808712bc8ee40098cb6392c3414003855240a2000c0031c0a00043f082db268e185c28084250aae159417b901b1c2613dc68084fd09b64ca46d1806b1c1217cc0048e0f0d8e0a4419a818714fd002631c863b0c6e37b49a480431c29001e3f087250fbd000e00480030002185c2ab85650f76001a004c0030002185c1e4875f0eba14849128008806f16e43d940098002185c0018521252a000427e932900124d9c000861709fa4ca4004803700ba406c04340378abe000430b80030a4215949a386370a3213f4994800900a2186c3f082db0a0210943dd803680bb000400184fd2652002426d87bb00b9021e67b81ff19e501766dc81ff1b1900de02e8e491b7219fc01b405d8be6017436d80370c8e19fc45c8dfb1b0a00ec9048071252501766cf8d6d1b7a016603880438e0a4a4c916871c806f1b6c62481ff1b2235d2004c00300a200049a387e10c2e14041e4855f06ba155c2b28009008611147178df71c36017c01b8cb90f76406c1758e3709ee342427e84db0cfe016402e86371c76146428181a115a501766c08dad06ce0d7414a8e330d9609c45dd40598ebe1d74912404380021f7c03680030c2e15943dd8058801300041e8844126e9000e02880010086021c001800926c64dcc01b8e2e801300049a38dfb1bee00dc31a8d9f03fa35d2001c0870002010c02880031bf600dc02e4003800200240e380010c2e4b4c3218003010f000402180510c2e071c6428c73006e4d8c059404381b20fdc3af800107921d7430b922500a200049a38087020e010c6d88dad00be18bc6528db501aa357c67b81891b51010e0009347010e041c0a9862f0085054e02881fd1b0236146c4805f194203546af8cf3031235f2083c3f727023202001c0030fc1021e32180010fc2000c9b4405180024d1c30b85690abe071c02880d900d6021c6408c6b0166128c31d81c2816731ac64092d30385021e00085010cce0d9c1aa80d904c602cc2b4855f010d02ce000850108820324036406b800202cc9a340518112199c000934700a203649b99381089e01aa06cc00100134ca400484fc81674d8c9c040518cce0144035c0010c2e15a42ab856500da1f7c24981b900b3406c50b40518c8602240009347080a113a004c0010c2e01642ab856517ed001e80d84f6800702241b3836906ba082494d4001800201449a980850862071c000805125a617bc0019363000e0024212806b1bae36b401c846b07b61b543ed406b838e000402892d30bde4bec001800700121094367806b26c2462c45d8209063636f430f864680d7001c1048d9a80a3001c000936300a24dc410082091ad90146001800126c6001c004842500a2375c01c85fb08d60f6c42b887d0eb612e425d85a70d761b4c71f83bd0f6501460038051040235c2028c00900061b3c0039377084a11ac9b0918b1176080406c85810c3a041c6c4404383fa3602001c007011200049b1845100024d8c00393770ad2000c9c38e2f040236149a98641010a23d41428a528007000c0009363000e071c6d68db1040218449698d6c800700049b183cb000e4ddc3ae81c7041207f47178d811e4e054c32090268003001c9bb8001000637dc0218dfb270e0172021c0011b8e000c6fb8009000e10942b4855f26c2462c10088bb1aea4e0c2268dfc8007001c0008dc7007202240049377084a1d7c3ae81c70c16000c6fd85fb08d60f6c42b88c70086089c0288dfd0c5e17b422489ee80a31afc96540438002371c00480031bf611ac0038039084a17ec1ed88530c160f043af875d038e3bcc53b801b0bda071417b8dfe800f00249bb8001084a071c003860b26c6371c02180031bf611ac94a875f0eba18bc2f693791409000e00093631b8e182c0049377084a1d7c3ae875b038e017c7938003195a1bcc6fe846d1c064de42f686310c962e1c70040438002001c9b180431b3e00249bb86bb0daa3c9c6fd4043800e00049b18c730b8e089c6e3860b00124ddc212875f0ad2157c3ad81c7270e2cfc6fd8cad0bf611ac9ad8857118e010c35d86bf051637f2021c75f0eba4b2c6fe862f0dde28142f640078012000421280071b8e31cc6fb80431bf611ac3678051195a1f6c0ad405181e600046fb8d9f00d64e2494a40438002371c2fa800926ee109402f93871e4e054c6568d9f0d76089c01f846d02b6215c8c59191117602cc66d806b051a37f430e8646800f4ddc0e38007008601446428611270e4b4c9b441c383fe319a028c3cb0ebe1d740e3807903ce0bec02881c31c42391431c85ed0c2a392426b83d7197a10242258db103fe36149a9885f1032095401d8d2d0a0e1aac624444b83ce070c1eb80f31979102600486db01e636c21ebc1e705f6070c71081c70eba1d7c1e58e450c7217b430a8e4909ae01442fa807900124ddc212875b007e11b40ad918b11760f5c35d86db0d7236c4250826911ea33a46c2806912c50f5e21286470c460f5c6c241c387964ddc3af875d038e18449c392d30bda18e40e142fb87961d7c3ae81c71bb6377c30886390bd9079e9bb81c703ce376c308938725a637ca0f3c61d00121b1421285f50c8e22ec8c5815b03ce15a42af85570aca) (q (ReplayFast.packedGroup 6 0x37ac3018e2b082a237c42992090862365c27d88c88863074c701844d1c7e38ac4058d130002359c0378deb0c06105446f885324121f1c64984d90aca155c27a885b09ba217c69b8431185d1f1e7fc874f1cb101be00d81d31c06113471f86090e9e3964314880b1a2600046b3875f0eba157c2b28e2b0a32140c3e3806f13e621942f692690c6a365c0fc8071192601344098d37060220423e3ce2b089a38fc304880b03a6380c2ab85650846324c02688d325c113ee3a78e590a0638aa26ec55f0aca216c28d406f91920ffc6cb806f10b634da226c1d31c06385c133c41d060d074e0008d670ad2074c71f820503f6081c6e18d9719264cc43f9864104ce27ea0e9c80b1a26113472c80011ace0d542ab83630aca18cc3aa8e5705fa0b8442b8deb09f613744dc8e3d0c0a394471587050c024ce4471864f0f8e2f6433681d290af006c68980011ace395c170836306aa0bf43af875d0aae159430485ed1c5613dc26d89b8889b11343a78e3e889b00046b388571926217c22648578002081c6b3480b803600046b3875f0eba202c649820703f238fc6cb81c90c6a17b43048deb1c2e210e2158306901715a42af920509551fb624985fd235517a62f48aee8fb7465c006423783a208da061c01b0176030a3e9c01b017e45823ddc01b173600bc05b81408f6f0ab41598b848dbb488436e45178036184428b47ab802e49aa239c7ab08e63c4c2358f0a88e711bc23990dc8f57444c78d846d21cd1b7660a8c1b0a5229c22fad1dd169117a654581b515c9179654581b31475049e1b791f68037049c00d45d784360adc14c44318a12396216cc4b504ab10c44ba40d98bea036200dc01b04aa0b644bf45bd81e2129a011c5570abe16f200dc33704aa25fc49a80230582006c2f285d7018a461c99e8683203609822efc59712e90c4e7a6900321a1006e19b802305861ebc011838504aa175c00d83bf06660d640ee831308cb031412e44098f1e3eca1e6cceb079707e4103909087930e7442141f18cda27d20e1c3a30f0500b607382968053194c38040238046095436e4023879a17942eb868b04aa25fc3db8023005a070c014402d8bd21192011c7b70386177c2eb802323521954014c7af0f55008e2f285d70d1610243db81c307960f2487f911f21c2446420b80230f76371485940238bae00b4011801b00520aec0f881db1869102633381c30fa610243d786fe8fa70b1c20447c3845e08a485947c19da607e484347bb838617942eb92ee8f6f0f241e584490386129c07681c3079648dc1e4844904aa25fc04d918512691b361b386cc8f570b1c37f4773801a4adc98947718af6130c08d8c368ec7080c0fb82051d411cc60d08f7e8e5f3c040fd8f1487bf14942da41c3838631341ef47218f5e021a38ad0190ddb415c0ff90048dcb081400646dd866e0c4a369c2c1070a1eaa366c00104bd1af604d80fc8bd312d42578a04838717942ef81c30d7217a41ef825512fe0f2c1e48449088e026c16c83870eae3dca2f4c3df07920f2c224809b04aa0c4a0e1c25512fe049c0e182d9923606dc4b041c3824e00b43d283a31c621d6c2f285e90052466449a8199070e46541608333044a0b62093c12703860c1a34bc1d1001519ce3ce8cd68b970ea42e54669a0be434c0fb90988cb3169435c84a68c7b1f2c31e464b818a03ea31ec6450dc918c606282c504c118761358838879b0f341e4858f018e123a2ffc0c717b517ee329809c8bf3074480845ef8d0a12422e5c6a9053117262c792ac8b8729ec33588ff10e611e22ddd015200207f4749458186ea4732293c37b22e622d225dc1fd1dc511c6329870288cb27bc25989f8889b07ec6cb444b8b2e2592218d1e30b69070e1e583c903850956928859d0bca177c1e583cd094a095407390410d71109615a918288131024502867113411026335866d13290f7e093830687b708140fb9088820f041c85342eba15240241178f04824f0f7c09382eb0eae0f6a1efc2eb084e10b420a812707961d5c87e41b98b1216ea093c2eb037210b41e58415084e049c87e41b985d60f6c093c01b004606e420882eb07960f2440984ab0eaa1d3c28f84f90b7e049a1edc3cb07920f6c86d843321ad0f6e210841b21bd0c4e49a897e85d706e420885d70046006c04e82eb066a0772175c4110372177c2eb83cb07920bac86c8313220219541ed90a70df203cc37a910524a243ec78784910b6611b450043db88220f2c175902d0036008c0dc809d0bbe0f2c01181f7180a41ea189c3cb05d60f2486c842921f50bae1e482eb0822175c2ef8655062606e420885df00460f341e483db01e21bbc52943dba15e104c84f43d7870a4962189c01b004606e4208809d0bbe0f2c1e48313082623c40fb8331256241ca189c5df004600340fb8c0520fd0bee1148f1a85ef081480f42eb85d6437420b911085d7107420990e4852349c42118439085e436a142c41508423b0a0dcc1b905090a2e022880a824f049c50c8527141d0a161e583c9050a3b0476484131d9d0a161e583c9050a107c21590d8850b0f2c1e490dd083243ea12ac59d16d506e60dc83cb0792079c75e841b1d7d079e21384151d8d06e621781b8838b160c8c9935e8387026c22441bb87060efa0dcc3cb079210d421190d682b71d8489c4153808e3182083d0bf0a12) (ReplayFast.packedGroup 6 0x23c40e38935123639bc73585330e3626fa49ac1c91cca062c7c0491b831607e47b748fb8392071c38d88fb1cdd245608e891291f73dd40fc8f8291e3491c46648e9830e062c7318e6d03f63992472c8e511d205fc0c28f6291d3239473581791cf923960c3818b0302398246fc115128108e647f8903103e1f3c8f78238919b2cf4466893103622572466c8cd122d23664f3878d13d1234e2f385d90d0a071c49d894911a624dc0e8905c91a719b449b48cd919a176400c833711b2234c2df8757118e1142469c8cd066e49444f385e10bb2234a46cd25113ce17842ec809b11a719544ec864513b2279c2ec80190b3a48ec34689db07e2277c25883d321bd23364a9925113020acc8a688cd0662255a466c3930a4e408c4b848c98b3648a2463c5c123f123164ce8fb3140522fe3c8879b144922f608b811b1275053e0a788e92059146e28c851b0e5205348ae48bb8b463c9245cc989123a045449b48a38cda24ba447c5e70bb21a1243dc9b70e3627f243cc07b0106486a148c3f103cf0a4491881e7050a3af22f8c00106ce1b3412e86e90be1217e2d0840324a915e62bc83d308f91186230889a8b6f167428e85530b6d215e20192ec8a2f086c14991750a2e0972074c21b017a03a461948558d661ab40284245848a095c1b54099933207444dd40938132024c01748538d061a1412991aa904f45c4932404f8146013c00d47d18e7e1f42384c65b0c7201421f2c709239e1c9a066c3e5019a123a408c4c30b2a14320b0c15d02c2030a405c5a508b61ab4254432d90c61424959401b80360cb23f5c01b2501087e00d821e8fcf006c65b47c7803631ea3a1c01b19111a7e00d8d4a8d3b006c7b646618036363a314c01b0d39185600d87ea8c0f006c3f345f180361982240c01b090117b600d90268b7b006c34f43fd80361d0a09bc01b026d0bd600d931084f3006c8cf42318036479a0adc01b12f1019600d91ba80bb006c9154051803617b2017c01b005d00c615f82c50d76445401891310dea44ac2de90490a0232bc02f90e91db23c74214820121164d4c8bf91028067168c30340318062199c16382bf058a3d64019912b0df61e2c2de90490a0208c2019c0ef01e23b6488a82c50d76389471186f910aa019489e908b00fe16cc0198411085643a4070805d0f8d00c688a82bf058a014489586f9227a00c476c806526a6422c0fc9049154a056a018d115058a0ff40184051a22a16f42f890490a0243a413c8ed901e6012c78e81db03ae00fc30a913900a20bd47cb4279885208049b0908b10a64d4c90492a1220508c6898911521d211ac8958429053e3d6407880ef1db2114478e849104022dec5d48c0104f208c41ca882710960ec22dec1fb040e422c76c93530b790ff637c913d0b664452032c6f9227a1aec15f85b32206019420f84bf23be21e484592090c6a07bc1fe8629063644ea019c85501de422c78e80331aee202a018c5bd0df20afc07893530b7e422c37a913103e6129c35d88571db220440fc90490a0229dc87480311aed215e8988e251c460a0c2e390e9106241242358b83045e03cc78e48118856202e87485010f8f07e482446e5857e0a5a34cc04d00f2110420785210c07063c1f8455f81de06b2249c4c3082b15ec61b43dd809a0fba1b1c6351a3101be032842314e500de2f28aee80130c1c0378415001200dc6d683bd1c1215a42af85570eb6386c213843526de375c6408079009a16e4249403780de105400483dd06c600dc30180f125e5124e3d984ab0dee03cc249461b8f7e212201bc0371b5a000430ccd4103f635b201bc55f0aae1d6c1de86f1006d180e63e8437087238121eec009082a01bc1ee86030de21a62301cdad1b4636a427dc433060d0f7620a8009060e13ec94a83dd26a513ee6d683639b4610cc6d44009882a01bc2ab8565001213ec026836323a60c1c30180b30ea613da301c001049600343018d548927124c30c424b840a092a1b1c4fb0ad2157c902800909f6013414f84310ad20d742ab83630aca204c255810f0c32124c06180ed260e2544150894c8c33155c2b292d88c0710cc6a744fb882a0004301820509f5180e6aa820918c511360ff8001040a34ea218c00106ce0d5412e86d90d99002620a800108623554004844d09f7080c640444d86ce0a7c1aa800104ba3554226824b83ee3602004c4150862375c70480011aaa092c14f806f0ad2155c3ad83070856320400484fb25e603b465c848f045211b457444fb8dd2321a004c36706ba039c14c86e9001110c600084310dc90026004800106ce15a41aa8557091e4b7a004c3670abe0d742b2800901da457c14987f310be206428e40098eb600246434431886213762148306889b006c02383630aca072405980771026043c8f340098eb60324004424b882a092c6eb8431800208146a2424b8aae15a42468415000210c4226861909ba13ec37284fb000210a41028d5d0496353a27dc01b00020d9c14f835504be1d7c3ae8d551c1208ac23586d516f62e144c984130dfa4d742f644dd8036155c2b4848d00020d9c14f835504be1d7c3ae861b0bda13746aa8e09045611ac4c944dd8392188c9ac8d7908d627b2226c75300dd10c60008d59040a38ba20ac75700dd074e0008d6d1a8207e4635406f8002359c0e98e03089a38fc4058d1300de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fee2c6827922b51ef697d92c28f03448c955878086431c0432d870283ab07543f3431f86420c7c1b5441388da104c3fd928b10c5028603380a10f792626169927e930b012497c802f021214724bfc6172035131e26391b892e319c46e54965857245d20b8c017002605c24b1c04b1d110c3618c830d021d258645a8a9892a7066c118835292971f8424849438b46250a4a3c7451be91f0e3e18f06904f1ed4829455d8aba209a408c525102109160008244819b163c066428588460a124a1c1651dd11856152861484970b1412545df8f26177a49fc5851f450d9e1ac83668fa31e8c3e8427d8c1609f2366c3550d9924ee0008d40927300046b3406b8f3201aa49bc3771eb919862d0866089a330b426847eb87161faa10fc629043d18561bf8c7085e30004178436786ce185236bc18f0dae06740cd840d018600bc1f59206926b0b543884931898a215a48ac5a11b8123361d187a505351bce0e489148be3006401589511ee60e842f888cc839b253414f81cd0de603ac1c481c703961194497c8f112811bce14f894d038e07340e5846524a22502125c0c91999073614f838524f6199c007892f12621bcc0e581cd04960ed41b54931853e071c1c2927b125e19fc2ec81c90032008419b87150ca6027418383f105da1dcc21a84271d8924be1c2829f01d524960e581cd0eb60e8c1b548d98e061d349324465871a119245fc8bf11b103ae2f385d90396071c12e80eb24f524864f387990b7e279248ec40f094d2316462895c8293006401581488e2b072438a891b20da07ec864491b83ee081484848fb923600420a4c14911f50b9e16582e6919b0e8415a891a904f158c24c85188e33100c4134253876e0d340e581c704a60994062835d928223344ae425384a61c642f385e105120d741ad85d9094e07cc07b869910a5245e0c8851c8e330edc1a680ef0396071c13287190bce176440086828e33179c2ec8683141248ec4bd47178f1e1f522e7c7190e2e173a48ac3311e7d237e010802b02d616da469c4b1060d233646283ad066a2332462d355126122f6394926491733f5c18090d491470b2c75846738aea19ca3dfcedb1fce05ec7cc47618726255a35cc27504e6418230cc36f06e226222ddc5970ef111fe7b18fe305c23ea21e4c3c9122a24921e4c8bd11be26e2008c33300222532136d157107209b43bc40118d7200441d083a30792271c2dd89b087930dfc35c88f1079200441d08761134a26b416581d108fe18623b0c6b911e2078c2dd89bf0f1e0a8400881c9076a41b235cc8f100220e841cf83a3038e26344eb89b3134e274c15081d10f1e0ed480c46198aea1e3c99345bb8392071c15081e303a23fca2b5c1d1054240621e4c5bb0ad615d400883a1073e0e8c1c881c9038e25344a9898512ae25441bf871b0b2e1e3c165821512e20f2430c88f70ed2199c35c877912121efc6b1822b1b7d1ae634786fe8c33455c41c87791b7e09c46c943c992a226144a685e70bc2176434286b913020f2434a866d1c8116ee1da801087930b2c1bf839106ba0d6c10a87bf079220e448488f70faa23140c78a1a8ad723c44bd448d83c60c0a008c01106aa0efc008844d8eae0eee0e481c7049618646d6424b8392071c226824b1aa90a562dd899d0cd6264a01ec99b0f322672008c295002200f41c1838707760cdc33388f1125e1c0c469403d929a004414a86670bb200640e58021039a009c1b583bf0ace15640cc856b007a034424683330ec21d4c451809b142e4b82451c1c703321d84010802b065e05ac45c87af114522e645c822b19de05e468a48b999ea05e468d4761803200ac0c981408cd307240e386688b7719c43368a0280230a540088917070e0e0c00c802b0ec20cdc0a081ff91e207240e385bb0eaa350c3b18e9f03fe061c49585b10e291d8648e833711721d840e481c7126a248469982e11271247600c802b066e23c40a08937123924e674b81fd200924de0e387611ef208ac7c64935926a08ac0c28e96926b061475d4917877e00460e481cb039a071c1dd801106d50a560079177126e0eec19b8294922707240e381fd04123ff43738ffe8b7716ec49a906903f23ada14ac38311e200ac1c380190706050448e891311a60a544df892b128e074408a81fe852b07240e3893b1a8607441508715122e07240e589390f1e0a54354894a92270e0c1c3891d005600640a081c711a6194c48989bf1256251c4fb81d1022a022c7314913838e24ec0e88917127e244c04585371d15245e0d989169277250c49d4937801e45dc1c383830776258c497c019004223c419b809d0ca6234e46989611275234e48e802b003205042f385e10bb217ac0e388d31256251c50f8115150d234e49781b312921e64469492f838e24bc3cc91bc923b247449b4963801e45dc1c183870776258c4b2893711e20cdc48ec99b036624724bccf331ff507fe0e481c703fd25960e480190056071c478833702822594495894703a204540ffcf671eca07fc7b84965838e074438a85b300191c560e481c70e29258e1c38383127623c419b8961937e250e0d989209237072c0e6838524f648d41b548fb8bb217ac393891b11f6254a4a0ca0912f5246e48d891511e20cdc4a0893b137e06d44da4941866e04745048946926b080c0fb8ea4922b2454490491b917a) (ReplayFast.packedGroup 6 0xb1c1628253004e1e2c2f385d90d161214244803d24ba268201ec455004200ac2f5875b0b4a199479b89b309460d6c21d843d049e1442011c253004e176400c829d00460b1c01e83b313424b844d980ef100900f601182c7053a094c01385d900320ecc1f84023853a009c3c5829f05120a2c15d82c1105e26b401e868f045e008c1b683830d921e6497489af1292270c4ea8215032e20ea117c027053a0a2414585a50eb60aec12985e100420edc99180f301de08bc3f883b907c2233420743b98bb2072400c802b0bd6071c970885f079e25bc24343b7804e0a74144828b07460ee44dc43b38f1626843538c74853b094c013878b0bb200642e0925c84a70a74928829d058e094c013878b13421a9c1aecf370e9e1bea14ec253004e1e2c14e8455119e02644188d6f09220a54145855901e624941c186c902921e64508429d84a6009c14a83b900450a563c585bf0511008e013878b05820a5405a89250516008c1d99176851726ec2f385e10bb217ac511878d143d0a262f385e10bb217ac4ec8cdf13c9094e12982c50582009c3c585e70bc217642f5828b0d0627642c38cdf1241094e129853d09160a2c16382888517179c2ec88528513031c013878b13b5094e013878b0bce176429e88cf23561a1416389e6849f47d41e7422f8bce178432c92548133031c67f4027813208bc01380f104a60ef41448412804f08bc04c802705160ef412780e706ba416416442898eb60a7414489c705910d76073828906ba0e1c4dc918486bb26ac164428b84a608ba144c3b70515094e1de835c849f026411780f7004f006401383bd096e25042ce82532476034412789b923f1094e07785e70bc20064013825305124b3c06844b7877a03bc06282c9053a104e59e87b28517094c164422f845e0b0420980c50515104e209822f0582200414544138132179c2ec8683045e071c0e5826507122694160892e851716fc4a0422f8132179c2f085d9004200ac11780f101e612dc14586550136110c222921b23561a1c3a7871902da0a548928f2321ee443401d84131fe10a2e25b85e70bb20a2c37785ef0aae1a62377c5e70bb2154434cc68526450a2e2f385d90d0e0a2a2f7c5e10bb2495444793230922156434c44b78bce176400c81c71aca002c49c84b720ae1bbc42f818f25c217ba377c1c7001a179c2ec868720ba27bc3678a02896f071c00585e10bb219543a78718845f176404c85e70d0a08bc4a6866d130108be0e481c7212a41740fc8ee281330a7c0e482bf058a27a446d89df013203cc4f6894d12a226fc10a896b0ce227dc0fc9094813327a407b88db131e277c4f989e9058e0b1435d85d9003217ac0e389f90dde02642c6921b07ea08bc393828b13de21ec82f428b851607ec88e8f1f13264512145c1c913f508be0e480190042071c16d8b43071602740d3840305f2002c14581fb210e42547819077211a08bc84c428ba23a3c7c8a290f1225e451c117c46f045e135c1454099833206b40d48355096e06b41c581a903920064010802b038e12ac0c988af0672111c25e8759063a2674005809913fa07ec8978fed0a0a44224fed08d1f8a141483e44b78bc217640e48021038e1a6425584110806002c4fe9087212a41dc25b908c93fb07ec88e914521e244bc25bc5af096d27e601081f3094e1bec0d489f5888612aa4f9c2c50a79277e4c7819913d217842ec8455018e163c991848f0dd627b49798699094d263e4c788db058e276e4678940931f009c162801901a2276c46d89e90392071c7818eff03f63c7c37781f3131d276e01382c50032034446d89e9058e17842ec81c701ee276c2ab855903e6486c37786eb0d3227f435d89df03f644744fa914493bf07248439095212241dc5048429096d276e46d82c724ba250246dc9e90de207cc46d84a701e6263c0d492f30bb217840cc86990b8a006401589db013622bc3a984f293b7008425549a98762212447c89de931f0b1c8fc894091b727a437882c701ee263c06388db1281263e05582c7058a0afc14f898f06ea25344b589df0ce208e24c7c9a9131e276c10a837f0ce2493c7d949e993e603bc07882c7038e27b44f489f913fb27bc4b549f9858e03bc07889ed13d227cc16281c913f227ee84a90871e06264e117846f132527e616380ef01e227b44f489f303f2396c7698ee313eb11bc4b549f38dee27cc07782c7058a0afc14f89e906ea254482d89de93e703bc07882c7058a0afc14f89a9131e08544f689e913b627cc4fa89f786fe3ecc3388fae93eb07444da80a70f5a27924f9c1c9038e27bc4f981f9212a08bc78149f39cb608bc77149ef801a3bfc237905c93db07240e386f70dea0f361e68ceb200a080482b49e991964c8c4f3c58f1281277e4b58fb312990a760e481cb07520a724ecc79d0f32279a4e3c199071a45da4dfc1c9038e33ac7538e5f0dde09d477249a19342369a4ddc7990f1e28924dcc5570ab245da4dbc68f219926ce3538cc6936315d481288b4935b06641c3892493570e340cc87b30eb6094c8bb49a7866623c24d2c1cb038e0e3413249a18f3a1e3c4f4498d857e26323fdc69f0ff526763a48745098a04fc92f8338933714044ccc05509f1265609b91a2931b1aac43185a101ce131414b898d25f61ef481d498d852e1d14459928490c713142d0840b2695)) (q (ReplayFast.packedGroup 6 0x31e2315c5f102f20f0c31585c18ae20f041e383c302fe06142e088108c5737bc2208c788a4301e495f8520882701e490641798ae216641e083c70c56104c44281788cb315c41e083c7267a04443c784e1260616d22f8c1c507820f144be8933130e16540db857112be461c4b686690cb211d4338866b0be119660e2897d09661962334c3c1078e0f0c436887111162224286817982f21382330c2c7232919666a989828c570f1c1e28599113518a62bd84e08be3260c1eb894e838b2cf40e245eb87820f142bf91931f6507162f88933247617ac2df896d060e1e2c0e24413878e0f0c209461988aa3bac262819d033618340b1840d2075183609b802b07d613d2303c3c1078e22d438d92168bdb0f041e285ec838b19ac1e083c5096207122f5c3c7078a17ac2f89041130e16fc91d896d0afe19ac8fc85530b1224cc0d8819712324af404d859912ee17ee20192650e96113a2f8d251130517be20188b68bdb0dd42bf866b0f36464c53d45eba48e257a209c413111a14322f3cfb30ce2178647f887308f9176638987690cce2b322e0c88d110e13822dec40325ae349a2dcc5890b7116b639e92648a9f026c0ca453d9a4e1df493245118e8e147a25bc09b01ed122e335935e890f3e6c2a7448586360a1c3c443db87b625e2240c961151d10f6431858d0332100c21e444d90c616842c68199098a1464932843d881a0024775845b08ba0042209c3c5078e20f21fec65308a10f261c680c512c90eee03f88d0877308c444191b0876f3c5c3e143b5824a08c2021c043060d0ece03c89f4873f0dc497b43838b124c220b8c17110250cb60158141028e02f48b6431380aa384217cc57b2549070e3d281c285eb12cc46b42ed8cb6374215ec60d0cba00ba008c0110ff50a560088994851700444c242898022254a13cc0110dad013e008804e81270044049416180220582129c0110e11093e0088854846300443e9421f80221eea061c0110185006e008801a8407004471e41ff80221faa0edc011043d074e0088742839b004434f41cb80221a720e4c0110cc1071e008862883730044303416d802212020adc0110bd9052600885bc828700441fe4137802204da075c01105e90166008827880a3004411840418022056a017c01100a100ae008802e804f09140ed402387520e9c0f74011804600444628b3d04a5004619a802300221e2c015802712b9008e0088023089a0162015c0110eae00ac4da80110ea6010401181c9038e350c0a4819101d60b843a683311fe63e8480b8301139503ae01181c9038e405483481fb218d01660088023076a23ea020c011004607240e38193008100ae00880230392071c01580418eae350a015c3ad11e225040c9833100221e2c01181cb038e1d842e484650c3226a2013c2ad039900861018ea6803307f474b4011804e0cdc07580410046009c008838524f6199c007892507060064010802b038e05b4145832f028606e404e805901da0af40b5895103c6074c67d800a83a7072410283db21023efc2d68181125506e6011802700220e1493d8667001e2494020816d051603ac1c181c90032072c01581c708ca0ccc3b9814103fe1c4c0dc86530db20bb427c85ad052906e6011802700220e1493d8667001e2494020828b057a0cbc0a180eb0392071c3b1870112a2244c0f18e8082db269c013414393ae1e3c4e940eb804e0cdc0208023004e00441c281c9004200ac0a183bb11f603ac1cf85f102d616fc4ab81e320c2418c7db85b3030229320a4c0230392071c7b38f7b03f63e220a1c0410046009c008838524f6199c00789250286269c1454143804e008c02c80110396071c2328021004607240e988fb00560e7c0b58011070a49ec1c180190eaa1d3c32983330db2050427c83c902920ecc4e64059803200842fd40418046009c008838524f6089c1c181c9038e073438a8d3301d603b42f886e70625009e4ae8027055a0ebc0e6402782da010402c8027049e0a2439e802711e20cd446f405982da010401185e10bb2072400c802b038e06e40a188bf0e2a34cc02c87550caa11140a081470b1a3e8a0dcc04106620cd412788f11341050e01181430e2a49444d0414382da010401181c90032008401581c70ca612ac69989a10b361b7c0dc814282db05b402082f9049e0cd4478828885f305b402080190056093c144902323f216240a14289804626841448f370e9e34320b6c04100460724010802b038e0bfc013833102da0cac47889a120da1c546998fd70eaa1d3c25584430cd2435420890ad0c561c14196424f804607240e38d3300b2064c19c405985f20b6c01181c90042071c80c906d0e2a34cc3a786690c0212ac222844321aa430420890a3215a135c02c40418b7e093c02041218eaa4052020c0230392006401081c71f1a406438a8d3300821d543a7866921aa430417084db0c021c1438e88e311c21fd48da83b7013a204c0bb8fd7020604821dbc411088a484c85143b3804607247bd8f8b06023d7a13dc39d04f5094e129895c804f0e9c01343838046072c0e392f1002107e67478383211e07e476e4383840e07ec75141e783ce0c1a14ec3ab0f8d0a560a48a0a84a74c644bd424f92ba1e744bd422f871617da01ec1e31f89009e3fc873f0de5008e2f385d9004e008c01e868505820a5201ec0230dd6) (q (ReplayFast.packedGroup 6 0x1fee03c851e8feb12bc8f947f18d5231fa3f5c15f00551f4e3c78a508f8b1e3c3e1c79916c11eee3cc8b348f53165c45a89b111ee14c48ab877d8b7a0c1a3b2c25d04c2181477e47618a9210523a3c78f0f322a223a1c8f714d6455c2de40218042401239bc01f0026051a0e1c16d0d42070a38ec2d30649032e065802a8e2b0ad410d8385084a0974308901b09b51b8e1c691688d3f2c4c38d8b4e8d271a7c349861f0dc51c2692688ac84f71a5413d46f3a2f622d2124c1e3210d08fe11f824906d5042608488968ddf1d748e446d7821e00aa2e7c39716b504c636b85ce814304c405045cf8262173a36bc1310f891a7e098925a804b15ec38d80248d3b161c849469986fe2fca32cc3e107f9151e47c8fab0eca151c49b464b8602082a315c2cb060918a61ce91a68bb317643b345618f42158230cc7a51ed5145e1c38ff6848b45d412e851705aa0912303d16f22ce0e7a2f8d05b14f517b61c38ff48bd71ec446745e18ca623422b0cf370d4e1cd432b815b03b6193c37d450d83ae2b2c4cd44db8fc213e2097c231025d120e304824e826304c42f881b3036a257c19b891888ef1d0439b802e878f02ac1e2c66726450f0e22a91f48783078c83043498b1618620e2c40308aa348a098c1c5026225f2066c58f033211542d0885f019a15b407080e5099a00aa0d7c38d018a06ba098c13112650d16262885f08aa36bc02791f4867f1034976417987c245ac247413182f2120c098833f123214b44bb88cd130d0cfe28689188263120c2ba8179078e0f142d485b102620cfc47b889b07820eb41a4896d125a25cc298830701360d121a4c17909060d221e0c1790906178442c895e867f0cfc1a4c1310e6625b219fc1310b6225b4496834912e504c62d785b10b5215d41e083c7078a117c1e186290cce19ac34e8131067e226c436847701564b745a184fd0c0e1a643158525116a26f44c5829b071a332219fc1310b5216c42d7869d0aea18a433583c308be261c32c85b10c96014c1fa860912e615d42d8833f0ece1c4c29288b5066a17b2098c5a90b6216bc34e85750c5219ac1e083c7078a1a7c055847710da21cc44d85610ece1c4c8c78987078237a434c813119f2136c2f546998bd622d434c469f8b5216c42d7869d0aea18a433583c307824b745a186070c5622d434c90e28d3b15d41e183c1078a23fc43984770156192a34cc7a11389181e50a89c90c0e268a325cb430aea18ac4a789550c0f0e3495d86068c574b744b9460787820f1c38d88b509cb485427245ed937a271439e87a10eb104ee30983f502761c9a2f5c7a1142517862f0864b066e27aa2f0c3370bd5120e0bc848312ee181c2f0852b0a4a1e3c2d783370c5617b44b683c30cb227c44cb80c5058a19a604d80fe8cb346844a745ed8f1e25b41e185ed133e3544509462b93c227748d083c313211786292852d0f1e249c49185af07861782303c9770a5a031c30392dd123118a61e083c7078a11d443988ff0ac21da2303c9770a4a25ca2f5c9e30a4a2782241c5eb0aea066430388590356468496e83550156063c24146078bd605e44b98531060e026c19b86070262047c5a1819502c608c2303c78f0b2e15d41e383c5068a226c47b8349916a25521a2c3c1078e0d1419f834912aa257c45a871b11ee23f4419882d1112139408881950662053429382e512b207dc18145eb82f2246429b85330bd625ca2dec7770ef21ca434785bc8bd717ac1cd83970c56257a2f5c869098a1e3c2cb895512ce1684201844d0e8a2564165851a87c73e7c22383e3038d0f0e33885ea83db22f43bb417982f224cc30385f112ee0f0c31485c90aea1e3c32c81a7015603140f684828cb317241c3838b0d32255433489728c531e3c31489730cd2246409889548c5304cc48c45e19aa2247a1e1c9770a1a07b62ba83c1078a461c0f683c3267907b68c3857507820f140f683c3815603144b6894f0ce2178420441eda30e25b48c2858d02221e3c2cb83c312e6196431481ed095e222419f830711fa100c6818caa83db0f1c1e2857b03da18a61e083c70c511a662c685751aa206a405584828d0f0e8c3d486608c0f24cc0bc89870c0e25dc325c8cd12bd181e2f886070bda25dc96a89828bdb12cc2f646078f3a15d44bb873d12da11344b98607045e2552290c2c50c95142e7d982a320b5121e073827882f305e4499447d871a069a0bcc69902f211f442c92dd090e07142ba8520890f0714285897c88fb05e434c847d0ade150c2a3857522c6121a23ec47d038a25f409881110d0e1e7419b895e88fb25cc0e2847d12f9179e26f9215114111f623e850b1686257c4aa879d0cd1142e05580c509070f041e2895f129e25b43ce85e688fb0f041e383c3078a120c99e8551015603144a7896d0ce211f44368873111623fc28584090e5238d44c34487838a283424389c08d3305e40e2858f0e66461c8b185c912fa04444af879d0d0f0f1c4b9841512a919a62bd8606890f0f041e383c50af61c6c2434179923217c40bc850d02a218ae19789588a1b06dc4af417982f217c449983c3078e1654286888d10de06dc1e083c512e6257c2c68575230e35448c2896d129e02ac338847c8be307144be45c180b240aa290c57f13fd05e60e2897d0be20f040bc8dcf0be205e426984ff078618ac6f785210b82) (ReplayFast.packedGroup 6 0x2ac962918516aa155429985450a9611d41e98d27060d1df66a8832f066625ba3a3c78f0b2e19842b9803b0e8e12cc2ef86951216243448788350f9621d434885b50a6606043be8aeb0e1604fc1bd8ae08efb0e7443f80c51aa20cbc2a8933d16422314385872922f11d1e1ce85970cc20c843a3896711ee24048ab88750eee1ca42268b530fea1df23a3c321007619846a8832f16a62c9c4518333162d198619086610e8e29442cb8983146e000e259866b0005260e2cb8a4f07021c2a4c0c4b30d2a257a330c1b3153e2a84259866b0f26165c0014321807619844be8387058e23843d78333077e2bd41ac847115be0c848cd81d112ca41324beca3d12f706cc546494f8a6226c24a4c215054219c41cc81e3059607446b48a948cc31984528878f0cc200ec3d7832f1482078c4a4908d0b5e421a330c03b0f5e0b1c197833312f60e1c3308359072211c4190919b060e12bc29b894f0f1e2bcc5948b19042a19c41bf82a103a20b2c69e8a94929f253c579896b16522c6410a837f054223dc1658dbf1071253e2b985970b6a229c8ab894f0ef125ee0d98aa115221e3c0f18913211a062c0c381811d4e3e1445e8fc492f30854150897783a227da4b9c4af0b6925be5aa8b1911462ca24b6c66106b20ccc238492d8b420e1c962923d0462039449680fc88e30e1c062846515ba4cf2190c4030ca611c419091d692d73ecc57949679f662bc24b2ca3d0a6e2bea35cc38112c901ee03d86b91e9209c47a2496586f62a3a4a7c68f0e024bd485b91cb129d01ee85a908504de3d5201dc03b00f606dc5234959969612d459c470b8f1a46ca308c19b0e15181e3cd860682f3162c0bc412f802e04ba0b8c19102e112161d48484804f1844013403b88be00ea4a6c79b12b1244e4a68cf0911f1b5448945db83323da20e1c5db0385131e3ae84c68ee314a43b8461391363142178c21b07420ad41a9838505e1146e1cd851a87cb184c1f2423986e208e2001c39d000521763cd885c8c2f0e5457e403b807612bc183803b00f606dc2598a4f25aa16bc2d985ab0806194c5288961111e113c1f384470b7a02441fa86171212174447c91d91f660f6c1628a3a8e831a8c3a0840b205d25861ca8397160d1a4e06080fe8c630e54582407b965a00ec03d84af060d01ee01d85ab0b6600d4201807b165a2be459b84b3073a2cd42de86930ca6333c484844711f213f44a08fb30c1e18c4572407b8b42100c7cf873d0b5a1a9496b8719099a349c03d86ad0c9a223c070802a92bb1e3c60443e7898a1684201865324ca3e7c22383e708ee071c8a7495b8f1e30624acc66b1f551ea60628bda8e870304130806d13311c1e2b9857114f11a463378958807700ec0db8035148e28f41ca879d06ea1a4452885972366293c3a1870714751d0e1c680c51aa20b140d380ff149203ec03987a901c2074c51f4707948e1e7412a469186ea1e741ca92d5149e0aac285d17314f509561ba850a807700d45218af9165a15cc4ae803b260a2cdc1ce8693165e1a44299825516691a4e6a8844d15ca1ca479a8fb28d2300d459787430f522b9458583d5871a031416281a701f6038407281d280772cb42b985a109fe1cf496a844d165e14cc4b0854b0a92153401d838d10fe03140d38111082a2c2c19588c480772cb459a866b0eda256c5728689042a3ecc1bf82a512be00ec47b88ff0d1e1a4443987cb0f1211d41c883d510721c1c34949618e7a15144d88ae516160e3443f80c5065623140d3495d92ba204a3a1c5450e8610224afc37f054a47c24aec79925aa2cd24acc2a50dc1255e1bd8b6892ab1d3428f49538e9a14724a8c78b0e9a15920fac28f03ea4bb24a7c271210d25369a9931d0632147a4a4c32f19e11446288800c928301341fa41f5851e07d23f7c06d0fde097a499c4c524c9082610481fd2121215e06588568a234cbc83081fb21610bc6178825c82cb4d4c67881650a2124be3028df8821f0d7c087805c8997132c1854893851a224a496c07500f240ea1a4c5a1069124ae201921a924f059c4c443db87b6403483181fb2171249670c8262924742bc84e842f1d59248685790b1085a427246dd06d219207ec80c45678ace236a48fc04d25fd036e2e880da923348fc48991190d8e447a489c6c10da2446a406c19b101923ee790826091e31d3c38148e38b42194c20187010e063e7c351815a91c31e3c58348df9f223b3c0bd8fdc85db1c3c13182ed0d0523162a981bd1fde1462387c2630c2209722b2c5650b424994462800906d515962b2870f06d515a62b48d270011236e265870f194600ba462c70f0a32147420691a4917f1e3c60848bd8092494a457c78f179d228621c842d1d7d226e3ce878f0f32309244bcbe717ca0f4c5f1488f888e0134227488d8e021bfc324815a89a3071c205931a87db0fb430984d0910b100c6364083898a1464041928491070e5c1c98b2887c70f4424841c58b42100c32983e3038921ee59d8533148921c60268057032921be22784490c120fd2241c4031a4e332c241844e90db05a40b3802a90b3216449e41bd8aa606f242cd14319311a063408679005d215622c805890a710ec976464d8c9a1944017471189961c423f5c4ad25d910f6262843d25d9032e0b187ea817b02f4065483d8ae215cc5a248318e362d12409c78f166d)))) (q (q (ReplayFast.packedGroup 6 0x165c2b98b3509662cc429685b5163634ac4534245859e07fc05380030b2e15cc59a84b3166214b42da88a722ae177c57c80e7048a2592193c2af046d0b3e0ff80a7065e165c2b98003064e12cc19e852d0b6a229c8ab85df0faa2bdc167854515c50cf60018327070e0cf458082bb059e0ccc576866b0d1217e4589433d8966165c2b985df0d2a243448787cb10ea1a442da8aed0a6635445a74327964e2d643ea872b19da05444858b170f9221a42878b52859f23ec4af4223844622a20ffc1ff1159088e47c848a83ff000c98780a701c600d42b9852d03662a7c25985b5114e22a48ab88f904460c9c0dcc6b914f5038e0d98a9a814f000c071839116620cf459b80a7057e06e4257830701ce1aac2388653079203f407d81f30dfa2b94167800b016e07fc0e88b0a837314b42b985b5114e455c2258964814f2be42388ae5042a029c14f8fb3037223dc6958b1a837327dc0e8832b1615029e2968af908e22b941ce89651f6612bc47b830722ae194c1e487790d1e00a43cb80e103722cbc3b88b0b0716074c05380ed034d06e607081990b1a17040dc823101da0d54264843b089d1e5e25393531e8d11c61c680c51aa214840d38b2f01ca03843b881d316150e4601a80e380060b1c3cb83870f5e1c84199832f232a0d641c8930f08e2466c3cf80e3160e2bcc4bc8b1881c714b43f885451f6612bc47b80e3060d1fc65708ced15c51e7e5808aed0ad62c4a3cbc1b300060ccc1978a9b15422a3c22dcced1521112e39086ef23fd0f26072895084471f5454840e3936e00a2001c0e30006291a0f6c39707262fd2074c3971699000e0db80e3165a03a41c3845b0006038c15d8b4b0666257c587919b15d21a240e882af0cda4042074c5db01c7000c07482231486038c3cb879f14a21fc452740e383da03a41118003148629441cb80e314763ecc48187cf10f60e7c52740e3948615cc1e48a4f129a23dc01a9157018a0e3443f844b034e154439480e311890f2601a80e3018a0e341e4887f034e072c2b2c5511189088e0748223119a1f4a111c8cd01d2116c5278003057619ac2b28a3b0d12088c5138387066628fc2fcd19b0bf1088e527806b12021f342598a510b2e15141bf8573015a25c40d183d102221364524822309f2218c0e645658aca000a2fcc2af0bf1159600783a104363dac1c283330e9a0cbc2b24951812203f2372c13d13161b9222dc0030f5e198422d47778f1e1e745bc470f8ce22bc20f6d2cd000503a600180e90f164b9407481ed0b4e184c074898700060bb43c586ef08b70afc2d086ab251e1c0437f845b0c9e1a2a074c1b701d111961c680c5056e45d4341838d04360314387440984361192176c6ab132103a64b7898703da000c58d80e905da2cd496684b30ae62cdc98285b50a6e14cc5958b2f098a04fc58582cb0b42100c28d42ed81d207b42b980030fe24c1420489830b6903a64b781ed1636261c00188a722ae264c9668003166e4c141cd87770ef21ca43478951089a29ac59785a101ce2cd4259896513620e3410d80c5056e03a458582ed034e10340e949938fe22cdc98288a722ae2c6c1cd87790d1e264615f80e71b65102600184af08122caa4b7c1b703da000c4c3896f01c61a249668b350cd612cc2d3898f8f664492071c3a5071a086c06282b70656119412281a700020154071880d0659260e29989828ddf0afc1d28199071a086c06291750e1e1bbc0ad81491965262e096898981be038c01545d781ce09161d28199071a086c06282b7048a175a372c3a5057e1b9460f81e900b1204e3ce8812930f07b401a49859f662a2a4c1c98d165d25be43d800292cb1514572487b857e039c35580fd01f6254497a8047013900ee1d2803a83db000c1d082bb03da0e1c8ca878b065e1ebc199874d0eae257c8cd8689089a039c4b789650a6e1c6443d496f964e2c5c4518b5292cb19ac8239129040a42ea4afc2bb043611c24a8c0e7198524b61c392c5247a08c247dc0c505e11f0e07386ab1b65102607386ab198507b646687c30f8a1f0c46680030b4e06cc5508a9f0b2e12cc33588fb006e10242a288f70a6e14cc8ab8307153213141978a91073607b247dc00f07420e1410d83331ed60cbc4a848ad83662a823e1c7af00063dac3e14821896615123e1c2bb07421e4e07386ab0e8f307c068c0fb01fa011c0684661874200ee10d92da800700ec46680028bb7291c0d98a9686430b2c2a68d7a84ef19bc2598845104249e20eec39904ed000e001832103ba2bf2190c003169909de0f1827683bb07740018a4683bb1e3c01d800303662a5c2cb83211696177c484890f11f221d45a5857500d62ba46a88b450a6616d40ee8958864300ec163800303662a5c4968b4506660cbc58788a3163d000e0018b07000628f401d800303662a341c38321160a1e4c25985970ae619ac330868915be01ac2a288ff03162594299887315fe4b1491e80ab046211ec0488453190a176a330c003007606cc5468321160a1e4c6a8832f15fe2bdc451833315e9000e3308a510f1e165c00186610642293a0eec403070e0b0443f80c501fe24ac91b933d01220124070924903a6077447d466186421d1c3e183210e8e1984456803a908b15cc43a88451a2d22b65b084b30ae619ac3be8af312d608544af82a511fe1a3c40f8873115a) (ReplayFast.packedGroup 6 0x193c0a58f3686bb008c35387a10df50b4e9a98893094d0a165d1821513ed0a065b68bd3172609545e54251981e17d430b85270a15079e57781d1162904be3d0835c80471d6c3338023058a0944121824d041a036c0bb8339001e0e9c39f80d506d60b4c18792e90eae1694487865b0d06183c9a68d5110fe069c39b81bd028e0124238845103160604183840f050a39e2019c097012200aa011c68914ae1bac15f86f7004600cc0bb8c9d0671008e011931d0f0500ce41f86890dee1bac52b8033123a1a2437586f7107e00cc37a8a5701ee0a040f392dd0cca138c072834d081e04bc5b181ac83cf03dc019868910a21e9c52b875b0bd217d439783f30b223cdc0728735079e103c61681e6879f113c228843b0c1e47a41e743f381ee20fc35d84d323b6169479b80e522b21d2409b92b9032a128c1f984110a824cac25f472f801a1cbc0e880ad1571247604d808f01e224724c5c98b05660a9c5e0498b97460aa461045238b42032c291423390922074119402d857e1aac016498781be307a4c1c2d30252419207ad25717e203d2314c62912110f1e1e391be92f30b2407d496f86fa47824b6cbc303c62ffa41dc7ed11e512561f5848e878f077c3d38494846737541e38232906b0ec4905839717850d2e2d280e706950236208808c8fdb1684063819908aa03343f6434b8d6e4b3a182c2cb10760d2c3b788350609259609b8194841b08345a44827856e086c413495f8a4e30f24a8c3750a8e49d2285d2dd187908365998b5d041a0e5c3b6861305660dd42854937855a46da3f5c37523891ef6072802a895b4bec25685a10f7a1faa427c397109d0836599883f041a24dc3358b5c926f2d7c5ae921d0f360acc1ba857f0662313c8db490f874e3bb2106cb5f16ba243c8cc820d121d24b6047802a921f24b43448b8d0f36243a496c937189e2e343c5895116ce0dc42bf8fab12061f3c4964951971a0aac1ba878b0afe416c7d54937866220fa496c39f07620aac5b3490f85920acc867490d843a456244ec5e10e0120fe4709247149915e644e88730af1118e6818463107d2386526925111c123ee33888fb1f65242e6978fb291f72d9447f48e1949a23845278a43148e1e6c1ba905914f623dc48091570f9a23ec2ce868d144e2944524890b147a0adc07380fb01fa02ac060857d147e0cac52087d514964984495921b081a0272485c39706ea1e6c53d88f722ae0aac34a8d0f24e61dd452584b10e52498489a830691f70dd43cd8a7b12061f3c90e8a3d0556482a470ca47149e290c335857f0f3625344708a3b144e0ac4056823891c32cf452648c5926e21222e6c6a90b9a1cec63248ad82de3f5a43dc7cf2415218e8cc820d8e9a08320a5c14b02d91f6e0e887da807700ec3e148378b0a13da3f8c64f0cfa1c0a3e4c1c711191e7e088824484630e2c50e812b046206b2177c2ef1bb11e5e86f9111085e3b423bed0e521de141c7ec46a18afe25320eec83703b91a4601e85f90bdb0ccc2f645f9836e2cb22f6c151091a00f400181b7168e2c3c596868716961dc45a28d51258a2ba42edc0ab0b9719b4035924d064d17062e08ab702362b3a2e0c115022e2f42296d17b00d5143e13e8260891b143c3c781b7091a143e01e8b4c891b00f4246833316591236001803d168e2cb45878ced065e2c7a0a8c5db007b00f43ce8087807a021c246852d0f7600f41d18799000600f43c58387065e05bc199850f162e2c9c7ad81510d122bc48cd867103a23eb22afc3871ee514ce23684e08a5b021c01e81b30f322a7a287c79916b1123604387c50079021e043848d0d0e00f40018b31175e05bc19e85b30a5a3f72271c665069a3cdc35385a5094e453c91b816d0c9e157c380448d810e354c01a433d82a22c6a186c2a11afd021e19e830d010e204c01e4087807a000c225832f02de0ccc1c3878b065e021c163919b11c21e3c58c8af31652074415081511f41112e3c78b5a861b0c3401e433d807a0c34409803d0f160b0e161896c861b1e3c456403d836e00f211bc2ad15e106e61558aaa814f1a84017403d800600f40dc8b310a5a1654053896509662cd43538b310a5a1e8464e816f163605447f341b98666000c053830d0b2a14b40dc8d53067a112c25784b3060e259c58b88ff0ce21dc440f8b53125a4b141e480ab053e08da225c52d1ac10cf62b98ae1091a2bc219dc4b3204906e66a981b8861b0ccc57680e30d0e2d6433784b30d123ecc47e890111120c3429b853303160c1c5a7892d0f4a0244771430d90ea15cc2da88450a9202ac99e92c502222d3c34f84e2859f0c34118403d867a143c00180a7006a21a491085731662165401e8b35096616d445388a9106623e490e832b067500f600180a7006a2cc443f855108962be41678b1b02de05443d087810079143e19e8035000635445858b310ee22cba19ec0a700060ccc19e83d70371123625990251c9d06e60d9857301c62a7c2ca852d096640940dc433b9636054457c8b3514f60cec1cc848c88e31d5c8ed444b856e1d6c1d48c9704360e242e5910b01be0a240288c290f8d0e461c28ff6867b0e8c16085ec859f342c053c1b7014d09161b782ad03a237541a382e283ff20340a340a7814e07fc1228b3700064c3c2b98b6109662d6c29685b5115223e43be896a848b029c00182cf048a)) (q (ReplayFast.packedGroup 6 0x19c4056823b1f65073604a81930dad04c66c582348047008c1638130838322d438d811d120905ee1bc821522de07443368fae8047008c59941799052131c3404173903e23fc8b7414b88aa162c8e39245235502d61f080b523e9008e0118b14822745643de80f6816b115c2488dab02f1008e1b7811300460a7c0a5881b016a0adc06481731069051e1e891aa816b02d40a5881b028d02d614f8023016a044c0a5881b16ba0b243d9836f0bd2049c336860703a2149c42491b715aa24e440e856f08aa039c243832701560f1a0a5c14b056e2884011814b01920dbc089829f076205ce2938849100223e40b9414795de008c2c7829f02260dbc1d888491056207405a8b5d0cda051a0b9cb51153a162c1e2935e829702d4011834b0591051e063879f035104be2c7883a8233163c3f64113816a1e6c5ae40b5962a2ccc1628aef0226206c05a829f0a4e0afc1ba88351092207401181d10232085418685470156199c4028b5082330afc58140b5816a044e3d08023025e19ec33a83f280fb186c94c40698a8e2122011c11300460b04577402380fa01a4011829f02322f4c5e58be106ea15fc0a392c0823301a4089807d00460a7c0a582b7171a2e0c5c78b7506f604620a5c06900fa008c14f814b16920dec2bf876912061f3c41a8b32822701f40348023053e044c098c3bd0d91044e1138b8d0d1208343d981770672044c82e81d117a62f2c5f08b69023315fc96041139df63bcc5f88f9d228a3b8c0bd82011fe20c6484a407d80d2008c3c586c90c2501a61628aef053e008c16282c7057e01f407980f102e60734140827f10360dd41d8884b102e2fc404481d1001608441058623058a0b1c15f81d1001a0a7c13f83b1109220ac40e83310e8a23840348719060e10cc8238ef908de2d22034c1c103a20a7c33386f7048a08d47a1811902260d1c10c821700d204c417241cd850209fc40d83750762212447c833915de3ecc128407d857e0b1c1628023053e01f437c8ef3016a0a0413f881b06ea0ec44258817039a194c14241cd9de6190c3298649060e07bc0e687c103a22d9c5b781e3041e10d484641cd801a3a5c21a904c80fb0afc16382c500460a7c03e817303da0732142c30706622384045914915dd07b69a981e1050209fc19881ed11c109fe5ba81d104fd07b6140881b06ea0ec4425881715de0744105808b089e0c1a0e6c2bf00fa4d4c0f791c30ba2004c2278291060d01f616382c5039a01f40ef81ec84ff2dd41428c0e83db0cc44708451060e022c06bc2650c2d01f616282c7057e05cc140807d00460a7c1ae80d710360dd41d8884911f22bbc7d98b48839b05cc03e82bf058e0b14011829f039a075c565925703be0a042288307133609942398c0f03da257a0e6c2c5058e0afc0b9807d00460a7c1e6833902ee0a04238835d01ae0a040e68307079e003421a8310839b220c35d8411039a225443e8aef03a2003433884c0839b149c2a04173858e008c05a40d796ea19c4607407d857e0b143758a5701ae4d4c8ec807d094d035e0b982c511da1e9c52b86f70dd60b1c01183cd066223846f080d70e8a073413f8b751846301c0e8808b1d221dbc74a427f9b760b3c0e8808b001a3a3421991da839b1d14333800f089e11443ac860f057a12f439381cd09da1d7c1f2851511c9035e01182c7058a0afc37b87a7079a37840b9833111c2295c37586bb053e09fc18e87ab01ae4b8c196918916ea1f6c60340d79bc2199c06b8b75181e2e8c1bb81d1042a15fc11a881f11fe3a643ac40d79bc236ec0e8800d0822199c00788ed14ae476c22784510eb2183c39381cd22a613b43af843b097e062c7468e811d22397413a80d684ff008c16382c50dee1e9c1e68de102e60cc4470827f16660cb652b8dbb059e0cb40e8808b081e0034746801308524624742432d9b760b3c0e8808b001a3a3420e8e86862310cc74642cf8f2230ea143c34f244509fe163817306622384228860f04fe0fd402b88e484ff0b14228860f0d16197c32e875f089e0b1c0b986f706622384333800f080e239425e84eb09de1d6424f8311071e016409683b882eb005c009817482e70b1c01182c5057e1bdc3d38a5703de0f3405acd951665008e01187a500460b1c3644023865a083401180f3016a09fc15b8b8d0d1205dc19c87570eaa1d3c27491d10ff205cc2ad862f0d5e24d4326802f060e182404584f30a163b5a13fc023065a1bd20d2c17726ad02d6196820d02ee008c07986f5056e1a245c69257016a1c7419c82b701de1d6c13f828703d21214726855b071e0694167471d83ce3a3a37ac20d02ee0b24341c0c526ad15463d0880b07e705b479b435d879e3a3a196c7a1065a4ba419c432d825e008c16282bf0662295c0f786f5058a495c07980ef10161a2c3078451060e476c132c26511421e5a132c427086610d4761412f8d4e04ba0a5cb5d0cd62d220a3c66b17bd008e1ae82b700460fcc011835d029608340bb83390e7e0e9c9a6838d1aa2069c024814724861c72011c35d029608340bb83390e7e0e9c011875b269a03dc1c68d5110fe069c2a985510e6e1e2447a868304ca203402a832c8d070d7c192924b0942146232dced1192210847634617a17a3b3a285c5350a5e311a1f9cfa705a50d76431835c879f0744577435d8592052e1ae86f90046) (q (ReplayFast.packedGroup 6 0x17a40808009060e026c1f084b708a203f491381d1267d0026208800902aa0d2421d4155896a165418685b4820304048ee82310e46169c2f4827711b5040611887230b4e17a43068277112a16bc8e081d1209a019c01840dda6a6476a018c5af1e722be409a900d0de2238401840678b5e3ce40bb8269057e03f4277800b0202057c27f8fa901ba019c42081548c1b09dc3a38b35101a08c439185a70bd218342d788950ffe4772306c2310e4609dc59a85a70bd221348ee88a1238212d40e8904d060e026c3ab83310c191d1e13b8a92890b0afc9a942778462169c2f48723101a221c8ee82770b52149429885af08760c1c04d84850ca611440ef8c82890b06d42d385e90f821214546850b0e7a1c62242c66f05624b3466187db0d1e0e5c46a4277910e203424285a70bd206d411887230e8e221c8ee84850b4e17a41b881b50f8222c45468277015625e2458c7c1096623d42da859511621fb247ac1b5115223c647c8984910f08c444385af1129221e0da82310e46169c2f4888723820ab40e8904d1e72403437882bf00622a34470c2751ad63fea443c5a70bd206d43e0888707ca2a32443c7c1090a221c1a585a70bd21f0415883710fb61fb42da84b5060e1a8c21d884f06622082443c2310e460c36443834b0fb508d61508215061a08d4055846f01ee2fc400648db9526200c406484d952620343e087ff815a3d0433787ff103e0c9a3a3c84d0e8e2a3415190f48e8f0ea415f86a90e8d213611887230b4e17a41bb91dd036a1fb446d8a8d054608540e892991092213440e8875061a08d423785b491b71fb415f86bd008616d415f87db072e1fb445391570ef21a3c6d980d1074a261a458d2cd08750f961f28978914308c444a457d952615f440648958e46169c2f491c11905221e1cb88b110fb1f3c0934723961606d4547456d8b1615b422c81ee89eb04cc2c6925f09ea1c8c96348638cd62dc2428c4c9142d124e295833a83db08540f642d98a560b6220ac36f109d0b7608884148523149424941b983720a42118c3350666169c16e86910006214451d8a4b148e4d5c2ca88690da20b6c23182bf0a8a12bc18380e70d560f240f9823090a30cd416e80030d220ccc2d38a3b149e292c52393570966165443486d10a890b7619a833305b920ee3368238906b2cc45ac8217168d20961ae91dc90432c6c0da8a908fb71f6c59b480d953206d4597480ba3fe06d498b4805a41e1fe62d787728fdb165c98287db836a2a823e0ca9f0f7706d459a443b88762cc206fc69101bd0bd6245866b05e91e0e29589728e6b0cd49ab472f833613242b4423ba6a208ea393c06b12ce2d2a38ec7a1255d1c265a9852516b11be635487a10dfd1bde329809b1ca91bd697d92b10c6a113a357d2fb0d5e4ac2376d0d31dce07f484c46eb9fae430428390d48daf1e7452140df81be29446978a408da329242928a4a84431e744ad40df948e3ecc51d40bb8442037c22c80bb23611abe31f851e8d47039c42f465f91b6197c37646758f3a257232fc91b11b519361f084468c371d344784617883e4402306c451089e140497d84708bc3113c22892fb0a02483a104cd350412413c86445719a2215c436086c7225115c689886d12255118e04383110666118a270c1d3034d118e2d382bd0ae215d401a8869071616545218a4714921e7429284c3042e293c23182c5147623ec7d98545015611b447e81a711124842231c5a7057a15d45218a47042e293c01a886914920e2c2318a3b018a069c153811102561384257852101fe0c1c070803289c30dd43ce85b51152221c47c84e124661da2231c3750f3a0a8c47d85451b4a118a10bc79d0966085a2b8c333036e169c15e803d165912562c5845501ca03840618495005515a63ad85a52629158e0718a4a8a2b0e8c0dd414b829612a21e0c2a90781142e5458aa113022a7a277c0fd01f6023c06144ed812a24b21f9c3f3153d021e199808689d7192407543e581560f921f4ca4f03662a7a1f2c215054a1c24035408786220f941f4808709d613b40da8a9b0f6a2d0c57680ab0f3a23ea276c03d149513ae1f283e9168d021e6068335010e29ba274c381015a19c47d988ff103e4b22251c7a108aa26cc35385a51e6e195c07284a30e6a178407586fa898f163c04c80c725cd09462d0825106d20d22260c0c9058a127e3348244890f2bac2988ae6890b15dc2b88a9889071e743dd443b836a2a6a1f9c06b151504be1c5812e87d30f9419a8002868b16b42b1834487cb169c1e7c33505790f1e0648260878b063c59743bd8b4220921dcc3b905560a8c57843b9966a0a94572431186222bd21c7c0c90cd10c4619a831086bb1e6441043458136120a19dc57500d60cb625a902486230c4457a40cf8fda033a188c33306221e7457c4311947a1a4416ec5a705790b3e3338828857b08bc9ab429195460ac455942858676122a140c78f14c909fe0f1908c831f063c00483451261071e22a81c717fa4b3c98d83bb0df909460c781c70ad10916064867f2482092a0e3c6a308aa131c0e380eb07d235ba0dcc2a3037108ee1b882a31afd089e153884e84331ce47054217a04a2532108c0c90cfe252c125420d8d1240420f6c58306ee02b40f68fb311ee240441c87cd05b9082e3d086a90e0107be2c5860c82c305844c180c283db) (ReplayFast.packedGroup 6 0x2bcc15f820a847708d42ca80e9001208c4570836f02c22ba42b98307095e14ac4a785b515d6229c4548133066240ac8ab88f915c613d438b82510ab625ac38e8ddc846b03a41188ae106de05845748af114f6240c3e7833115c60acc12840e9846203a411a80e90ae60dc433882ad046f07448db834313ed08d62b9867106e20cc458482ad072646da0f6c133098a13d48154101895e15cc1e987f50a9611d2074c161001208c40748101027704cc49e902b00a602dc42c80cb0a9d04065878b45046a23f4416871b06e20ab40e882e50682149a074c009020206ac1a680e919c607b40048101026640ac055813b047623ec58241ed80120404099902b015606ac1a8834d01d204ec19881ed0476259c3388237047108ee0048101026640ac055813b02c20ac433782390e4d04ee0b08231161e00240748101026606ac8158331069a0d44055813b03a207b457e823b253107b63d082bf0b9904ee5a58727056220ea080c161107a03a4004823102022d1c901869f03da16ac2d784af106a0c1c3d08653013644dc09d913e83db08c40b08101107a08d447f88730d3e480c5a38b4f03da152c2d4847507a20f4c183809b08a21d5488b41ed84620584080800901d208d448187cf120221d447f87cb0d3e480c5a38b4f0fea0c1c04d81ed0f42194c893912502771144476813a83db480c1b88b5905621b84128868f04ee2c8a080c0e903da05841b88231061a04042d785250a560c1c11a86710136194c47f890308a20cc443987cf07a2077c5908479001a08a412841018f4208c46b084af060e026c66786531db6114419881df02024bec1e5430d81d207b41b8816104620c342d785250e120ac411a91f112061a3c3e7825104ee2c82186c1610d1207b42ca883d046215142598b5312ce2c5c38d8671098623dc47e88891c3a1182128c393076107b62ca8161107a0dc41188b0f168a130c29282350e3626c447e882d1112137c1e881ed0f42074477092e9163d07b63448b4b12b219b404d84510eaa44ca074c00902c207b40748133205602ac0d58351069a0cc412888fb1f6623dc8ab830d25b62c02186d2db160e1c5c57b425186e22d1c5a68b1f055a213a074c161107a08c4128823511ee455c445830d01d22d545a7871706622c82074c0ab03da0024987816104620c9c183809b0ca6113c1fb8407076a0654074814d103223ec408802d16010c3611a89030f9e20f49878371061a0c1c1938b450f062d3a193c7f501d10c3625b866901ce0a7c4b083b081d32c3c074871b055a1602151c0e1090a476a128c8a911f208d67d9867310622c3a0f6c1610b4e1ecc344872711ee455c0f68b6116b21c5c119c331164d07b633691370b5e44920cec6530151058600e800882bb1c6c45a921509cd04c658c852716a9024e94b892d01ed00762fb83510b9204947d880c70e6645640898093098d002600480e70262057400e85a70bd247742748af882630024073816102ba065c00e82310b4e17a43918af90262162c1288495087600c439788210fb618a440541318b4e17a400480e7003a057457c821506fa08c43918577101a047445a871b11fa240444487cd0afa02ac44a813503a216bc09884e70cce0f8a0b0c15d003a002411885a70bd21c8c3e080e715f20ee40bd415d803a2a4a080c7a12099038632983310bc100c60ae8982803b06d400e8a9704622a3c5458031151a01f610a82a312ed00c60738008803b007401887da803b0074033d2d5094500c62d385e9046200241cb80e7151a0a8c07080e50e4615d4293858115321c4c09b8851092900763e0800901ce2a342d385e9042a0e5415882310e4619b44a84009820200240aa801d0b4e17a411887230062477403e8a93166e2be40cb839d03d900760188009057e0072018c0090462169c2f48723112a47040e8806700fa00242d385e904621c8c0e885af0062413203ec009020201f40aac6a703e617143d085510c9e4c2c37d40bb83a22aea03ec0bb12c201f411885a70bd21c8c0da91dd06e2377454681d107624d4411a40bb80120afc03e801d8d7a0afc01686ab01a2129c00e845d0c82294a03ec07d0202162c11885a70bd21c8c0da8371151a377410a81d104664a6203ec00902020afc07e80fb011e05843e1406b82c60cfa004c00900d62be459a83e515c901ae03585af00122a4c2bb8b3515ca08c4585815523ba19bc056807d017611ec22986b70b4a12a205dd1dd015a19bc43b8823064d01f60048ae5166a01ac0aa91dd0cde16bc2d38689131d01ae0048b3515ca01ac1f28af880d700245498b3515ca01f48ee866f096602b4422890100d501f61a58009166a2b943f6882500122cd4080819d0176026c1f084b70892101c03e419d84620c1c25a8894818706742b6407d8186132403e4277874e1cfc95440098f8200248ee85a70bd20ac40da82310e4609dc09388f1109109de1a18976801300240aac5af114101f66d78407026d002608082310b4e17a439181b50f8200248ee8155151a142c10b83950a9a165421d894310420b2c03e4155a3ba12cc11887230b4e17a40aa8307096e495c64141558b4e17a41588155087609dc96687ec84ef477410bc573042d05568ee84b30b4e17a433785730b2a16d431e88aa801315d40da87c100122a342d383e50bd1002611887230b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x4060038009008609b41c080c906a615dc1e18829031e2cac0ed866716620b9459a87690a560cb2049c0c9093d010e003857704da2be45968043166a12cc335848b11ee23fc480915710e621d42ef8b3701262cbc0808b2b04162cc417283de812709b40048af900862cd45968007091623dc8ab85df166e16944808875106619ac2598381017215dc0cb8093066a092c58585b5108a0b940d089471176131458d81f502c60a541cc82cb1f0218747c3409395f202e404d83c90662259458d814d0732078c18182cb0125092e05c8b2b0a562cc445d80cb018225a2021c26d0012010c5978007165a2be42b08b37260a0e7409c811d116a0a4447b89011662455c43a85bd0fea2caa021c26d008604e619a8b0a80870b6c021809b07fa333c3f093531009010e16d800904da001c0cf8af90ac24c1459b80b90aee2cac02181390b6a14ac59889470b4213146788b1b0596078c28d9087081a1d3448b8753026e136c402413985b60e741c08197114e22a48ab88f90ef221ac9af868f0e26199c3a186fd0c9e38441f8800d04960b7c09c426d836a001a049c311033e06d439187bb0d7a19a40648893165a0aa4259906103c60ca441040078012024c1628007048b01047e041db8cfe20a41224139873a09b2018c36f054e482a003c00901261584049833700120b1401d800701360ff435e8669052e194c227840509421bf412d824717f6056c76f80310755001e004809300760b1419b80071542165c09c8ac1157e12bc0ed806d05ce193c404869307e10b9e28883311a0d076e04983370012001c5608abf095e00ec05c82c5066a2ad44a78ac305ce1924327874f03b6381c38f82d509f2341c1898137011e1dca173caaf0662341c55e81e320e241fc2169080849742dc49089230ea2023c09b84f88273024c19b8009058a00ec00391dd060e2a3425782a7216e0cc43ab89211a0e01b4288403b858a00ea003c67f04960ee426080c9150a471c003813925710496092823381721ef2049c337012507be2668856824f03241de4093812600240f780c50f6a209c8d0838d034e049c5858111165a2be459a8b2f1c9e12cc14888f704762cc48ab85310bbe2cac1058b36824f07bc00480c5071a069c092811123421ed437180930796049c5a988b50e3623f441682e70465049e00486e3018a1ed441391a1071a069c092811107960f8c1f28395024d0f9657f88b50e3623f4416833105ce2bda1f1cafd168a0aac87a43cb80122c3c5888b170cd61a8447f890110e621d405c810100560c1c07284b6852f19a41e4805083df2a4c04991dd0f8207bc2b98009243a2a341ca82ab066a1c8c1b791c483df2a4c04991dd0f822a840f78397024f049c42488f90d4109de0738009056e16ec34784ad052d024e004880101262a4a121c4b5129d024e00483cb01260f8c40087c1151a0e541558a990a4e002440081ef866a2a3a049c0c90b1620a41da91ab092a09dc1f582430125030e06181ee87c70f2c90e8008879700244008a93001203241de880106ea2a843e08a8d0bbe0aac43d8910877b0adc3f4415d8af60572074c59501d10bd63cc82f486771e6419d41c186f20702177c35f05dd09463d084e2847f0dbc128413b8e6604ea000c001047d0ee610891c085871ebc16143b58b161cba1d3c707107d0df607283bc86bb05dc2f64345856e10220e1c5d103850d0e16d8462810f0b6c043434182ee123219fc1770d2100f622f803c817302e4486415182ee0542193c78d24e50c361db800c85f72a3c2b58a8c854716542494277892a13ba0a5c4550b161cbc24a814a84771d844d84235846a3c241169340846b411c17d90ba82c308544bb413385764a72004c3370011038608e8290801303840048ae481d312bc13b400980120584099813b01c22cbc099823501d23ecc33888ff120221cc43a81010dee0c1a099c235001203a407082311f6619c447f8873047604cc04d865308a20f440ef81ed0b5e003423c80ab25ba07445e341ed8136194c151844e82670b947d988fd105a0c1c2578b0b0a8a14ac6098133066240ac5f480ab12e207b41e88b7e85cb165459842778a56151211dc0e91f66240443a88ff10e619c411a80e104620404183809b0ca6113c22883d103be08ec13b85af190509de04d857302ba04440ca91db080a22ca11dc09b0ca611440ef844f1792149415142358012058411a813b01c203a4118823b179a305c38d8fb311fa20b419881ed17d908ee0048161046a04ec07080e90ce21a2411885a709663ecc47f890110e621d413b8101047509de5e38fb311fe207c1bf84b30ce2169c0e882af0c2a47c45cf868f18fe263a11dc23b060d08d600480e1046208d4099902b01562c2c2e58b34846b0384074867102c21a24118823518262f2460e871b096644843a99124846b0384597859501c203a4292835d166907b61bb81d11dc103a607081611659038607480e1046a1bdc0b08ae90ae608c45708009060e12bc0f68aeb090e1c6c45a894f07a623f42a48f9a8477263c105c5a308063e7c1a240e181d200241188ae115da08d407088471092455c47c88b50ce62bac38983310356497c571834d0ab61c5c57987a1245d03860748aed046a08c4570836f0476026c3298ccf08a2077c105829f0d7a03840ac87f884170ec4905839715be) (ReplayFast.packedGroup 6 0xf606e88cd006a07b40fa81db007a082e3cc8a8283eb354c06e41ed866e03720edc7991885070e3cc8ad881bb037424141ab86ae381a0b0c0e71229037606e8812826f17dc9ab40dd8f3a4b545988035826e00d406e879907d104de19b8483006b00d4199813682a31e3c52d413d83a22a2a09bc035066e037405d81b31aa61f4a09ac2a103c63fca05dc78b0b660cdc09a813702a20ee400682110f1e02ea09bc78f147104d6163832f066e0e8c98081c307ae0d3c1b683510b9a348409a83b905e61444327875523ca00ba09ac151146628b45178a29129228aa093c6ab005a039c97e40359026049c06e8034824f019c3c591990ac2037419a8c9f12ae049c09a879d15262cb457c8b1b15ca065c05682cb073219c458e41278f3a2c2a06ec0dd024e461c241412781ba049c3cc8a4f007a2d2a093c33701ba120a092c041018a0e3437180f7024a069a06ec13701ba461c40940dd826e0d043e9879d003a04dc093813d066a194c04d8451089e03748d081df0b6207b206ec337044213f429280dc827b0cd419b8137117e19d425788af027a46843bb850d190504f609e8041058a3f0209ec337026e22fc33a822107a6130c457852b0aea1ddc38d85e6826f019c09b41398ca6031c32c83e123ea193403c8855264104de09c8687026e1b5a09cc79d0aea049c2d885b30272026c66786531d9e0cc4888828f040241fa09cc5b30b2a1e2c3438b2b165a13fc2d286a70cca15841288f370cae0d34572840f201606ac338801301ca2cbc1f780f70952130c1e980ab08a637242bc41278f1646640934137807a17e2096c2bf005a039c35584a70d7a1fca093c78b0abe13fc44d802d01ce0afc35582ed03d2227425340bb81762ab2049c0930196044e03e81b7036604048c3822f1615040600385a726ae0ccc54740cb8196019c03e40e987720bea065c0930ee20b6c03e84ff036e032c06391870b9217dc4008351165e2b9409e812d0772074408984950015032e04980070b4e4cb49ab8ced065e3d2a049c0070126032c1998a3e81bf032417840cb80fa001c2d382bd147d024e04987af05b601f41dc8211230e001c2f281d1001a16bc826409380fa00ec2fb83510b92044416d84ff000e0a44524813d025a024c1dc800700fa200451d85f706a2031c0e880e50016044a049c0c722b2016203ec33f000e024c14f807d05820aec0438a47147a058451d407d81260a7c19f800700fa032c15b8231148e290c5278a3b147e15cc1b7866f046d032e03e800700060cfc0658a471496290c3688a4f0b2a085a03ec007067e024c15f8087058a01f2049c00700060cfc04983a701d204041c38a4714961b442ca80df02723dcc52784b30b6a229c8ab832f14821f543d28a5081bf001c19f8003149616543688a49148e021c06f8a4f096626c206fc007067e000c52586870586037a080c007067e024c0018a4714961b445138595024e04045274127800e0cfc0018093149603a409b8a271492038404340e9800e0cfc04980030b4e291c525935714861b442ca80e9024e04e6003833f027228fc1ea82308273001c19f800305b6039c07e8521147603d434b4127842e293a074c007067e291c0018a4b148629243688a3d010e130c07480c5071a0b740d340938272076c0498d510abe1e9409340938272076c93380070126076c19f8a270006292c5278a4714a20e0453d88f722ae1f541978a4083b7024c003833f0b4e291c5279357148612cc6a88a3b0cde0ac40b6c689216504e6049800700060cfc0438a471496293c51e85950196393c47f881f02720dec3858a270a2e294209cc3790e1629443d28e4312de28ea074c2551475024e04980e90e4204de1d086610f2503a6049800700060cfc2d381370d524d5c5238a4b1aa228ec0748c55060d04de003833f0b4e4d5c5218a4714a235444348573072e28ec51f83770ce224da049c0931aa6032e01d8007067e021c6a8807d9486291c51d807d1479024e0658093024f001c19f80031496037e19780de8197024c003833f1486291c51d82551479024e003833f1aa2024c2d780cb147a0cbc3d78d0704fe3d2a065cd510075024e0038d51067e00ec51e832f0f5e341c1248f4a810f0d0c51f403b806a001e19b8007001200ec16282b704da2cd404980cb165e049c27f820b010e2cac58584b50a62047411d412784da032c59780071662038409c41018aee0a12065c00704da002404983810b4a00ec1628b35056e2be405c829f00862cb425991f105ea1a3c3218645121e2cac58d809b08a2113c0f182d307a2101c2e181370e61024e004803b058a09b459a82b715f22cdc9828975121223e40498b2f116a04e2049c26d260a002401d82c5166a0adc57c8b3712ea242447c80070aee0e043858769059e2cb2021c5a50192162c41483b50f7219e424a816d259e1acc127817906c2381a01dc0090086049c02180e70d7a09b40048b2d00864874982803b166a001c5958093165e088c3fa409384da0024595804300762cd459684b3243a4c1459b80070aee122c47b890122ae21d42da852b1662251c58d839b04ed010e00480b9000e067c02180c908aa09b433480ff0126023c04a85930fda0b94065802b0e7a0a2c0de86108127002413680430202024c59a8b2f15f22cac12184b516160cac68383c11635)) (q (ReplayFast.packedGroup 6 0x2d74080812d1606089c1988b248077000c54e8031a08200c401d803d016a0ac43cd916f12061f3c58c823f06622ca205ad25116c100f6018803b007a0e5c303403d8b3a48ec346925102962d2c4018b5280772a8454d8371027900c60a3803116b600ec1cb87950b3a1a3434f8b13023221aa01dd25116b100c601d8af3006200ec05a859d0b7e1e2c4b08b070d1a0aac098403b8062051c91d87950b320e5c1b9803b15d21c2c2458adf027223da01dc0b506e616643ca8151204647e42b7803b15fa00f45a2403b8f2a16641b981970cd61c2c2458aff1202047426187cd034600ec95e4151961e1c2c57a80b5856e47e4073921b120e1af407e808f241901662c1811d098602d2018c147006245340a5925115e2016459382cb1bca408c5a94059856e086c1d291f901ce486c35e87f3052500c68a6814b24a22c142ce868d00b200c20a5d251162d051e54d8aa1151e0dbc09ed23b0b32494454f8a970f2a0e5c350870b11ee2a3409cd1571f6a1de208cc87d1205044e94192ce82130324465410180063652074c00316da22d45c440e3800636ea070c00316da149c5c440d781ae0994070879708564392070c4372521037e0018b7503a22f2a067c00309b211ac61e40cb8006079a05ec38d00ba02f412e40bb97de2f3c17c8c18816b1c6c27240938e7224d2043cba5010e38e45ce4087972a1f545d3407d8f361e445b04059908e21248ab88f9116a2d546878b52807b1bcc4ba40098006002201dc57b0e36119c23484e5004900d63368862801307445b740078d92000e00481b5036e001c513800300fa17dc1aa85c9006a001c00481b7019d00d6001807d000e00240db83ad0b4e024c5279357045e031c2e48801147e044405d8a3a8013001c01a819f001200ec001807d012605842b1403b800e00d40cf803d0ac600ec0048003027a01f201ec035033e001c1f48003007a17940d980090076037c51f807d01c20a8c05a8a48807b001c01a81b3001200ec06f8a3f0576000c03e80c9070a086c7b5825d039e1d4c0e087151491002601d8007006a06cc0cf80870686000c03e8a3d00120fa43d78211058e0ee42b585e48013001c01a819f007a158c0d98a3d007600240438343000601f42ef890911f24d7c43588b522de199c3898a490bca351c262858b0fc213ca01ec0350366001c51e8009033e021c001807d070215dc04980e107d229242ef803d12120c1c47c85d88013001c01a81b30012294201ec59500060b6201ac007006a00ec02c80cb007a037e001807d01be08c2065c00300fa289c0658563065e3d2c45180151531032e00480cb154102d618385db0169032e197814a80b3000c080837b144e00241a08343000625ec02c856301960b1c10887af01d21792065c0091542165c2ba8003153e25d448488f909021d9c3b483f30b161314389866709ee391c4bf8d4680b30024550832f01c500ee01d8035806a0164001807d0bee0d341a892db000601f44008ae5045e2c2c2e481110bee0d5406380cb02322cc2065cb35000601f414882a3165e0f0c1834059806a001c1a1800300b2044c5304059800601f440080cb01261724088858f018e066402c85af02120f145984109800601f40a3815c81972be40a88009260a2cd4572852d13a10166003800300fa17240888801018e00249828199021205ec0c78b2f02720c1c02c853701950166001807d0bee0db42ba85b500b222a20c7c007000601f42fb83550b92002498285a709a626c408c86dc82f70544004930500062cd457c81f115c904260a8800300fa00249828093052205ec05a83070a5604220bdcb73182e07c45cf415180122cda003c003000d052e0718a26827b0aec07381330d460df48f640e38006116a06ec0c90849032e537818f14d9016647c903d013100560c7819b06d2125413c40098012005400185a7000e0af403e40098006001c0048059036e28fa02cc009002a2c2a004c009002a00ee001803a8013000c03e85f7069a01640db80070012032c3d0829b1495002602c81b7000601f44008009000e172408880c70eb6293c05d80cf8232292a05dc003000e01f414882a3149202d41834059800601f406e80bb00231cf42d181990eb613146cc851908ae1164041801100b218e48fd88f28177000c03e806701ba1cf42d1800300fa001c16d80cf0b1e031c0cc8099017646ac479924523f5033e06e800300fa163c3ad80ce81bb000c03e80c701c60372084cb3506762b92071c5a50086019c0a540dd800601f400a85c902222cc41488b2e817746ac08485688013000c0048a3a807b02ec51f4015a4ce000c00a817706ba0d0c8c3803d017706cc547403d800600541ae9187007a2334071403d802a000c3b881b309fe0d748c3817706860e8c3d28a990b4a0ed402192e9238204f43c28781092a1d3c00583cc802b49f43d28014806b000c01e4015800600241188d5307461d6c2d2882f25d238d434786ad0e5200d40cc8387002a0dac38688f300f900d60018009046228fc2f283e9006a0abc0bd897c802b0e1c40a8225258a00540d3403da30e01f201aca29145e28ac0ee862a800700f43e280dd006a0cdc0019187007a16cc199821101760ee40d9800d050207440a841c386ee07441744035806a112c01ec1f503da037401e9187119a00d40e181b30415) (q (ReplayFast.packedGroup 6 0x15c160868301ee0394270935680b705bc6c184cd0b59015e19a804100b60dcc02c833100ad01668fc85530bf616fa02bc05b00820adc683923b00d616fc3c59059071e0dcc16282c1007601640ca87570e9a044482084510176021c02b83f50d2a2c6c9248b310e56078c84b40598582010402d91f920b200ec2ac8557017248ec03585bf0f160e3c1b982c5056e0a7c0a6817510f200ac0858757208211441d583d1251a03dc069808716362cc402c811f068e38b208fc17b00b1021e5d08087172101665e78c191592016445a406b80b6010482c8373058a0b0419a85bf0eae39540188b3480bb078c195825c80b7016c16282c1166a0cd415b829f058a0e3c02d836d0c622c5c1b783b1109223e41be405b808216fc3c5923b060e4164160829f056a016c54b864506ea12c43358b0c80b70a7c1609059060e48ec2df878b056a0e8c3d191f90ab2155c2a985bf0f1648ec82c805b066a00c202dc38f168a0adc57e80b906e60b0414f806b06620eac87a8b0f07120fb402d811f00ba1f1a1d1c64507450ad65498b2d0c8a0ad21d1c79b056b12c433582b4873f0bcc127438f871e1614020438fa3f201021becb17116a2d4a1b9c0f1008216fc04d808f0e9a06440de88b7241a241a0dec1bd23f10db68a6804086d71e8c2cf8f3a86d32c5c08d8ad686bb0acc15781dc86a719b41bf8393056246da1a4c78d0ee10bbe58b869904490b8e199800685af0ccc01142b591ae4d7a13dc5d119750916335866d15d108ee3878b4a83df0b2c38d8fa483370124023933c82f7166413d41798596045417140dd870a0ad41d0821b1252461c06e824b016a199c30c81550f1a4d7c47b9157065e086c494824b02aa1e3412e87d504ee0df40738d4882db00ec19c416385f605b20b0c05707e9051e0c7829104860a0411d81e309620f4c838405b8182016a094c3350231043e0c781e3052101060208369066a0cdc1228118819f223c48c86cb0db6450204ac0b50496122c1324067833619ac0db40418082058c0c8815f00a20da407f404186d2010403380b901fe03f406080c501ca00ac14480950d9a065426681290b22214a04ac04101fa03fc06080b901ca00ac0f786d902c201ee06b83068083168405c809b011e13b4255811f099a49fc49392ed0a3a008c16b86af081605e40b080411c3e147419b873d12a6184c32f4041813602e4276811f011e12ac4938095099a043c2d0851d004649fc1a782d725da102c0bc816100ce1fbc357835700820bbc12f826309f2073c07685910526184424c807b028e0cdc39e89530c26428c8608f8d019e433a0bcc15b0c3505863a789448297109c183414780820cfc003878b028e052c0bd816103822c5a0a5c5710daa1b2c21390f2828f051c154814a80f701ec48c819a80cf02e403384ed02f2133c04782d7039905e61b5836901920d243408ca702f10d26033809506d60cd41b480c9003a17441a991ab08624b841a4835c839b06440e643538172115403380950aa60d4c19a801d06bb0cdc08c43538816148c31b8d2280cf0da4033417981920d4c0bc868101920d74248436b871e0da619a802286cf000c1b0c375236d0d763ef83c686ab1fcc4c6935286870d64713812c8007000c51043418006394a19fc00313150cee001896c8047000c011432d800620fa037c00300dd0ca60018db68627000c8be43118006206a17dc00317190bd60018d5a85e7000c62f42f180062fe2174c00314990b9e0018a5885cb000c5b342df80062c0a16ec00314bd0b6600184b885a7000c29d42cf800614fa15ec003097d0a8e00185388533000c2a0429780062e6214ac00317890a460018bea851f000c5ff428b80062d42142c00314f90a060018c1484ff000c5dc427980062e2a13bc00316ad09b60018c1a84cb000c5a4425d80062c92128c0031629093e0018b328497000c5ae4249800629c2121c003181d08ee0018c06846f000c5b6423180062f4a113c00314c508960018bd68447000c5ee422180062f2a10bc00317c1082e0018a8083eb000c53441f1800628d20f6c00315dd079e0018b8283bb000c5ba41db80062ae20dcc00315a906de0018bb4836b000c55841b380062efa0cdc0031781063e0018ba282f7000c56d41618006312a0aec003184505560018b5e82a3000c5e1414b800630e20a3c003175904f60a48367053104e63c68b3482631d743af802e825b0d341fd4119800600ec5994067819203fa021c4b123e100ee0018031162a04c401880670076010c05a921d0006317c001860715dd010e00180310262317c033803b0232010c001858318be2c0c155812c8263000c0188b150006019c01d8031172e288408c813100872ac415580030f360dd41d8852710922b5447c80430d422b42098c58300062e5c58182ab144204b6001879b06ea149c8db8b510cd6010c2fa4119800628843cd914b0d7604645588aa9037219b410a839f118a217208cc0031442181c2f44067800600c458a803100761aec309833100cd02d60018a9c80cf000c5ab8b5f164a0acc20a403b800600c45ae800300622c540018031153a000c01d87a10062008c05a85610b4a1a9c0338c550e021bfc0aa864f0d160eec98f40b5800600c405a8b51100615842f440b58062019c2fa403d8e9e405a01dc0310076000c1b98b5716be) (ReplayFast.packedGroup 6 0x7562168306838710d418341b98a5e0c1a0dbc423060d06d6210830682f7107c183417988360c1a0b2c419060d051e20b8306827f10e418340f381e608ea09dd051047904be3cd8352825b16840ea411f8852203a088c37902f103be2ff811080770eb401d40e18dce13c2061c00105110046820801081070ba40d880b480234b3406180410021010e2bd85830371004608f83750006010c12882e905be020c669824b05820aac0d8920b0a4e02d4424828b11f20044350826481070ba40218251023e030c2d1873d04ba03843c581b1114602d4145858d250a020c8d181ae81c3097408f82e90086094406180230b460a6c1ad92d5058206c445180b5051603142c684c50022144c09640c3919a03bc198839f023e016c1ba80c3036a0b9407091b70cda06da061c0c301c34b5416040c38086047c1ba805b119a03bc198839f02ca008c2d1873d0eb60ec442488f901c204bc14a823103c6030c83687a105dd0386070813b057104be0e181b6823f233412740ef919a03bc669833f049e334c160824b00860b7c08f822703860b9a08fc2c1000623340b083b1109223e41258043023e08dc11882ef002205ea08fc8cd02c20ec442488f90d42010c0e181b101c22a2c00881e681df010c466833880874b54021405b855a0a9c172404386560cd482088cd04960b0402182f306ea016c1c5813f026e0acc145811f04c9016e46690410e69010e8208335119a4d5c3ad812f119a410412180432082233412582430cd604fc1c582c106560cd41ab83a904660cfc0878cf120da419c3a9877f01de016c0a34043a08223341c5819904960cac19a85a30e7a1d6c14d8789056e1a3c021856525a221fc0d692cd1029010e1c582c10496069c50e80c50aa615540b080430a7a0c1a02dc73d1986016c352415f8a6a0c1a061c4c501064a140af80c2858308ac125422d8f4a08b2083c1070a0a140c7ea40f381e63f7c284912c85773f1c0838507215508ee7ed91010a0e441a104c5eb0659033e122823a803f033c48c801f041105ce0b98614803f246436286cf2195005e00b801f0139062646f82bb02fa062473d42bb9f223d840c18e6881af035c228830685730eb42f442b78d760adc3d9422b84561e6c12742b7867e0acc157921d03b90ad60b783131fd10a960b783131f990a760b783131f9d09fe0209356845b1aec28a800684571aec3c582e284530bac1148ef504563c42114c229045a40c2126c4cb01d5022e04583068217113c085830684830f4c18341c38cda01a208dc8fd023620b40e1405d866a093c3c5810105be09dc434828b05d20cac294831302de01742d287811f7908360f6837f070e0b6c106824b065e1ebc12e80cb23360a841cc82db042a008c3438d3d0ad60c140aa420d83da0e1c35d82a50cda032c8cd8023230e08320edc6770d361bfa0dbd2d5049505c645c906c823b154c69c4117822e07c4113811d0509045e1a0811703b5020618c8081256205c4320863f0c7640ba0b8c81910b606dc2278171060d06de18c819102dd05c642d8319082205c408541b58b0606d42bd857f04fe1ccc0db41cda0aa04b20b0c37506fe0772004c009052904ce15c919c82571ec40994123811e0732085c10b0256048c0b08ec882670e8415d83bf06a20cbc1d082bb01ce3474099423d91d6403a118c2371f6608c2104d0c30d7e43120d1c23d034500861048ef30033008469981f7003108f608a825083af075c92b804b01fd08ce00082c883f72c5c08a836883e73f5c860817d1f1905760f9818f073a05720f9c397072a05420eac67b09a203aa08bc11704490086010906c83a7038c0ee41958fe21f220bdc66d036206d40ed8069872a0854034929882c304ac20e8ed4829b003451890371d3904ae08581230866106c7654123886e10d430b411f8af64712088c23d098d042e32d8c910872108c87e40f7952e06c459640f38a0614147f540ef89fa0bf4307816081cb4d5c02bcd31071203140d3812b0466015a043c0f12436104c0f9407b860e12c4035ca9f03622cd202bc06b01ed000603d91f90582021c91d80010b3a1a3407889070b7e2cb402b82c120b21a3c3c5856f065a03c4162829f15260e045978b35022e0ad424591f1060e23f4480892b11121f3459881a30a52130c29940bb86560eaa043c07b0b7e1e2c91d905900ae0b1415b829f065a06c41ba8a97151a17c454f407b800203cc0788023017601ae1c480b910fe069c0e980792435000602b82c100020cb491d880126ad000604385bf0eae021c2ce868d00d6000491d83ed00f502ee02b82c126ad021e160805726ae031404380b90002074c07280f6810f00041c4903511ca0004043806b01764754126882881770e2402b872505fa0b348d2816f10f2456a043c00100d6015c160808707da48ec9ab408780d6015c160830726ae135406b400180ae0b0401190590b3a47e42df868d0ab205144728339061e0c5418c8001010d01ae02b82b700d6008c82c859d247616fc346832d028a1d5c228844f0fc24d4c043c75711d211c2035c32b00ae01ac91d832d23f2156482085bf01720adc1608d07010e03dc07283ab0176075400040bb8eae11c472a81810316048c73a8e7f03f639ca043c06b23f215642ab9041071202e415b82c10182090407788b7080e0a72035c3890172)))) (q (q (ReplayFast.packedGroup 6 0x42da002c01b007e00f4804823b00363a0c806803f201e04fc01e900900723e840c188c30546224444c87f70fb2006c741900d201e04fc0308183011a350c002808525f61f9417f88c302ad00fe806801b1d06012401e900900363a0c01c8fa1201a060c21f9007037a048201ec01b1d0600e47d08061201a060c0db850500de0a8c80b8891241208f431082388073403400d8e830316006c07f803d200e00fc807804f00363a0c01c900d04620234031885b1fe5013e806801b1d0600f480382310fae46bc12184d91ece013c07e403d80363a0c806803d0093070c006403d807e403c21f9009007a006c741900d031601ba01fc01b1d0640343218d43064600fc80b881900de402201fc1410037403409a80d900361114220900f2012188402482ff00ea00fc7d08081063a3fcc80b8071047a21948d7889f05124cdc2698705123e405201fc075007e04d400d844120121114807862101b20034806880702fa21944338f67235e230425e8289202a134c2f989410572183c367901080eb117c03a8135003611048048445201e188406c800d01023fcc03881910479012601f900d0092095203ac03f048a4032024c03f201a091401f817700ea468a01fc135003611048048445201e188406c900d054606b4448401b826a403449d8d3f00363bc4048809b01da002c01f8181030e3e847b381050066087c052817f234500fe42f832c8037403409a9007007e0034236823f1ece02ac06c80fb023e4024223818d00363e844038181046d006e09a818d01360124006846d007e0364082801b1312027c6018ff300e208f4430918b0fba0a6405884d3033e361a08fc0ab01f604d4803800d0886403c08f9165027503660068135201a13fc005809b01da3bc40f89007007e11b411f8f6726663e84282900908860564250900f1fe604ec31180d8847f13640c3824323020a620f8c4ff001603b47788135013640342228441201e40242818505202e3e8499983231ece3fcc0c381a1065a172411f81f084ab061c7b3424583023e8211fc6431de213fc005800d201a188c2df874d202e140c80484410942401c09d80d8847740e46a142398e9e403a11bcf3d054508d63a5810a837b135c4529181048506b6904823a8323487c15b418d8c4e18b4809828d1fe505fe18a92d082833a0c07e80ff030a05fc7b3804f1f41044e59e802282130d842bd803a81e7078c0458e74817b491c01140b7816e02f4139826f1f8502f679482711e5902de7db8fd104ea3caa043c049020a01d40c680bd028101a62cc8276807700ec5979247051500ee01d8aeb03222d4c15880b716aa1e541cb808716220ddc145866d00d22bfc1d88361108e150c2bf859d01ce455c0898b4480d319b4158879500d102de820828a8077021c1459059153203cc3698b2f002200ec05b40f38516416454c8001010e2c440c88b5316aa03cc3c68b2f02562bfc15487b1066e29240a281151f19021e1998b2f03222d4c11a8aeb055e0a2c043866d02122d147d98239015602b48218a98821306b457f834b021106b60c88333165e021c11a8aeb16a60e5412a8607168a08bc54c4109837a2d540c88b53046a2bac157828b0f2a042454c8589045e0e2c0d68b45015619bc11c86a0846b06441459059153208d457f921d02562d540798b2e846b0a2c82c8a990b0606445a982a906662cbc084879b072a2d542cf836103222d4c145866b24522d120dec333165d0646928828a82130a2c92880f3872e2d4c079860715d503ce5a985830f220e5c14582b306c2199c3358109168902de0d88a4880bb234c193402380460cac16b824f000202dc2bd80f300ba0a7c0c8824b057e064e13281ed04aa0b7a0c8c24505e60d82091c66d006d03ce16b80f3045e008a05bc023066a0b5c05b828a81e71cd4011405d80460cd402e40b7804621a49ab405d80460b0416382bf016e004402e9356816f040416082c7049d023e19b8030810f1e6c5a940318112494419880b7066a06f4018808f0136048c0c881930b7e40cc3c5874d0eae1d4c59a883707ba079c11b823501e6483420791f9010e036c00f423597920b2c11a4237912e1df45f44235958a379460941bd811206442df874d03790796186823502f208a2091d23b011102de04481930b1245441a7903f016e40cc09141cd86b20d340e6408986620cdc04440e389f2131450b880881bf0f6c28884fb029641d485081f720410226020809b01c60cd45f880230112077406f8135055e0bb41254089866a038c0c88088826b403469f893b001a13ec0bc814b201e402414190068113008c5f8808904ba032c0f68251055a3e8409a82ed058104d611f901910961d3440b864b202d038e047809b0322064c0bb8335184e2fc4011813505e6016c0718009052e0a548068f671f423fcc08181e5046e13fc0088157051e1fdc3c888910a4e0b4a11bd00d05e21414461900b2011038e02d8291046e0b940f18fb720c63dec7f982e120d21d4c3a4906d20d6038c283801104f10a4614881d104a10a468068fa11fe60c0480b874d0e9e40648078791036a0cec80480110e76103a09ac29103ba063c06f81348573104432342b788220b62151c411059d0a6e20882bc853310441ec428988220a8a121c411053108f620883fe847710441fc4231885e0c1a0f3c645060d) (q (ReplayFast.packedGroup 6 0x387c1d286e9005a0c6419881e9026603340808001074a261c09980ef01f602fc442809c82030cac005c0cb001503be00080d0819b015c3748753005a07ac07585c5012502be04f800117f61fa204fc05701ce027a056c32f0dca4d5a04fc02d03d60864075815b00020e9437489870ea604f430784f90dca034202bc001250d00fe117826480430924089826c803700043f4401380264d5c066805700421aec00980ef015a006c01f840312a900fe00980cd0d76015c01080ef015a1e2c00d843d05da341c00083390eae255404f840d007e0f74057401b8d760084056878b05da341c000926d003649dc01f8015098d006e0008653038a100c1f38e55088e006c09a88d8815b0004189816f1f921d5c3a9874d054a02b47e98fd50be6187c14d8881057103be0778101049d03be06682ed1a0e015c01080130002050c8368339021e027c0c940cd80ae004c00082c10f6604b402c8dc302864d5c06680ef0671015e00993570026015c19c414380020c4c456414180020652044c57f04960b043f5402185da016a009c08900261ecc160824b00820004010812d00b24bec00e8ebb216e42b468385e902f64d1433684490912433a010c0130f660b040208001066a0082009c08900820004176805b1a0e050c3b98d430ca6050400941438082000419a81d6807f00fc03680130ee605060e1920e80a74cec841404d80020134029413fa382001209dd04b1c221c0a09cc311072a0e4c16f92a304b904d63078940825f430485182311d7504b616087b300b20232090c1c302f2052c75e405380a603fa08fc1d3055a00140e8811d842e1e441104117822e052c0ea90b0822f427427d90a082270a043b8822082230ebc01d82770ee20942086c7a11e6e1d3c0008d0c814f076c053888c820f1e943d1833e820b050c19240f1844e074417340139a86004c75740bd820e0aea03ec6fd003e092a02cc35d049500d687c910f02ca3b92011c02321ba3afc0db90d68047008c118816521f5008e7638b411d9d0006011859d0d1a016403e80bd166200d403e8059007615ec0008b5b0f2203c2000c07d00b20004576802307061f445ac812f164503c603e80590b9e000403e805915da0dc414f83b1109223e42938fb3162608bc5a34035806a016403e80bd01b32cc40d88a9a80fb008c928802323f20004088868900462cf4086807d006a02f42a9858501b203c408288d301ed041601a8105222503c601185ef24ca100c078823481b30364088c8c9004504362df8022820b057c01d407d80462cf401a80bd00d5016602c92510045016602c8105006a00040118113153e2a2c547866d0802408c01d4059820a02f4000802300b22b945498589045e2cb48498b370272242c1958b1a80b3041414f832b06ea0434434805915222a8403e884e821b0004011829f007615ec0868589045e424c067888300fa0422086ca9f151604bc5484105820a04340d88034821b02f40008b3515ca043459b813922de23dc8ab832b23fd043605e8b3500022b9433684ff006a05dc01187d100b205bc19e803b0a521a743448fe0820b041401d8035036200d405e8001166a2b948c68b0a820b0434011405986d6008a01ac02324760cb41988023167a0cb401a810500b2008a082c03500460cb426a8023017a4944119803124c6035c2e989ce806b0cb401a80230b7e023c082875701ae408c1f7410d8b0a043201ac023065a026c2df80f90222026c00085010c12183c08592fb017a008c928833502da00d40fc41118046026c2df8105118e03e2086d1f9004504160ba887101f31d5c06b40d98002033a02cc09b00b100d605e8001006a2ddc3368671169502c62e983dd01fd02be06b8f2f01bd02b67e68fc909f63f2a01fc03f213e42bc4218eae80b7016c0c782a103b9027e04c80ef025a1d74066409186621db40d28048811b1a2417d90ce81031d3c3aa864f0e22052203ac20d06660942027c1770626013c0088154809f067c0bb9357004609741cd83810b06065c11586bb00ea094402782cb04ca025447b88fd120220e441687cd042604440d181cf015602b4978803680eb067c1999356809f01c4128824b26ae0b04027815519da005413b4071858201c4128803b0582228c12e4071822e07d414282f9044d01be2f180af1945018e10482e880c3086c1d286c303fd0126528804905d1013e011822c80931a741964039854200e201ec2af00730744002401b821a34a2009c03d007200fc30482030036070c63480130eae012403040138036070c634803f0c1200f40098038803700fc304803d00723684027801391a2004c97083f100c61d5c00d82c10dfe12740e340638eae233a027c03d0072013c3ab8061807e006c03086df0b3630c44774061858203e425086fe809f368401f860904060126029860325c100fe01f81c302963aa201fcead0462427201ec005007218cc3a787570eaa006c0278ead1d723adc0a58ea9007a1b6438286010c0a080c333800f0c6600fc02482c101f21b9c24d8eb50b4218943b7824d0bfa1cb44778e6711ce134c17088dc809f006c30282030cce003c31981c30462427436c803f00920b042d0824d11de0d543b940498dbe04742cd830b185900fe1dd80f8807b13fc28392e31ced00e601c8ead036e429201cc17903863aaa00dcebb0386) (ReplayFast.packedGroup 6 0x4a018c337025100b6008801300330cdc174400980120cbc00c4029865648740094009805a002431a800f05821d5c459802900620cac3a792fb0026147c90e8059028500c60148b7d001100a6004863511661d5c016800f0582000419c831b005200c46ce9353067e244c75d80bd1fae43040c1820a805300b40048339063618d44598757001e0b0400080591de600147eb90c10dd603c40c1802903e63aec1d992ea806300c40168009001e1e1c1a29356806300b419c800903d2030c10d86350ca204c402d80d4805b0cc400cc00906c63164017400980120064016833304f900260048019005a09f40728041001100b6007802d00621d5c0034031866600b6004827f001e00041c680c510021d92014c00f0496000413c803d044500263ab80190b8e00040188005001e0b043a78029005a0cdc3aa832f0666050c038800901c622f40b84031805a0cdc014800f04960abc01b4029801e00b48c3868905f600642e382c100521d5c84a81f720b900a600782c1000200a2016c019005a00c49ab402d803200b404c858f018e003c302827b0d0a195432e8445091d00b6000800f00b20b0417d868900531d5c86740258556022200cc0250032003c16080010eae1d546af86ed008600b464d868900be00a412b81a7007202d473881a11cb5010e28084fd0fc21ea401ac3330e6900b601a8001001e0b043ab87550dda00646af8025049613e401482b3055200e47718edb1d8a0bec01684d71ed60a0201cc1fd211a41dc0c581bc8053003c16080011d7643048518029037900d63ab80250032182c00782c1049600040368655025e18bc31980390d8200d2012c0250033003c16080010eae006201cc00f05821d5c25d9094805b003c0334029831606146af8f86804b000407f80c918b9003e000800f00520094016868301fd00be00080fc805b010401440258052010c0a0802d0072012c0128083001e093a012c02d0072012c0178029001e1e2c06280510cce00946a88020804b00a401682110f16009416f8265054e15fc1b34051805a00a4000850f00f9012e014800f00e500be34780390f16009400780010052010c017815d049e055416f8375054e0ec4423915700d21de201cc039004a0cc43a2804b0dd23e9c040805102d21fea028c0390e8a00a4000808706be0d6410e832502ce21b402887fc810f00e43a28331000200a4131825f01da1c6479740818052003c02dc38d26ad012e014800100861d5c03e874102b5010e01c82d50e72010c02587110ea61ce416a871100021d54380404b8096016a039c1250231012e012800f00720864086815d005200b4108878b0096199c198832d00420444084404b808600043ab807c8087003c01c802900861d4c049855310fe09fa021c029000200e410c8025008217540168211128217746ce804300b6238c04e80c10096098437380de80b700a402080250bba367401c873905aa178c2ea802d0002016c06087ab050e0d0c082405b805200942ee8d9d00720b542f185d5005a000409d805b018a0734082808708f9016e014800f04fd010e0148041001e00e410c802d00e601e439b921b035e09fa01cc029001e1584009402f8f421fc4053402d801e00b2014c00f005200b6086832b002500a6007802500b6000401480cb000900a60ef8bf11de6035a007cd5306661ebc000800f066e1bfc3808029005e199c016832f04220b0c44681cb016a0d941c0825d04a204540f7803b03564cd2017c02500020b74196867f09d60b9c16882a101e204fa016c251004a0b7c3d78001001e1c0432781d9007207b2014c029065e0972014c7af0002003c014833700c600b40dc8701004a0bfc194816f005e0544395874f1fc900be3d78001001e1c0401282ff1e620cdc0b783290052018c01681b903c63ef2016c33700c61ebc0008701005200940d9832f062605bc79882f101e602dc0f1849700e63eec7dc84ab1e5e0ccc3aa817908fe088a007c337004a1a3c0078063065e0b7c0aa827704ba078c184877a801f0cbc00783330085003e199802f001e1e9c01640578002103425080fd03360272007c02f03961b9c3d78759058602d41c08365005e072c1c2867d066e0cb40008667001e1b9c3d787130ed624043e681a30156015c129810b06864cd202bc71f0aba16842c88c44805f1ebc00087030c9e19241998057070a24941af83590cc6159c23b8a55005d015e779802c80870ee4108802d804a07b4128800100720b7a012c0430002009437c80570026020432786ab01ce171401680930391020600080250151015e021802500021ebc38186ff1ee60d3c0404043804a00040ce8126805b000437f875100f90096176802d065e4a8c198831b06560c64021865300ae040408e866700021e9c0e9811f03a200941aa92eb029e09b202bc0430dce1d543ab86530c8600b418c832b066207ac0f0832f0cce015c0458219015a0d5407584f9065a20240c487bf038605e4766408b82c2009409c80ef1092212c47c88171f5603a42bd828501160ab41074057865e0402021c32b06620cbc33380570f16027c05780d7017e03b402181018dde4d5a021c161004a04e40778849103a20ac47c8fab01d215bc2bd804303521e7c11240ef8762033615681ec804b09240ee82210502009438d811a817f0cac02b80af01ae))) (q (ReplayFast.packedGroup 6 0x400a90af1ea6444407684a10026010c88a80110d8e008a00ac0d7001a002401c801501da004c021802e802b3d5c26e8f4e801b0054006402f8022019c0114015802a01a40108079011e3cba006c00d03c201a402d402388e62d2a00ac0d3005d0036069800d002a008c047800b0062052c27d817920ea41bc1d981871ef900c6011808f20e207545a0908120f200c41d98f7e8063061c0054023804641c41188e9c8047052c0e18e9a802b005401740179f1e07547c94015811e00048f58e88801b034c0008023002a41fc07e87f300a6023c4b1800d000242bc1029110802b008c069804b09ba00bc04780152112258c822804512c641140df864100f202cc40c8f95013a36747ef804704d2040c0508f18802b00240698023005e023c0058079092e00d401f83b30e9e1d5c02980171f0200c4028816b06560052025c02301a60004839804b01f9014e42d874f0eae0142025c0850002427c047804b21ca258c17b404b811e000474491cb008e1fa2011c009000200840118057011e014c83987870c6a01dc8e58e890caa37c40258047125e124423981e500b1014e0298023011e000402b802100122a9c83d87870c6a01dc8e58e890caa37c40258047125e1244239822900b1014e011808f0002015c010800921ba41fc3c3863500ee472c74480530caa37c40258047076e24bc248847300b31edc5b840398002016426e909e806b00d401c402d819e00b407b866b00d5015601f80d88033428436590ec802b07ec46985c080230064344802d002a017c00e800700220074037807100c2023c02a407180821d2c28e80708023005406d805f003a001c0378689005a4b8c0088055865a03dc01d805500f603da02fc06f00be0082037c04d2311017e070800280ab09040af90dc8043008402a405780be015a011c0230242008c0378ec1154e3b22038c001092e0eec07e401b80360012037c02302f6210c86c40358ea200d2033c6db0daa44a2010c06709f60082033c06702f2052c86d406780ce437a036c14b09f643ac2378f0c80cf2d0487e402180aa06d40ea90d68023023c00280110042019c6168e5500d31d5c009406781f2004a031c669014603f2030c0010162035a02fc05f02f2052c84d405fa14a2d0484e405d962e2b1c0e08c1680b7000406f4059822e42e202bd0a7215e2a9c84f405580aa437486c826721c9015602a90fb028e444202acaa709ba4402029c00d154e40b2001d239000501462db8002809f4104001404b8256000a024c5b90005010e8d68002808340cc001403f967a000a01ed229000500e636f8002806f491c0014035927e000a018c8cf000500b682c80028053241c0014025916e000a010d263000500762ce80028037161400140198f5a000a00ac7b10005004e2df80028023161c001400fa476000a005c00324760cb2004d2510005001e3468002800b47e4001c00f000e002c009838500060e841978005033203148c38019267900160098003065e002c003800502ee003c16080b500e23dac06e86b9012a1d4c2c189010e2a1f3405581a280070b7c009800b000a05dc0078003230e0024008800f05820052001c00305ea004c008800b000a05dc00782c10496055412882650d2a0dec53d870b11ee455c41987750e52006c05a832f04ba013c03882cb064224cc181826b00b9006e007800b00260944008800505820cbc226825d114600ea009c003000e00140bb800f04964d5c400801302ba093c132802505bd004e003800502ee4d5c1c680c5034e21fc2ab81991aa2000c009834500aa018200cc06f08c90046001800b000a003c160824b02aa09dc128834919da00ec12e8011065e093a008c007000a05dc6a880828007002c003800502ee003c1608019065e0244008838d026e35442eb80210006044400e4019800e00041c8800502ee0ce4005c01906560ccc007800b067e006c0094019800e00d43d483330032002c0028177001e00043d98011020e0cac189816f1f960e7c36e801d8112099200dc011000a05dc00782c125d2050a00cc333079d002e1998029000f00140bb800f0496001c33382fb0132048a003c02d003a039c00782c10002001c00d80c70062004c19991c10032005400580fc8037006c00e4031800a05dc0184019800a05dc007935700130cbc038400780320ccc00e8009001e092c0008689003e1ad400c83a1000e0cbc073800502ee1d3407a80fd01f6347468c80a501a200e401b82b50b421c642ae8057094900e600780010d12014c0b14037800a05dc007824b00021b6c14e90bb0e3213ea003c00f000206ec003402d803a002400780010d6e0d2c344807c803b007400cc019049d00760f6800f0582092c00e80b505be05cc19980ca803b01d416f40198032000c0668005001e0b040f68371036202d416f821524162124007824b0cda0dc416088f90a8e29ec01f8250803300645cb800f019a00140bb801d03da006412580010cda0a741a58688803b4b3400cc3ad001e016400783ad0f660b04000808d000a05dc1d6800f0f664d5c063858f0002002400782c12192092c04c91ab216e491436290d0800b0ba4016801d00820064004800f0496000417d868900b2430c0f3809b066a3acc1038201000a419c19886b0805b00b4198802d00630cbc9ab402d805a00c402480630eda) (q (ReplayFast.packedGroup 4 0x142ac804f006e00041e480d7012e00343f480110fce004c05d80268027002c0348001140e111c00680fb02b2004a008c00b00d2281c22380d70002003407d81590006387c009400d801e007400186890172002c03480d70066025c50380db000a15642ab80490082013c003800107920044076825b048e00a418b800d028a00541498d49063e019200ac357074a4802006c00f000601a406d868904b2002c50380050ab2155c00083c90fc6004a001c00b000600740248037001e001c0348a0700220cb40358055005a00ec294800c8027007401b8011001e0cb4003800100260f6a001c04f001e002c00e8007009a0fd400a8441004a000c0739248802b0134007800b003a001c1fa8609000203f443784a1003e0044007832d003a012401b806a80270154294803a80230cdc000808f001619a407e801300c601a4085815300fe00ac01f833506621d34008894502d90046047806901ae0cd43f0800b000203f4085807f06621bd40098669003600fc5fd878b066e00240a68d4303f21d8c36a805c80170074005400d800242ec03391128017002c0008007007a02c2005c069001a002400080d700420054005814b09f63d4407684a10026010c00c801100da2d2a005c01501ae023c005802100f2061c2558016802b008406b800d0012) (ReplayFast.packedGroup 0 0x4801d000e00140018001009a29d2000c069001e000c34480b90016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37020 : (runProg 6 (evenMask 217) (s37020,get4 s37020 0) p37020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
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
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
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
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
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
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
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
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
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
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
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
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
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
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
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
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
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
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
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
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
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
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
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
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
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
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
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
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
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
  have good : Claims4 f s37020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,Z7498,(R u1 Z3 1)⟩,⟨(R u20 Z999 20),Z4604,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1791 u39 39),Z5708,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2531 49),Z6596,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z128 65),Z3694,(R Z7606 u104 104),(R u65 Z128 65)⟩,⟨Z1177,Z5042,Z1177,Z1177⟩,⟨Z1956,Z6008,Z1956,Z1956⟩,⟨Z2779,Z6793,Z2779,Z2779⟩⟩,⟨⟨Z406,Z3878,(R Z7776 u108 108),Z406⟩,⟨Z1380,(R (R Z5229 u15 15) u79 79),Z1380,Z1380⟩,⟨Z2196,(R Z6204 u104 104),Z2196,Z2196⟩,⟨(R Z2891 u104 104),(R Z6963 u104 104),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4238 u15 15) u79 79),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5474,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2338 45),Z6428,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3258,(R Z7220 u108 108),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3533,Z7525,(R u65 Z26 65)⟩,⟨(R u93 Z1082 93),Z4696,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1826,Z5743,Z1826,Z1826⟩,⟨(R u49 Z2578 49),(R Z6636 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3738,Z7646,(R u1 Z195 1)⟩,⟨(R u20 Z1202 20),(R (R Z5072 u15 15) u79 79),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2022 103),Z6052,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2818,Z6812,Z2818,Z2818⟩⟩,⟨⟨Z483,Z4070,(R Z7809 u104 104),Z483⟩,⟨Z1403,(R (R Z5251 u15 15) u79 79),Z1403,Z1403⟩,⟨(R Z2240 u108 108),Z6258,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z2976 124),Z7029,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 Z682 16),Z4356,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1581 93),Z5536,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6462 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u124 Z3295 124),Z7308,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,(R Z7544 u104 104),(R u1 Z43 1)⟩,⟨Z1124,(R (R Z4925 u15 15) u79 79),Z1124,Z1124⟩,⟨Z1848,Z5801,Z1848,Z1848⟩,⟨(R u113 Z2617 113),Z6673,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3799,(R Z7672 u108 108),(R u72 Z285 72)⟩,⟨(R u72 Z1241 72),Z5139,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2056 u8 8),Z6088,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2844,(R Z6841 u108 108),Z2844,Z2844⟩⟩,⟨⟨Z506,Z4162,Z7833,Z506⟩,⟨(R u29 Z1473 29),(R (R Z5273 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2268 u60 60),Z6356,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3033 124),Z7093,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4451,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5577,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z6490,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3324,Z7327,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R Z7570 u104 104),(R u1 Z90 1)⟩,⟨Z1144,Z4980,Z1144,Z1144⟩,⟨Z1925,Z5974,Z1925,Z1925⟩,⟨(R u113 Z2719 113),Z6748,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3848,(R Z7743 u104 104),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1327,(R (R Z5209 u15 15) u79 79),Z1327,Z1327⟩,⟨Z2158,(R Z6144 u108 108),Z2158,Z2158⟩,⟨Z2864,Z6876,Z2864,Z2864⟩⟩,⟨⟨Z546,(R (R Z4212 u15 15) u79 79),Z546,Z546⟩,⟨(R u93 Z1494 93),(R (R Z5309 u15 15) u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),Z6394,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u62 Z3169 62),(R Z7180 u104 104),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z936,Z4527,Z936,Z936⟩,⟨Z1749,Z5646,Z1749,Z1749⟩,⟨(R u113 Z2514 113),Z6558,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3376,(R Z7378 u108 108),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3472,Z7503,(R u1 Z10 1)⟩,⟨(R u20 Z1008 20),Z4652,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1799,Z5716,Z1799,Z1799⟩,⟨(R u113 Z2551 113),(R Z6608 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z141,Z3710,(R Z7612 u108 108),Z141⟩,⟨Z1183,Z5053,Z1183,Z1183⟩,⟨Z1969,Z6018,Z1969,Z1969⟩,⟨(R Z2784 u126 126),(R Z6798 u104 104),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u65 Z441 65),Z3882,Z7786,(R u65 Z441 65)⟩,⟨(R Z1384 u28 28),(R (R Z5235 u15 15) u79 79),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2209,Z6212,Z2209,Z2209⟩,⟨(R u113 Z2927 113),(R Z6975 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z580,Z4318,Z580,Z580⟩,⟨(R u93 Z1531 93),Z5489,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),Z6436,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3263,Z7232,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,Z7530,(R u65 Z30 65)⟩,⟨Z1107,Z4906,Z1107,Z1107⟩,⟨Z1830,Z5756,Z1830,Z1830⟩,⟨(R u49 Z2589 49),(R Z6644 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z244,Z3759,Z7655,Z244⟩,⟨(R u20 Z1208 20),Z5097,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6064,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2822,Z6819,Z2822,Z2822⟩⟩,⟨⟨Z489,Z4096,(R Z7818 u108 108),Z489⟩,⟨(R u92 Z1442 92),(R (R Z5257 u15 15) u79 79),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2246,Z6270,Z2246,Z2246⟩,⟨Z2999,Z7055,Z2999,Z2999⟩⟩,⟨⟨(R Z719 u80 80),Z4378,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1594 93),Z5542,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u16 Z2442 16),(R Z6468 u108 108),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3299,(R Z7313 u108 108),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R Z7548 u108 108),(R u65 Z63 65)⟩,⟨Z1132,(R (R Z4930 u15 15) u79 79),Z1132,Z1132⟩,⟨(R (R Z1866 u104 104) u108 108),Z5839,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u124 Z2659 124),Z6680,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u72 Z289 72),Z3816,Z7677,(R u72 Z289 72)⟩,⟨(R Z1249 u84 84),Z5147,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u109 Z2116 109),Z6102,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2848,(R Z6849 u108 108),Z2848,Z2848⟩⟩,⟨⟨Z510,Z4174,Z7844,Z510⟩,⟨(R u29 Z1478 29),(R (R Z5280 u15 15) u79 79),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2302 45),Z6368,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 (R u92 Z3082 92) 124),(R Z7110 u104 104),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4467,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5602,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2495 49),(R Z6537 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3333,(R Z7335 u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3651,Z7575,(R u1 Z100 1)⟩,⟨Z1148,Z4997,Z1148,Z1148⟩,⟨Z1934,Z5982,Z1934,Z1934⟩,⟨(R u62 Z2742 62),(R Z6756 u104 104),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u103 Z342 103),Z3854,(R Z7750 u108 108),(R u103 Z342 103)⟩,⟨(R Z1333 u28 28),(R (R Z5213 u15 15) u79 79),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2170,Z6152,Z2170,Z2170⟩,⟨Z2868,Z6887,Z2868,Z2868⟩⟩,⟨⟨Z558,(R (R Z4216 u15 15) u79 79),Z558,Z558⟩,⟨(R u93 Z1498 93),Z5432,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),Z6401,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u62 (R Z3182 u61 61) 62),Z7205,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z979,Z4550,Z979,Z979⟩,⟨Z1755,Z5657,Z1755,Z1755⟩,⟨(R u113 Z2518 113),Z6565,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3385,Z7383,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,Z7507,(R u1 Z18 1)⟩,⟨(R (R u20 Z1015 20) u28 28),Z4658,(R (R u20 Z1015 20) u28 28),(R (R u20 Z1015 20) u28 28)⟩,⟨Z1818,Z5724,Z1818,Z1818⟩,⟨(R u113 Z2555 113),(R Z6618 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3725,Z7622,(R u72 Z174 72)⟩,⟨Z1193,(R (R Z5061 u15 15) u79 79),Z1193,Z1193⟩,⟨(R Z1973 u104 104),Z6026,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2791,Z6802,Z2791,Z2791⟩⟩,⟨⟨Z459,Z3886,(R (R Z7797 u104 104) u108 108),Z459⟩,⟨(R u92 Z1390 92),(R (R Z5240 u15 15) u79 79),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2229,Z6226,Z2229,Z2229⟩,⟨Z2942,Z7004,Z2942,Z2942⟩⟩,⟨⟨(R u92 Z599 92),Z4327,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1553,Z5510,Z1553,Z1553⟩,⟨(R Z2381 u126 126),Z6444,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨(R u62 Z3268 62),(R (R Z7265 u104 104) u108 108),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩⟩,⟨⟨⟨Z35,Z3569,Z7534,Z35⟩,⟨Z1115,Z4911,Z1115,Z1115⟩,⟨Z1834,Z5769,Z1834,Z1834⟩,⟨(R u113 Z2603 113),Z6658,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3764,(R Z7661 u104 104),(R Z269 u8 8)⟩,⟨Z1216,Z5110,Z1216,Z1216⟩,⟨Z2042,(R Z6072 u104 104),Z2042,Z2042⟩,⟨(R u103 Z2829 103),Z6823,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z497,(R (R Z4122 u15 15) u79 79),(R Z7823 u108 108),Z497⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z5262 u15 15) u79 79),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨Z2253,Z6282,Z2253,Z2253⟩,⟨(R Z3023 u60 60),Z7083,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z789 16),Z4418,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1628 u28 28),Z5552,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u16 Z2454 16),Z6476,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨(R u124 Z3309 124),Z7317,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,Z7553,(R u65 Z67 65)⟩,⟨Z1136,(R (R Z4936 u15 15) u79 79),Z1136,Z1136⟩,⟨(R (R Z1870 u104 104) u108 108),Z5865,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u124 Z2668 124),Z6688,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z298,Z3823,Z7684,Z298⟩,⟨(R u93 Z1287 93),Z5160,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,Z6120,Z2133,Z2133⟩,⟨Z2853,(R Z6857 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z522,(R (R Z4198 u15 15) u79 79),Z522,Z522⟩,⟨(R u93 Z1486 93),(R (R Z5293 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),Z6377,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3089 124),Z7131,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u20 Z894 20),Z4492,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1712,Z5618,Z1712,Z1712⟩,⟨(R u113 Z2506 113),(R Z6542 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3351,Z7339,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3674,(R Z7589 u104 104),(R u1 Z104 1)⟩,⟨Z1155,Z5007,Z1155,Z1155⟩,⟨Z1941,Z5994,Z1941,Z1941⟩,⟨(R u62 Z2754 62),Z6763,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u72 Z385 72),Z3861,Z7758,(R u72 Z385 72)⟩,⟨(R u92 Z1344 92),(R (R Z5218 u15 15) u79 79),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2182,Z6182,Z2182,Z2182⟩,⟨Z2875,Z6947,Z2875,Z2875⟩⟩,⟨⟨Z562,(R (R Z4226 u15 15) u79 79),Z562,Z562⟩,⟨(R u29 Z1502 29),Z5455,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),Z6412,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3228,Z7209,Z3228,Z3228⟩⟩,⟨⟨(R Z985 u84 84),Z4563,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1761,Z5666,Z1761,Z1761⟩,⟨(R u49 Z2523 49),(R Z6574 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3413,Z7391,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3515,Z7511,(R u65 Z22 65)⟩,⟨(R u29 Z1051 29),Z4676,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1822,Z5737,Z1822,Z1822⟩,⟨Z2574,(R Z6630 u108 108),Z2574,Z2574⟩⟩,⟨⟨Z182,Z3732,Z7631,Z182⟩,⟨Z1198,(R (R Z5066 u15 15) u79 79),Z1198,Z1198⟩,⟨(R u103 Z2015 103),Z6038,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2813 u39 39),Z6806,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z473,(R (R Z4055 u15 15) u79 79),(R Z7803 u104 104),Z473⟩,⟨(R u92 Z1394 92),(R (R Z5246 u15 15) u79 79),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R Z2236 u108 108),Z6242,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u62 Z2964 62),(R Z7016 u108 108),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4346,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1564 29),Z5527,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),Z6454,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u62 Z3278 62),(R Z7277 u108 108),(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R Z7540 u104 104),(R u1 Z39 1)⟩,⟨Z1119,Z4920,Z1119,Z1119⟩,⟨Z1838,Z5779,Z1838,Z1838⟩,⟨(R u113 Z2613 113),Z6666,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3793,(R Z7667 u108 108),(R u72 Z276 72)⟩,⟨Z1231,Z5122,Z1231,Z1231⟩,⟨(R (R Z2052 u8 8) u39 39),Z6080,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2835,Z6827,Z2835,Z2835⟩⟩,⟨⟨Z501,Z4134,(R Z7827 u108 108),Z501⟩,⟨(R u92 (R Z1460 u84 84) 92),(R (R Z5268 u15 15) u79 79),(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R Z2263 u60 60),Z6350,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3029 124),(R Z7088 u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u15 15) 16),Z4442,(R u16 (R (R Z799 u8 8) u15 15) 16),(R u16 (R (R Z799 u8 8) u15 15) 16)⟩,⟨(R u92 Z1643 92),Z5567,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z6484,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3319,Z7323,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,Z7558,(R u65 Z71 65)⟩,⟨Z1140,Z4961,Z1140,Z1140⟩,⟨(R u109 Z1906 109),Z5958,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),Z6712,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3829,(R Z7734 u108 108),(R (R Z323 u8 8) u39 39)⟩,⟨Z1304,Z5179,Z1304,Z1304⟩,⟨Z2151,Z6132,Z2151,Z2151⟩,⟨Z2858,(R Z6865 u108 108),Z2858,Z2858⟩⟩,⟨⟨(R Z537 u15 15),(R (R Z4207 u15 15) u79 79),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u93 Z1490 93),(R (R Z5299 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),Z6384,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7154 u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R Z931 u84 84),Z4514,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1734,Z5634,Z1734,Z1734⟩,⟨(R u113 Z2510 113),Z6550,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3359,Z7356,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3689,(R Z7597 u104 104),(R u65 Z118 65)⟩,⟨Z1171,Z5022,Z1171,Z1171⟩,⟨Z1947,(R Z6001 u108 108),Z1947,Z1947⟩,⟨Z2770,Z6770,Z2770,Z2770⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3874,Z7765,(R (R u72 Z402 72) u104 104)⟩,⟨(R u92 Z1349 92),(R (R Z5224 u15 15) u79 79),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R Z2186 u108 108),Z6193,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2884,(R Z6952 u108 108),Z2884,Z2884⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4232 u15 15) u79 79),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1506 29),Z5463,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),(R Z6420 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3235 u61 61),Z7214,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R u20 Z992 20),Z4576,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1786 u39 39),Z5693,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2527 49),Z6582,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3427,(R Z7493 u104 104),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,Z7499,(R u1 Z4 1)⟩,⟨(R u20 Z1001 20),Z4606,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u103 Z1796 103),Z5710,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2532 49),Z6600,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3696,(R Z7607 u104 104),(R u65 Z129 65)⟩,⟨Z1179,Z5043,Z1179,Z1179⟩,⟨Z1957,Z6010,Z1957,Z1957⟩,⟨(R Z2781 u126 126),Z6794,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u1 Z408 1),Z3879,(R Z7778 u108 108),(R u1 Z408 1)⟩,⟨(R Z1381 u28 28),(R (R Z5230 u15 15) u79 79),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2197,(R Z6206 u108 108),Z2197,Z2197⟩,⟨(R Z2892 u104 104),Z6970,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z574,(R (R Z4239 u15 15) u79 79),Z574,Z574⟩,⟨(R u93 Z1527 93),Z5476,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6430,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3259,Z7224,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3534,Z7526,(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),Z4706,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1827,Z5746,Z1827,Z1827⟩,⟨(R u49 Z2579 49),(R Z6638 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3739,Z7651,(R u65 Z221 65)⟩,⟨Z1203,Z5088,Z1203,Z1203⟩,⟨(R (R u103 Z2024 103) u104 104),Z6054,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2819 103),Z6813,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z485,Z4087,(R Z7810 u104 104),Z485⟩,⟨Z1406,(R (R Z5252 u15 15) u79 79),Z1406,Z1406⟩,⟨Z2241,(R Z6262 u104 104),Z2241,Z2241⟩,⟨(R u124 Z2986 124),Z7030,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z696,Z4367,Z696,Z696⟩,⟨(R u93 Z1583 93),Z5537,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2420 109),(R Z6464 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u124 Z3296 124),Z7310,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R Z7545 u104 104),(R u1 Z44 1)⟩,⟨Z1125,(R (R Z4926 u15 15) u79 79),Z1125,Z1125⟩,⟨Z1854,Z5803,Z1854,Z1854⟩,⟨Z2628,Z6674,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z286 72),Z3800,Z7673,(R u72 Z286 72)⟩,⟨Z1242,Z5141,Z1242,Z1242⟩,⟨(R u45 Z2084 45),Z6090,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2845,Z6842,Z2845,Z2845⟩⟩,⟨⟨Z507,Z4164,Z7835,Z507⟩,⟨(R u29 Z1474 29),(R (R Z5276 u15 15) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),Z6362,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3034 124),Z7094,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4454,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5580,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z6492,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3326,Z7328,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R Z7571 u108 108),(R u1 Z91 1)⟩,⟨Z1145,Z4986,Z1145,Z1145⟩,⟨Z1928,Z5976,Z1928,Z1928⟩,⟨(R u113 Z2720 113),Z6750,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3849,(R Z7747 u104 104),(R u72 Z332 72)⟩,⟨(R Z1328 u28 28),(R (R Z5210 u15 15) u79 79),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2159,Z6146,Z2159,Z2159⟩,⟨Z2865,Z6877,Z2865,Z2865⟩⟩,⟨⟨Z547,(R (R Z4213 u15 15) u79 79),Z547,Z547⟩,⟨(R u93 Z1495 93),Z5421,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),Z6397,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u62 Z3176 62),(R Z7181 u108 108),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u20 Z941 20),Z4531,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1750,Z5653,Z1750,Z1750⟩,⟨(R u113 Z2515 113),Z6560,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3380,(R Z7380 u108 108),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,(R Z7504 u104 104),(R u1 Z12 1)⟩,⟨(R (R u20 Z1010 20) u28 28),Z4654,(R (R u20 Z1010 20) u28 28),(R (R u20 Z1010 20) u28 28)⟩,⟨(R u103 Z1808 103),Z5718,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2552 113),(R Z6610 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3716,(R Z7614 u108 108),(R u20 Z161 20)⟩,⟨Z1184,(R (R Z5058 u15 15) u79 79),Z1184,Z1184⟩,⟨Z1970,Z6020,Z1970,Z1970⟩,⟨(R Z2785 u126 126),(R Z6799 u108 108),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z3883,Z7789,(R u65 Z446 65)⟩,⟨(R Z1385 u28 28),(R (R Z5236 u15 15) u79 79),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2210,Z6214,Z2210,Z2210⟩,⟨(R u113 Z2933 113),(R Z6994 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z583 16),Z4319,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1532 93),Z5494,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),Z6438,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3264,Z7236,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,(R Z7531 u104 104),(R u65 Z31 65)⟩,⟨Z1108,Z4907,Z1108,Z1108⟩,⟨Z1831,Z5757,Z1831,Z1831⟩,⟨(R u49 Z2590 49),(R Z6652 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z247,Z3761,Z7658,Z247⟩,⟨Z1210,Z5098,Z1210,Z1210⟩,⟨(R (R u103 Z2028 103) u104 104),Z6065,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2823 103),Z6820,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z491,Z4102,(R Z7819 u108 108),Z491⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R Z5258 u15 15) u79 79),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨Z2247,Z6274,Z2247,Z2247⟩,⟨Z3018,Z7056,Z3018,Z3018⟩⟩,⟨⟨(R Z720 u80 80),Z4396,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1604 u79 79),Z5544,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u16 Z2444 16),Z6470,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3300,Z7314,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R Z7550 u108 108),(R u65 Z64 65)⟩,⟨Z1133,(R (R Z4931 u15 15) u79 79),Z1133,Z1133⟩,⟨(R Z1867 u104 104),Z5843,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2660,Z6682,Z2660,Z2660⟩⟩,⟨⟨Z290,Z3817,Z7678,Z290⟩,⟨(R u29 Z1255 29),Z5151,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z6106,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2850,Z6850,Z2850,Z2850⟩⟩,⟨⟨Z511,Z4186,Z7846,Z511⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5281 u15 15) u79 79),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2303 45),(R Z6370 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3083 124),(R Z7111 u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4470,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5603,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2496 49),(R Z6538 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3335,(R Z7336 u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3660,Z7576,(R u1 Z101 1)⟩,⟨Z1149,Z5002,Z1149,Z1149⟩,⟨Z1936,Z5984,Z1936,Z1936⟩,⟨(R u62 Z2748 62),(R Z6757 u108 108),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u103 Z345 103),Z3855,Z7754,(R u103 Z345 103)⟩,⟨(R u92 Z1335 92),(R (R Z5215 u15 15) u79 79),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2171,Z6158,Z2171,Z2171⟩,⟨Z2870,Z6903,Z2870,Z2870⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4218 u15 15) u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1499 93),Z5437,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),Z6402,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7206,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z980,Z4551,Z980,Z980⟩,⟨Z1756,Z5658,Z1756,Z1756⟩,⟨(R u113 Z2519 113),Z6568,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3386,Z7386,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,Z7508,(R u65 Z19 65)⟩,⟨Z1042,Z4659,Z1042,Z1042⟩,⟨Z1819,Z5732,Z1819,Z1819⟩,⟨(R u113 Z2556 113),(R Z6620 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z176,Z3726,Z7625,Z176⟩,⟨Z1195,(R (R Z5062 u15 15) u79 79),Z1195,Z1195⟩,⟨(R Z1974 u104 104),Z6028,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2794,Z6803,Z2794,Z2794⟩⟩,⟨⟨Z462,Z4050,(R (R Z7798 u104 104) u108 108),Z462⟩,⟨(R u92 Z1391 92),(R (R Z5241 u15 15) u79 79),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2232,Z6232,Z2232,Z2232⟩,⟨Z2946,(R (R Z7009 u104 104) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u92 Z605 92),Z4334,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u29 Z1554 29),Z5516,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z6445,Z2382,Z2382⟩,⟨Z3272,(R Z7266 u104 104),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,Z7535,(R u1 Z36 1)⟩,⟨Z1116,Z4912,Z1116,Z1116⟩,⟨Z1835,Z5770,Z1835,Z1835⟩,⟨(R u113 Z2604 113),Z6660,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3765,(R Z7662 u104 104),(R Z270 u8 8)⟩,⟨(R u20 Z1219 20),Z5111,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2044,(R Z6074 u108 108),Z2044,Z2044⟩,⟨(R u103 Z2830 103),Z6824,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z498,(R (R Z4123 u15 15) u79 79),(R Z7824 u108 108),Z498⟩,⟨(R u124 (R u92 Z1452 92) 124),(R (R Z5263 u15 15) u79 79),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨Z2255,Z6286,Z2255,Z2255⟩,⟨Z3025,Z7085,Z3025,Z3025⟩⟩,⟨⟨(R u16 Z790 16),Z4422,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u92 Z1637 92),Z5553,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u16 Z2455 16),Z6478,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R Z3314 u126 126),Z7318,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,Z7554,(R u65 Z68 65)⟩,⟨Z1137,Z4952,Z1137,Z1137⟩,⟨Z1871,(R Z5922 u104 104),Z1871,Z1871⟩,⟨(R u124 Z2671 124),Z6690,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z300,Z3825,Z7686,Z300⟩,⟨(R u93 Z1292 93),Z5172,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,Z6122,Z2136,Z2136⟩,⟨Z2854,(R Z6862 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R Z533 u15 15),(R (R Z4202 u15 15) u79 79),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u93 Z1487 93),(R (R Z5294 u15 15) u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z6378,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u92 Z3091 92) 124),(R (R Z7145 u104 104) u108 108),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z908,Z4494,Z908,Z908⟩,⟨Z1723,Z5620,Z1723,Z1723⟩,⟨(R u113 Z2507 113),(R Z6544 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3352,Z7340,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,(R Z7590 u108 108),(R u65 Z115 65)⟩,⟨Z1158,Z5012,Z1158,Z1158⟩,⟨Z1943,Z5996,Z1943,Z1943⟩,⟨Z2757,Z6765,Z2757,Z2757⟩⟩,⟨⟨(R u72 Z391 72),Z3866,Z7759,(R u72 Z391 72)⟩,⟨(R u92 Z1345 92),(R (R Z5221 u15 15) u79 79),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R Z2183 u108 108),Z6184,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2877,Z6949,Z2877,Z2877⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4227 u15 15) u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1503 29),Z5457,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),Z6414,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3229,Z7210,Z3229,Z3229⟩⟩,⟨⟨(R Z986 u84 84),Z4566,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1762,Z5671,Z1762,Z1762⟩,⟨(R u49 Z2524 49),(R Z6576 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,Z7489,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3527,Z7522,(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),Z4678,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1823,Z5738,Z1823,Z1823⟩,⟨Z2575,(R Z6632 u108 108),Z2575,Z2575⟩⟩,⟨⟨(R u72 Z185 72),Z3733,Z7643,(R u72 Z185 72)⟩,⟨Z1199,(R (R Z5067 u15 15) u79 79),Z1199,Z1199⟩,⟨(R u103 Z2016 103),Z6045,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2815,Z6808,Z2815,Z2815⟩⟩,⟨⟨Z475,(R (R Z4056 u15 15) u79 79),(R Z7804 u104 104),Z475⟩,⟨(R u92 Z1395 92),(R (R Z5247 u15 15) u79 79),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R Z2237 u108 108),Z6246,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u62 Z2965 62),(R Z7017 u108 108),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4350,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),Z5532,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2409 109),Z6456,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u62 Z3279 62),Z7285,(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R Z7541 u104 104),(R u1 Z40 1)⟩,⟨Z1120,(R (R Z4922 u15 15) u79 79),Z1120,Z1120⟩,⟨Z1841,Z5782,Z1841,Z1841⟩,⟨(R u113 Z2614 113),Z6668,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3794,(R Z7668 u108 108),(R u72 Z277 72)⟩,⟨(R u72 Z1235 72),Z5126,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6082,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2840,Z6828,Z2840,Z2840⟩⟩,⟨⟨Z502,Z4138,(R Z7828 u108 108),Z502⟩,⟨(R u29 Z1469 29),(R (R Z5270 u15 15) u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2265 u60 60),Z6352,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 Z3030 124),Z7089,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 (R (R Z802 u8 8) u15 15) 16),Z4446,(R u16 (R (R Z802 u8 8) u15 15) 16),(R u16 (R (R Z802 u8 8) u15 15) 16)⟩,⟨(R u92 Z1645 92),Z5568,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6486,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3320,(R Z7324 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z87,Z3639,Z7559,Z87⟩,⟨Z1141,Z4965,Z1141,Z1141⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5960,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2708 113),Z6730,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R Z324 u8 8) u15 15) u39 39),Z3830,Z7735,(R (R (R Z324 u8 8) u15 15) u39 39)⟩,⟨Z1307,Z5183,Z1307,Z1307⟩,⟨Z2152,Z6136,Z2152,Z2152⟩,⟨Z2859,(R Z6868 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R Z538 u15 15),(R (R Z4209 u15 15) u79 79),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u93 Z1491 93),(R (R Z5302 u15 15) u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),Z6386,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7165,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z932 u84 84),Z4518,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1735,Z5637,Z1735,Z1735⟩,⟨(R u113 Z2511 113),Z6552,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3372,Z7364,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3690,(R Z7598 u108 108),(R u65 Z125 65)⟩,⟨Z1172,Z5036,Z1172,Z1172⟩,⟨Z1948,(R Z6002 u108 108),Z1948,Z1948⟩,⟨Z2772,(R Z6771 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z3875,(R (R Z7769 u104 104) u108 108),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨Z1353,(R (R Z5225 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2187,Z6194,Z2187,Z2187⟩,⟨(R Z2887 u104 104),Z6953,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z567,(R (R Z4234 u15 15) u79 79),Z567,Z567⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5464,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6422 u108 108),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R Z3237 u61 61),Z7215,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u20 Z993 20),Z4593,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1787 u39 39),Z5694,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2528 49),Z6584,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3430,(R Z7494 u108 108),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,Z7500,(R u1 Z5 1)⟩,⟨(R u20 Z1002 20),Z4608,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u103 Z1797 103),Z5711,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2549 113),(R (R Z6604 u104 104) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3707,(R Z7608 u104 104),(R u65 Z130 65)⟩,⟨Z1180,Z5047,Z1180,Z1180⟩,⟨Z1967,Z6012,Z1967,Z1967⟩,⟨(R Z2782 u126 126),Z6796,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R Z7781 u108 108),(R u65 Z434 65)⟩,⟨(R Z1382 u28 28),(R (R Z5231 u15 15) u79 79),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2198,(R Z6208 u108 108),Z2198,Z2198⟩,⟨(R u49 Z2895 49),Z6973,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4250 u15 15) u79 79),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1528 93),Z5477,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),Z6432,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3260,Z7226,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3536,Z7527,(R u65 Z28 65)⟩,⟨Z1091,Z4718,Z1091,Z1091⟩,⟨Z1828,Z5749,Z1828,Z1828⟩,⟨(R u49 Z2586 49),(R Z6640 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,(R Z7652 u104 104),(R u65 Z226 65)⟩,⟨Z1205,Z5093,Z1205,Z1205⟩,⟨(R (R u103 Z2025 103) u104 104),Z6056,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2820,Z6815,Z2820,Z2820⟩⟩,⟨⟨Z486,Z4094,(R Z7811 u104 104),Z486⟩,⟨Z1412,(R (R Z5253 u15 15) u79 79),Z1412,Z1412⟩,⟨Z2243,(R Z6264 u104 104),Z2243,Z2243⟩,⟨(R u124 Z2988 124),Z7039,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z714,Z4370,Z714,Z714⟩,⟨(R u93 Z1590 93),Z5538,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6465 u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u124 Z3297 124),Z7311,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R Z7546 u108 108),(R u1 Z45 1)⟩,⟨Z1128,(R (R Z4927 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1860,Z5807,Z1860,Z1860⟩,⟨(R u20 Z2647 20),Z6676,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u72 Z287 72),Z3811,Z7674,(R u72 Z287 72)⟩,⟨(R u72 Z1243 72),Z5142,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u109 Z2110 109),Z6092,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2846,Z6847,Z2846,Z2846⟩⟩,⟨⟨Z508,Z4168,Z7836,Z508⟩,⟨(R u29 Z1475 29),(R (R Z5278 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2299 45),Z6364,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3035 124),(R Z7099 u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4455,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5593,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2491 49),Z6534,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3327,Z7331,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3647,Z7572,(R u1 Z92 1)⟩,⟨Z1146,Z4990,Z1146,Z1146⟩,⟨Z1930,Z5978,Z1930,Z1930⟩,⟨Z2731,Z6751,Z2731,Z2731⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3850,(R Z7748 u108 108),(R u103 (R u72 Z333 72) 103)⟩,⟨(R Z1329 u28 28),(R (R Z5211 u15 15) u79 79),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2161,Z6148,Z2161,Z2161⟩,⟨Z2866,Z6880,Z2866,Z2866⟩⟩,⟨⟨Z548,(R (R Z4214 u15 15) u79 79),Z548,Z548⟩,⟨(R u93 Z1496 93),Z5422,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),Z6398,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u62 (R Z3180 u61 61) 62),Z7202,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨(R u20 Z942 20),Z4534,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1751,Z5654,Z1751,Z1751⟩,⟨(R u113 Z2516 113),Z6562,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3382,(R Z7381 u108 108),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3496,(R Z7505 u108 108),(R u1 Z15 1)⟩,⟨(R (R u20 Z1013 20) u28 28),Z4655,(R (R u20 Z1013 20) u28 28),(R (R u20 Z1013 20) u28 28)⟩,⟨(R u103 Z1809 103),Z5719,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2553 113),(R Z6612 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3718,(R Z7617 u108 108),(R Z163 u8 8)⟩,⟨Z1187,(R (R Z5059 u15 15) u79 79),Z1187,Z1187⟩,⟨(R Z1971 u104 104),Z6022,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2786 u126 126),Z6800,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z3884,Z7790,(R u65 Z447 65)⟩,⟨(R u92 Z1388 92),(R (R Z5237 u15 15) u79 79),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2211,Z6218,Z2211,Z2211⟩,⟨(R u113 Z2934 113),Z6995,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z593,Z4322,Z593,Z593⟩,⟨(R u93 Z1534 93),Z5499,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),Z6440,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u62 Z3266 62),Z7237,(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R Z7532 u108 108),(R u65 Z32 65)⟩,⟨Z1111,Z4908,Z1111,Z1111⟩,⟨Z1832,Z5760,Z1832,Z1832⟩,⟨(R u49 Z2591 49),Z6654,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z267,Z3762,Z7659,Z267⟩,⟨(R u20 Z1212 20),Z5101,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2029 103),Z6068,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2827 103),(R Z6821 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z492,Z4103,(R Z7821 u108 108),Z492⟩,⟨(R u92 Z1445 92),(R (R Z5259 u15 15) u79 79),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2249,Z6276,Z2249,Z2249⟩,⟨(R Z3020 u60 60),Z7064,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z721 u80 80),Z4402,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1606,Z5546,Z1606,Z1606⟩,⟨Z2452,Z6472,Z2452,Z2452⟩,⟨(R u124 Z3307 124),Z7315,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R Z7551 u108 108),(R u65 Z65 65)⟩,⟨Z1134,(R (R Z4932 u15 15) u79 79),Z1134,Z1134⟩,⟨(R Z1868 u108 108),Z5853,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u124 Z2662 124),Z6684,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z291,Z3818,Z7680,Z291⟩,⟨(R u93 Z1281 93),Z5152,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z6114,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2851,Z6855,Z2851,Z2851⟩⟩,⟨⟨Z512,(R (R Z4194 u15 15) u79 79),Z7848,Z512⟩,⟨(R u93 Z1484 93),(R (R Z5284 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2305 45),(R Z6374 u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7117,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4486,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5604,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2498 49),(R Z6540 u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3337,Z7337,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3671,Z7577,(R u1 Z102 1)⟩,⟨Z1152,Z5005,Z1152,Z1152⟩,⟨Z1937,Z5990,Z1937,Z1937⟩,⟨(R u62 Z2749 62),Z6758,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u72 Z380 72),Z3856,Z7755,(R u72 Z380 72)⟩,⟨(R u92 Z1336 92),(R (R Z5216 u15 15) u79 79),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2179,Z6170,Z2179,Z2179⟩,⟨Z2871,Z6918,Z2871,Z2871⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4219 u15 15) u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1500,Z5438,Z1500,Z1500⟩,⟨(R u109 Z2328 109),Z6404,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3211,(R Z7207 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z983 u84 84),Z4554,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1759,Z5659,Z1759,Z1759⟩,⟨(R u113 Z2521 113),(R Z6572 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3390,Z7387,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,Z7509,(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),Z4671,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1820,Z5733,Z1820,Z1820⟩,⟨(R u113 Z2557 113),(R Z6624 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3727,Z7626,(R u72 Z178 72)⟩,⟨Z1196,(R (R Z5063 u15 15) u79 79),Z1196,Z1196⟩,⟨Z1975,Z6032,Z1975,Z1975⟩,⟨Z2796,Z6804,Z2796,Z2796⟩⟩,⟨⟨Z471,Z4051,(R (R Z7799 u104 104) u108 108),Z471⟩,⟨(R u92 Z1392 92),(R (R Z5242 u15 15) u79 79),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2233,Z6238,Z2233,Z2233⟩,⟨(R u62 Z2952 62),(R Z7010 u104 104),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4336,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1555 29),Z5521,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z6446,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3273,(R Z7272 u108 108),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,Z7537,(R u1 Z37 1)⟩,⟨Z1117,Z4916,Z1117,Z1117⟩,⟨Z1836,Z5774,Z1836,Z1836⟩,⟨(R u113 Z2605 113),Z6662,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3767,(R Z7663 u104 104),(R Z273 u8 8)⟩,⟨Z1229,Z5116,Z1229,Z1229⟩,⟨Z2047,(R Z6076 u108 108),Z2047,Z2047⟩,⟨(R u103 Z2832 103),Z6825,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z499,(R (R Z4124 u15 15) u79 79),(R Z7825 u108 108),Z499⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z5264 u15 15) u79 79),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨Z2257,Z6290,Z2257,Z2257⟩,⟨(R u124 Z3026 124),Z7086,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z793 16),Z4426,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u92 Z1639 92),Z5554,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨Z2456,Z6480,Z2456,Z2456⟩,⟨Z3317,Z7319,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,Z7555,(R u65 Z69 65)⟩,⟨Z1138,Z4957,Z1138,Z1138⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5954,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2677 u84 84),Z6694,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z3826,Z7687,(R (R Z321 u8 8) u15 15)⟩,⟨(R u93 Z1293 93),Z5173,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2138,Z6124,Z2138,Z2138⟩,⟨Z2856,(R Z6863 u108 108),Z2856,Z2856⟩⟩,⟨⟨(R Z534 u15 15),(R (R Z4203 u15 15) u79 79),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u93 Z1488 93),(R (R Z5297 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z6380,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z7148 u104 104),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z926,Z4498,Z926,Z926⟩,⟨Z1729,Z5621,Z1729,Z1729⟩,⟨(R u113 Z2508 113),Z6546,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3353,Z7341,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,Z7591,(R u65 Z116 65)⟩,⟨Z1167,Z5014,Z1167,Z1167⟩,⟨Z1945,(R Z5998 u104 104),Z1945,Z1945⟩,⟨Z2763,Z6766,Z2763,Z2763⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3868,Z7761,(R (R u72 Z400 72) u80 80)⟩,⟨(R u92 Z1347 92),(R (R Z5222 u15 15) u79 79),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R Z2184 u108 108),Z6186,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2879,Z6950,Z2879,Z2879⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4229 u15 15) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5459,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6416,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R Z3233 u61 61),Z7212,(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨Z988,Z4568,Z988,Z988⟩,⟨Z1763,Z5679,Z1763,Z1763⟩,⟨(R u49 Z2525 49),Z6578,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3420,Z7491,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,(R Z7523 u104 104),(R u65 Z24 65)⟩,⟨(R u93 Z1076 93),Z4692,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,Z5739,Z1824,Z1824⟩,⟨(R u49 Z2576 49),(R Z6633 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3735,(R Z7644 u104 104),(R Z191 u84 84)⟩,⟨Z1200,(R (R Z5068 u15 15) u79 79),Z1200,Z1200⟩,⟨(R u103 Z2020 103),Z6046,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u103 Z2816 103),(R Z6810 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z478,Z4062,(R Z7807 u104 104),Z478⟩,⟨(R u92 Z1396 92),(R (R Z5248 u15 15) u79 79),(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R Z2238 u108 108),Z6254,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2970 u60 60),(R Z7018 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4354,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1568 29),Z5533,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6458,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u62 Z3280 62),Z7286,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3593,(R Z7542 u104 104),(R u1 Z41 1)⟩,⟨Z1121,(R (R Z4923 u15 15) u79 79),Z1121,Z1121⟩,⟨Z1843,Z5797,Z1843,Z1843⟩,⟨(R u113 Z2615 113),Z6670,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z281,Z3795,(R Z7669 u108 108),Z281⟩,⟨Z1236,Z5127,Z1236,Z1236⟩,⟨(R (R Z2054 u8 8) u39 39),Z6084,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2841,Z6839,Z2841,Z2841⟩⟩,⟨⟨Z503,Z4146,(R Z7829 u108 108),Z503⟩,⟨(R u29 Z1470 29),(R (R Z5271 u15 15) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2266 u60 60),Z6353,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3031 124),Z7090,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4447,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u92 Z1650 92),Z5571,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6488,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3321,(R Z7325 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3641,Z7560,Z88⟩,⟨Z1142,Z4970,Z1142,Z1142⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5962,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2713 113),Z6734,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),Z3843,(R (R Z7741 u104 104) u108 108),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨Z1315,Z5186,Z1315,Z1315⟩,⟨Z2156,(R Z6140 u104 104),Z2156,Z2156⟩,⟨Z2860,Z6869,Z2860,Z2860⟩⟩,⟨⟨Z541,(R (R Z4210 u15 15) u79 79),Z541,Z541⟩,⟨(R u93 Z1492 93),(R (R Z5303 u15 15) u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z6392,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7174,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z933 u84 84),Z4519,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1736,Z5638,Z1736,Z1736⟩,⟨(R u113 Z2512 113),Z6554,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3373,(R (R Z7370 u104 104) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,Z7604,(R u65 Z126 65)⟩,⟨Z1173,Z5037,Z1173,Z1173⟩,⟨Z1949,(R Z6004 u108 108),Z1949,Z1949⟩,⟨Z2773,(R Z6772 u108 108),Z2773,Z2773⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),Z3876,(R Z7770 u104 104),(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨Z1358,(R (R Z5226 u15 15) u79 79),Z1358,Z1358⟩,⟨(R Z2188 u108 108),Z6196,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2889 u104 104),Z6955,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z569,(R (R Z4235 u15 15) u79 79),Z569,Z569⟩,⟨(R u29 Z1508 29),Z5467,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),(R Z6424 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3242,Z7217,Z3242,Z3242⟩⟩,⟨⟨(R u20 Z995 20),Z4594,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1788 u39 39),Z5697,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2529 49),Z6588,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3451,Z7495,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3471,Z7502,(R u1 Z6 1)⟩,⟨(R u20 Z1005 20),Z4649,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u103 Z1798 103),Z5712,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2550 113),(R Z6606 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z139,Z3708,(R Z7611 u104 104),Z139⟩,⟨Z1181,Z5050,Z1181,Z1181⟩,⟨Z1968,Z6014,Z1968,Z1968⟩,⟨Z2783,Z6797,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z440 65),Z3881,Z7785,(R u65 Z440 65)⟩,⟨(R Z1383 u28 28),(R (R Z5234 u15 15) u79 79),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2199,Z6210,Z2199,Z2199⟩,⟨(R u49 Z2908 49),(R Z6974 u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4251 u15 15) u79 79),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1529 93),Z5488,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),Z6434,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3261,(R Z7231 u108 108),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,Z7529,(R u65 Z29 65)⟩,⟨Z1095,(R (R Z4904 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1829,Z5754,Z1829,Z1829⟩,⟨(R u49 Z2587 49),(R Z6642 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3758,(R Z7653 u108 108),(R u65 Z232 65)⟩,⟨(R u20 Z1206 20),Z5096,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6062,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2821 103),Z6817,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z488,Z4095,(R Z7816 u104 104),Z488⟩,⟨(R u92 Z1440 92),(R (R Z5254 u15 15) u79 79),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2244,(R Z6266 u108 108),Z2244,Z2244⟩,⟨(R Z2997 u126 126),Z7054,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z718 u80 80),Z4374,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1592 93),Z5541,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2435,(R Z6466 u108 108),Z2435,Z2435⟩,⟨Z3298,(R Z7312 u104 104),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R Z7547 u108 108),(R u65 Z62 65)⟩,⟨Z1131,(R (R Z4928 u15 15) u79 79),Z1131,Z1131⟩,⟨(R (R Z1865 u104 104) u108 108),Z5838,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2649 u60 60),Z6678,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u72 Z288 72),Z3813,Z7675,(R u72 Z288 72)⟩,⟨(R u72 Z1247 72),Z5144,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u109 Z2115 109),Z6094,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2847,(R Z6848 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z509,Z4170,Z7841,Z509⟩,⟨(R u29 Z1477 29),(R (R Z5279 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),Z6366,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3044,(R Z7100 u108 108),Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4466,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5601,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2492 49),Z6536,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3328,Z7334,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3649,Z7573,(R u1 Z99 1)⟩,⟨Z1147,Z4996,Z1147,Z1147⟩,⟨Z1931,Z5980,Z1931,Z1931⟩,⟨Z2734,Z6752,Z2734,Z2734⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3852,(R Z7749 u108 108),(R u103 (R u72 Z336 72) 103)⟩,⟨(R Z1330 u28 28),(R (R Z5212 u15 15) u79 79),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2162,Z6150,Z2162,Z2162⟩,⟨Z2867,Z6882,Z2867,Z2867⟩⟩,⟨⟨Z554,(R (R Z4215 u15 15) u79 79),Z554,Z554⟩,⟨(R u93 Z1497 93),Z5426,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),Z6400,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z7203,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z962,Z4538,Z962,Z962⟩,⟨Z1752,Z5656,Z1752,Z1752⟩,⟨(R u113 Z2517 113),Z6564,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3384,(R Z7382 u108 108),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3498,Z7506,(R u1 Z16 1)⟩,⟨(R (R u20 Z1014 20) u28 28),Z4656,(R (R u20 Z1014 20) u28 28),(R (R u20 Z1014 20) u28 28)⟩,⟨Z1815,Z5720,Z1815,Z1815⟩,⟨(R u113 Z2554 113),(R Z6616 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3719,Z7618,(R u72 Z172 72)⟩,⟨Z1192,(R (R Z5060 u15 15) u79 79),Z1192,Z1192⟩,⟨(R Z1972 u104 104),Z6024,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2787,Z6801,Z2787,Z2787⟩⟩,⟨⟨Z455,Z3885,Z7793,Z455⟩,⟨(R u92 Z1389 92),(R (R Z5238 u15 15) u79 79),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2212,Z6222,Z2212,Z2212⟩,⟨(R u113 Z2939 113),(R Z7002 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u92 Z594 92),Z4326,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1552 u126 126),Z5502,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2364 109),Z6442,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u62 Z3267 62),(R Z7249 u104 104),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3568,Z7533,(R u65 Z34 65)⟩,⟨Z1114,Z4909,Z1114,Z1114⟩,⟨Z1833,Z5768,Z1833,Z1833⟩,⟨(R u113 Z2602 113),Z6656,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3763,(R (R Z7660 u104 104) u108 108),(R Z268 u8 8)⟩,⟨(R u20 Z1214 20),Z5104,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2041,(R Z6070 u104 104),Z2041,Z2041⟩,⟨Z2828,(R Z6822 u108 108),Z2828,Z2828⟩⟩,⟨⟨Z496,Z4106,(R Z7822 u108 108),Z496⟩,⟨(R u124 (R u92 Z1446 92) 124),(R (R Z5261 u15 15) u79 79),(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨Z2251,Z6278,Z2251,Z2251⟩,⟨(R Z3021 u60 60),Z7082,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z722,Z4406,Z722,Z722⟩,⟨(R u16 Z1626 16),Z5550,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u16 Z2453 16),Z6474,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨(R u124 Z3308 124),Z7316,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,Z7552,(R u65 Z66 65)⟩,⟨Z1135,(R (R Z4933 u15 15) u79 79),Z1135,Z1135⟩,⟨(R (R Z1869 u104 104) u108 108),Z5856,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u124 Z2665 124),Z6686,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z293,Z3821,Z7681,Z293⟩,⟨(R u93 Z1286 93),Z5158,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),Z6116,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2852,(R (R Z6856 u104 104) u108 108),Z2852,Z2852⟩⟩,⟨⟨Z516,(R (R Z4195 u15 15) u79 79),Z516,Z516⟩,⟨(R u93 Z1485 93),(R (R Z5292 u15 15) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6376 u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R Z7130 u108 108),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z883,Z4490,Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5607,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6541 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3339,Z7338,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3672,Z7588,(R u1 Z103 1)⟩,⟨Z1154,Z5006,Z1154,Z1154⟩,⟨Z1940,Z5992,Z1940,Z1940⟩,⟨Z2750,Z6761,Z2750,Z2750⟩⟩,⟨⟨(R u72 Z382 72),Z3857,Z7757,(R u72 Z382 72)⟩,⟨Z1342,(R (R Z5217 u15 15) u79 79),Z1342,Z1342⟩,⟨Z2180,Z6178,Z2180,Z2180⟩,⟨Z2873,Z6946,Z2873,Z2873⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4220 u15 15) u79 79),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1501 29),Z5449,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,Z6410,Z2329,Z2329⟩,⟨Z3216,(R Z7208 u108 108),Z3216,Z3216⟩⟩,⟨⟨(R Z984 u84 84),Z4556,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1760,Z5662,Z1760,Z1760⟩,⟨Z2522,(R Z6573 u108 108),Z2522,Z2522⟩,⟨Z3412,Z7390,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3512,Z7510,(R u65 Z21 65)⟩,⟨(R u29 Z1050 29),Z4674,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1821,Z5734,Z1821,Z1821⟩,⟨(R u113 Z2558 113),(R Z6628 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3729,Z7628,(R u72 Z180 72)⟩,⟨Z1197,(R (R Z5064 u15 15) u79 79),Z1197,Z1197⟩,⟨(R Z1976 u104 104),Z6034,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2810 u39 39),Z6805,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z472,(R (R Z4054 u15 15) u79 79),(R (R Z7800 u104 104) u108 108),Z472⟩,⟨(R u92 Z1393 92),(R (R Z5243 u15 15) u79 79),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2235,Z6241,Z2235,Z2235⟩,⟨(R u62 Z2953 62),(R Z7011 u104 104),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4343,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1557 29),Z5526,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),Z6448,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3274,(R Z7274 u108 108),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3577,(R (R Z7539 u104 104) u108 108),(R u1 Z38 1)⟩,⟨Z1118,Z4917,Z1118,Z1118⟩,⟨Z1837,Z5775,Z1837,Z1837⟩,⟨(R u113 Z2612 113),Z6664,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3774,(R Z7666 u104 104),(R u72 Z275 72)⟩,⟨(R u72 Z1230 72),Z5118,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R Z2051 u39 39),Z6078,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2833 103),Z6826,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z500,Z4130,(R Z7826 u108 108),Z500⟩,⟨(R u124 (R u92 Z1458 92) 124),(R (R Z5267 u15 15) u79 79),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨Z2260,Z6292,Z2260,Z2260⟩,⟨(R u124 Z3028 124),(R Z7087 u104 104),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z796 16),Z4434,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1641,Z5555,Z1641,Z1641⟩,⟨(R (R Z2482 u104 104) u108 108),Z6482,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3318,Z7320,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,Z7556,(R u65 Z70 65)⟩,⟨Z1139,Z4960,Z1139,Z1139⟩,⟨(R u109 Z1905 109),Z5956,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2681,Z6708,Z2681,Z2681⟩⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),Z3827,(R Z7733 u104 104),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨(R u93 Z1299 93),Z5174,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2150,Z6130,Z2150,Z2150⟩,⟨Z2857,(R Z6864 u108 108),Z2857,Z2857⟩⟩,⟨⟨Z536,(R (R Z4206 u15 15) u79 79),Z536,Z536⟩,⟨(R u93 Z1489 93),(R (R Z5298 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z6382,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u92 Z3096 92) 124),(R Z7152 u108 108),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R Z930 u84 84),Z4510,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1733,Z5633,Z1733,Z1733⟩,⟨(R u113 Z2509 113),Z6548,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3355,Z7342,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3679,Z7596,(R u65 Z117 65)⟩,⟨Z1170,Z5015,Z1170,Z1170⟩,⟨Z1946,(R Z6000 u104 104),Z1946,Z1946⟩,⟨Z2764,Z6767,Z2764,Z2764⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3873,Z7762,(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R u92 Z1348 92),(R (R Z5223 u15 15) u79 79),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R Z2185 u108 108),Z6188,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2881,(R Z6951 u104 104),Z2881,Z2881⟩⟩,⟨⟨Z565,(R (R Z4231 u15 15) u79 79),Z565,Z565⟩,⟨(R u29 Z1505 29),Z5460,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),(R Z6418 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3234 u61 61),Z7213,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R u20 Z990 20),Z4570,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1765,Z5688,Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z6580,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3422,Z7492,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,(R Z7524 u108 108),(R u65 Z25 65)⟩,⟨(R u93 Z1077 93),Z4694,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,Z5742,Z1825,Z1825⟩,⟨(R u49 Z2577 49),(R Z6634 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z194,Z3737,(R Z7645 u108 108),Z194⟩,⟨Z1201,(R (R Z5069 u15 15) u79 79),Z1201,Z1201⟩,⟨(R u103 Z2021 103),Z6050,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2817,(R Z6811 u108 108),Z2817,Z2817⟩⟩,⟨⟨Z481,Z4063,(R Z7808 u104 104),Z481⟩,⟨Z1400,(R (R Z5249 u15 15) u79 79),Z1400,Z1400⟩,⟨(R Z2239 u108 108),Z6256,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z2975 124),Z7026,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z671,Z4355,Z671,Z671⟩,⟨(R u93 Z1580 93),Z5535,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2411 109),Z6460,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3284,Z7307,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3594,(R Z7543 u104 104),(R u1 Z42 1)⟩,⟨Z1122,(R (R Z4924 u15 15) u79 79),Z1122,Z1122⟩,⟨Z1847,Z5798,Z1847,Z1847⟩,⟨(R u113 Z2616 113),Z6672,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3797,(R Z7671 u108 108),(R u72 Z284 72)⟩,⟨(R u72 Z1237 72),Z5138,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6086,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2843,(R Z6840 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z504,Z4150,(R Z7831 u108 108),Z504⟩,⟨(R u29 Z1471 29),(R (R Z5272 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2267 u60 60),Z6354,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3032 124),Z7091,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4450,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1656 u80 80),Z5572,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z6489,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3323,Z7326,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,Z7565,(R u1 Z89 1)⟩,⟨Z1143,Z4974,Z1143,Z1143⟩,⟨Z1924,Z5966,Z1924,Z1924⟩,⟨(R u113 Z2714 113),Z6747,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3847,(R Z7742 u104 104),(R u72 Z329 72)⟩,⟨Z1316,(R (R Z5208 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2157,(R Z6142 u108 108),Z2157,Z2157⟩,⟨Z2862,Z6873,Z2862,Z2862⟩⟩,⟨⟨Z542,(R (R Z4211 u15 15) u79 79),Z542,Z542⟩,⟨(R u93 Z1493 93),(R (R Z5306 u15 15) u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z6393,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7176,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z934,Z4526,Z934,Z934⟩,⟨Z1737,Z5643,Z1737,Z1737⟩,⟨(R u113 Z2513 113),Z6556,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3375,(R Z7377 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3692,(R (R Z7605 u104 104) u108 108),(R u65 Z127 65)⟩,⟨Z1175,Z5038,Z1175,Z1175⟩,⟨Z1950,Z6006,Z1950,Z1950⟩,⟨Z2776,Z6773,Z2776,Z2776⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),Z3877,(R Z7771 u104 104),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨Z1360,(R (R Z5228 u15 15) u79 79),Z1360,Z1360⟩,⟨Z2189,(R Z6202 u104 104),Z2189,Z2189⟩,⟨(R Z2890 u104 104),Z6958,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4236 u15 15) u79 79),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5469,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6426,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3246,(R Z7219 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u20 Z996 20),Z4603,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1789,Z5701,Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z6592,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3455,Z7496,Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37020 ok37020)
