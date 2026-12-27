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
private def s24260 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819754092724666420) (lf 57349) (lf 57349)) (node (lf 26941055082509) (lf 8265006135112823734324) (lf 26941055082509) (lf 26941055082509)) (node (lf 130856783528134) (lf 74774575972360) (lf 130856783528134) (lf 130856783528134)) (lf 14093884494345342271550)) (node (node (lf 10268778629) (lf 963886879429279828) (lf 10268778629) (lf 10268778629)) (node (lf 11879702701) (lf 792718755695558664) (lf 11879702701) (lf 11879702701)) (node (lf 1810635) (lf 882786897804951572) (lf 1810635) (lf 1810635)) (lf 3457327)) (node (node (lf 86321931657363) (lf 7527091320773662916632) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564851) (lf 85222218448918) (lf 1564851) (lf 1564851)) (node (lf 1990819) (lf 792723702289924132) (lf 1990819) (lf 1990819)) (lf 3195235)) (node (node (lf 1288081174635397134) (lf 7822320292945868685340) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 8412670172896167502018) (lf 138004547862608) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175194287) (lf 891820483728162884) (lf 16175194287) (lf 16175194287)) (lf 954870333587488792))) (node (node (node (lf 1204363) (lf 918834390481076278) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 8265096208204882935862) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 738667311682322444) (lf 5839167571) (lf 5839167571)) (lf 3195139)) (node (node (lf 13758472331) (lf 1144037459110920259) (lf 13758472331) (lf 13758472331)) (node (lf 16308953267) (lf 137997837139976) (lf 16308953267) (lf 16308953267)) (node (lf 794717) (lf 7305649325995941199894) (lf 794717) (lf 794717)) (lf 3522875)) (node (node (lf 1237015) (lf 8855337958876459368472) (lf 1237015) (lf 1237015)) (node (lf 499765) (lf 1130500274633703462) (lf 499765) (lf 499765)) (node (lf 7047274535) (lf 90168544067620) (lf 7047274535) (lf 7047274535)) (lf 3195253)) (node (node (lf 1351843) (lf 7822230229749414133804) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 6124985639985762959368) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129722695761) (lf 130849266532432) (lf 62129722695761) (lf 62129722695761)) (lf 783715955829489692))) (node (node (node (lf 11074084997) (lf 954870336271843392) (lf 11074084997) (lf 11074084997)) (node (lf 25841409253391) (lf 8855392024062220468288) (lf 25841409253391) (lf 25841409253391)) (node (lf 14295802005) (lf 7231862345302922264590) (lf 14295802005) (lf 14295802005)) (lf 3244301)) (node (node (lf 1215997189164187654) (lf 6420241640352802766872) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 65424633258023) (lf 1130533258238197772) (lf 65424633258023) (lf 65424633258023)) (node (lf 8523620447) (lf 792716005574311958) (lf 8523620447) (lf 8523620447)) (lf 3342663)) (node (node (lf 963870386017198226) (lf 9372026936926361485336) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 516151) (lf 891809493645049904) (lf 516151) (lf 516151)) (node (lf 7584194637) (lf 882796793409601574) (lf 7584194637) (lf 7584194637)) (lf 3506557)) (node (node (lf 6912598055) (lf 9371864818334892130348) (lf 6912598055) (lf 6912598055)) (node (lf 5167996939) (lf 675614719486377992) (lf 5167996939) (lf 5167996939)) (lf 16175169712) (lf 1008892084880957468))) (node (node (node (lf 9597689991) (lf 1008916274136809539) (lf 9597689991) (lf 9597689991)) (node (lf 8781442908838841073806) (lf 9371954907919625748556) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1843415) (lf 7231799298206673846292) (lf 1843415) (lf 1843415)) (lf 3490079)) (node (node (lf 1543675923) (lf 7822203197156533583896) (lf 1543675923) (lf 1543675923)) (node (lf 1499289) (lf 85222083919892) (lf 1499289) (lf 1499289)) (node (lf 942147) (lf 82471291879446) (lf 942147) (lf 942147)) (lf 3359063)) (node (node (lf 10268876937) (lf 7084360458003596869660) (lf 10268876937) (lf 10268876937)) (node (lf 106115624304816) (lf 138001863278660) (lf 106115624304816) (lf 106115624304816)) (node (lf 1080994218401956012) (lf 891809488611885104) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 810737553325326360)) (node (node (lf 7046733833) (lf 9371810776238875213870) (lf 7046733833) (lf 7046733833)) (node (lf 100344827885064449117683724) (lf 747672313524437000) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 2056435) (lf 963864884029186092)))) (node (node (node (node (lf 548869) (lf 900818892459933748) (lf 548869) (lf 548869)) (node (lf 90671650296583557193433100) (lf 8265060178308352278580) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130856783495310) (lf 74775381475336) (lf 130856783495310) (lf 130856783495310)) (lf 1148555359906676926)) (node (node (lf 900803497552822404) (lf 1008922877850550356) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16174686383) (lf 1130512367248523272) (lf 16174686383) (lf 16174686383)) (node (lf 1827019) (lf 891794097059708948) (lf 1827019) (lf 1827019)) (lf 3424565)) (node (node (lf 86321931657349) (lf 9371765728147973521432) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466539) (lf 1130500274499485732) (lf 1466539) (lf 1466539)) (node (lf 7852597349) (lf 882795693897973796) (lf 7852597349) (lf 7852597349)) (lf 3178857)) (node (node (lf 532505) (lf 7822338307344378200092) (lf 532505) (lf 532505)) (node (lf 8412670172895966150788) (lf 16845373520) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114718383) (lf 1062957271447371844) (lf 17114718383) (lf 17114718383)) (lf 1008889885857701912))) (node (node (node (lf 1597587) (lf 1008913531129298998) (lf 1597587) (lf 1597587)) (node (lf 6936768500368374268044) (lf 9371954895824997842998) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16309215443) (lf 7231871351402665394188) (lf 16309215443) (lf 16309215443)) (lf 3293443)) (node (node (lf 11610988677) (lf 6346382606463792283672) (lf 11610988677) (lf 11610988677)) (node (lf 64324987412501) (lf 747682759690207244) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241820701) (lf 8781388851895389683734) (lf 6241820701) (lf 6241820701)) (lf 3473729)) (node (node (lf 47832447000599) (lf 8265060162915189489688) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559221) (lf 91269867634726) (lf 12953559221) (lf 12953559221)) (node (lf 6912794663) (lf 90167873175588) (lf 6912794663) (lf 6912794663)) (lf 3252619)) (node (node (lf 1351717) (lf 7379562415175108132908) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 666607517010395144) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722499121) (lf 129750962896976) (lf 62129722499121) (lf 62129722499121)) (lf 864776894858919964))) (node (node (node (lf 11074183301) (lf 1008911876090257472) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122169894) (lf 9371909865326282195008) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 65426781003799) (lf 8707601871202370748430) (lf 65426781003799) (lf 65426781003799)) (lf 3326223)) (node (node (lf 1171591) (lf 7379472332187444281368) (lf 1171591) (lf 1171591)) (node (lf 11437512784544503578646) (lf 882790748645785614) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1040479) (lf 882787995705966614) (lf 1040479) (lf 1040479)) (lf 3391821)) (node (node (lf 1253401) (lf 7084324429206577840156) (lf 1253401) (lf 1253401)) (node (lf 1040447) (lf 96767425970224) (lf 1040447) (lf 1040447)) (node (lf 7315497005) (lf 1062940778772955174) (lf 7315497005) (lf 7315497005)) (lf 3408255)) (node (node (lf 1035927981531652258) (lf 9371954890327439704108) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663115) (lf 7305649318299359805448) (lf 1663115) (lf 1663115)) (lf 7852679221) (lf 1080971123422527516))) (node (node (node (lf 10134610055) (lf 1144024269602144328) (lf 10134610055) (lf 10134610055)) (node (lf 1450033) (lf 9371954912317672259668) (lf 1450033) (lf 1450033)) (node (lf 1843413) (lf 6125057704176870785044) (lf 1843413) (lf 1843413)) (lf 3326247)) (node (node (lf 14161207443) (lf 9371729699350954491928) (lf 14161207443) (lf 14161207443)) (node (lf 1581209) (lf 1062934734143586324) (lf 1581209) (lf 1581209)) (node (lf 1925349) (lf 747687703466000420) (lf 1925349) (lf 1925349)) (lf 3359067)) (node (node (lf 1269907) (lf 8855247889082935050268) (lf 1269907) (lf 1269907)) (node (lf 680003) (lf 1130533261996294212) (lf 680003) (lf 680003)) (node (lf 69826572574827) (lf 1062946276331094064) (lf 69826572574827) (lf 69826572574827)) (lf 819738699561877528)) (node (node (lf 1333122667527847944) (lf 8855337970971087274030) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 130306960629957) (lf 8707655911099364409352) (lf 130306960629957) (lf 130306960629957)) (lf 1711438234930479196) (lf 1080958479508570156)))) (node (node (node (node (lf 1106053) (lf 954862087988478004) (lf 1106053) (lf 1106053)) (node (lf 90673421238057828838834188) (lf 9371954894725486215220) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192781) (lf 6051171644292049518604) (lf 62128917192781) (lf 62128917192781)) (lf 8658083905)) (node (node (lf 24740957888523) (lf 1008923970718318659) (lf 24740957888523) (lf 24740957888523)) (node (lf 16174817457) (lf 137997836943368) (lf 16174817457) (lf 16174817457)) (node (lf 2056403) (lf 1062930883168501780) (lf 2056403) (lf 2056403)) (lf 3408183)) (node (node (lf 117108525670533) (lf 7896071238244798824472) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056347) (lf 90170356006948) (lf 2056347) (lf 2056347)) (node (lf 107598678076773038304034852) (lf 882795695508586532) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3195245)) (node (node (lf 6509797401) (lf 8855392004271011168284) (lf 6509797401) (lf 6509797401)) (node (lf 12027736542807803314182) (lf 138004682096744) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129856946257) (lf 1062957272118689860) (lf 62129856946257) (lf 62129856946257)) (lf 1080971123154092056))) (node (node (node (lf 1409359877) (lf 900825489529700416) (lf 1409359877) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 8855337980866691924032) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327135043605) (lf 1062926485121794060) (lf 64327135043605) (lf 64327135043605)) (lf 3482023)) (node (node (lf 13758734477) (lf 7084252369413516525592) (lf 13758734477) (lf 13758734477)) (node (lf 11363716799950764785684) (lf 882790748511567884) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 15101305045) (lf 6494001593950499291158) (lf 15101305045) (lf 15101305045)) (lf 3195205)) (node (node (lf 84023517546404981246148614) (lf 8265096191712208519192) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685058205) (lf 1062940781927301158) (lf 12685058205) (lf 12685058205)) (node (lf 7584161865) (lf 1062939680603734052) (lf 7584161865) (lf 7584161865)) (lf 3449251)) (node (node (lf 55528894341157) (lf 8855301941074556616748) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874249) (lf 666607520231620616) (lf 57729796874249) (lf 57729796874249)) (node (lf 111225898279995991999184944) (lf 1071986461606002796) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 900827138327379996))) (node (node (node (lf 1543577607) (lf 1080971125838446656) (lf 1543577607) (lf 1543577607)) (node (lf 105015240155303) (lf 8265060189303468556360) (lf 105015240155303) (lf 105015240155303)) (node (lf 12618104422856248672278) (lf 747675608838094862) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3375385)) (node (node (lf 11879440521) (lf 8264916047727113371672) (lf 11879440521) (lf 11879440521)) (node (lf 12282388647) (lf 137998239399950) (lf 12282388647) (lf 12282388647)) (node (lf 17114587351) (lf 891795194960723990) (lf 17114587351) (lf 17114587351)) (lf 3178833)) (node (node (lf 1677893641) (lf 7895981168451274506268) (lf 1677893641) (lf 1677893641)) (node (lf 12819292335) (lf 96767426068528) (lf 12819292335) (lf 12819292335)) (node (lf 130307900154029) (lf 91268055892006) (lf 130307900154029) (lf 130307900154029)) (lf 3539327)) (node (node (lf 3288653861) (lf 8264952088618760306734) (lf 3288653861) (lf 3288653861)) (node (lf 59928551710733) (lf 8781388844198808289288) (lf 59928551710733) (lf 59928551710733)) (lf 69826975260759) (lf 810742501865848876))) (node (node (node (lf 13355901063) (lf 963882476215304259) (lf 13355901063) (lf 13355901063)) (node (lf 4362477615) (lf 698134917183275016) (lf 4362477615) (lf 4362477615)) (node (lf 1843401) (lf 738671709728833556) (lf 1843401) (lf 1843401)) (lf 3375405)) (node (node (lf 46732801122323) (lf 7527082313574408159256) (lf 46732801122323) (lf 46732801122323)) (node (lf 516147) (lf 747682760361295894) (lf 516147) (lf 516147)) (node (lf 1925351) (lf 747687706687225892) (lf 1925351) (lf 1925351)) (lf 3490139)) (node (node (lf 10478164998020038557708) (lf 8855256896282189807644) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1728707) (lf 138001997496390) (lf 1728707) (lf 1728707)) (node (lf 69826438291503) (lf 1071953475720249392) (lf 69826438291503) (lf 69826438291503)) (lf 864774695835664408)) (node (node (lf 7181017131) (lf 8265105211006091182126) (lf 7181017131) (lf 7181017131)) (node (lf 990904631520952460) (lf 882780300735184904) (lf 990904631520952460) (lf 990904631520952460)) (lf 1711431637323710524) (lf 810743601377476654)))) (node (node (node (node (lf 1138823) (lf 1008905279020490804) (lf 1138823) (lf 1138823)) (node (lf 130303739125925) (lf 8855301946572114755638) (lf 130303739125925) (lf 130303739125925)) (node (lf 1513271052884082760) (lf 6493992581253686394892) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 8657969217)) (node (node (lf 9887797112474035109892) (lf 1080987066810892384) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7717953587) (lf 85221278908424) (lf 7717953587) (lf 7717953587)) (node (lf 9224371956932425629850) (lf 1062930884510711828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391803)) (node (node (lf 7822230220957885309074) (lf 7527172385566955733016) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362575917) (lf 1071946881670430756) (lf 4362575917) (lf 4362575917)) (node (lf 1892455) (lf 1062939679261327396) (lf 1892455) (lf 1892455)) (lf 3408241)) (node (node (lf 303139) (lf 9372026939125384740892) (lf 303139) (lf 303139)) (node (lf 14430036103) (lf 1130534364192292972) (lf 14430036103) (lf 14430036103)) (node (lf 62129856913457) (lf 1062958370958999622) (lf 62129856913457) (lf 62129856913457)) (lf 1144021517937393688))) (node (node (node (lf 4630618117) (lf 918839882200670272) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060971) (lf 8265060184905422045248) (lf 61026184060971) (lf 61026184060971)) (node (lf 102762974726246480931749908) (lf 6051198666989325418510) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3211529)) (node (node (lf 7527046286980775231620) (lf 7895909108658213191704) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12685058197) (lf 137998105182220) (lf 12685058197) (lf 12685058197)) (node (lf 14832803997) (lf 792716003158392854) (lf 14832803997) (lf 14832803997)) (lf 3211591)) (node (node (lf 118207768879239) (lf 8855401009271242670104) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362592303) (lf 137999850324006) (lf 4362592303) (lf 4362592303)) (node (lf 15906726091) (lf 792724799251415078) (lf 15906726091) (lf 15906726091)) (lf 3391869)) (node (node (lf 1026919682161262724) (lf 9371846803936382615596) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490512009) (lf 675614716265152520) (lf 13490512009) (lf 13490512009)) (lf 16175186156) (lf 954848888547205148))) (node (node (node (lf 2617368583) (lf 918844286085726280) (lf 2617368583) (lf 2617368583)) (node (lf 131404458746023) (lf 9371954905720602493000) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430150857) (lf 78073111052302) (lf 14430150857) (lf 14430150857)) (lf 3359007)) (node (node (lf 11812323468) (lf 6715398552731947221016) (lf 11812323468) (lf 11812323468)) (node (lf 12953510069) (lf 738675560972320788) (lf 12953510069) (lf 12953510069)) (node (lf 12987084341976450695248) (lf 1062931982680129558) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3375445)) (node (node (lf 10268893321) (lf 7084333436405832597532) (lf 10268893321) (lf 10268893321)) (node (lf 8657575985) (lf 138000521494576) (lf 8657575985) (lf 8657575985)) (node (lf 130307497500845) (lf 7305793455477668479024) (lf 130307497500845) (lf 130307497500845)) (lf 774708756306296856)) (node (node (lf 7046832167) (lf 7379562416274619760686) (lf 7046832167) (lf 7046832167)) (node (lf 59929625468997) (lf 6494001586253917896712) (lf 59929625468997) (lf 59929625468997)) (lf 13798732086116386390102) (lf 878307491996762156))) (node (node (node (lf 9740205143286557491204) (lf 1080976071694614604) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7583703085) (lf 698139315229851656) (lf 7583703085) (lf 7583703085)) (node (lf 680011) (lf 747678909788897300) (lf 680011) (lf 680011)) (lf 3506477)) (node (node (lf 46731190509573) (lf 8855247886883911794712) (lf 46731190509573) (lf 46731190509573)) (node (lf 1548467) (lf 891797948437413910) (lf 1548467) (lf 1548467)) (node (lf 1990891) (lf 792723701350400036) (lf 1990891) (lf 1990891)) (lf 3473761)) (node (node (lf 990895282651873428) (lf 7896071240443822080028) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 97926681115941660810297348) (lf 138001997889606) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175194343) (lf 1062946277002412080) (lf 16175194343) (lf 16175194343)) (lf 918817891968114712)) (node (node (lf 15772000427) (lf 8264961099116549947444) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097415308) (lf 891787498379329544) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 69826975227967) (lf 1008913530592428078))))) (node (node (node (node (node (lf 90117) (lf 864790095440904244) (lf 90117) (lf 90117)) (node (lf 59926672416805) (lf 8855301945472603127860) (lf 59926672416805) (lf 59926672416805)) (node (lf 122059348295822) (lf 74775381278728) (lf 122059348295822) (lf 122059348295822)) (lf 140204511707358)) (node (node (lf 13490004101) (lf 963886874261880899) (lf 13490004101) (lf 13490004101)) (node (lf 132503030849709) (lf 1130500272620437512) (lf 132503030849709) (lf 132503030849709)) (node (lf 2056413) (lf 8707745989688981749780) (lf 2056413) (lf 2056413)) (lf 3277107)) (node (node (lf 117108257235091) (lf 7822239225953552613400) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564843) (lf 747687708499165220) (lf 1564843) (lf 1564843)) (node (lf 8929278100447367282850) (lf 792723702961012772) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3228003)) (node (node (lf 237593) (lf 8265042150715703230492) (lf 237593) (lf 237593)) (node (lf 7822338331541218279556) (lf 138004682096720) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114718443) (lf 891820485338775620) (lf 17114718443) (lf 17114718443)) (lf 963853888912908312))) (node (node (node (lf 1335435) (lf 954863187500105782) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 8265105215404137693238) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430150867) (lf 8707601870102859120652) (lf 14430150867) (lf 14430150867)) (lf 3219847)) (node (node (lf 95118293049483) (lf 1144037463741677664) (lf 95118293049483) (lf 95118293049483)) (node (lf 8929043885775664726162) (lf 1130481581190922252) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510321693) (lf 738672807629848598) (lf 6510321693) (lf 6510321693)) (lf 3350935)) (node (node (lf 1677910023) (lf 9371846792941266337816) (lf 1677910023) (lf 1677910023)) (node (lf 4094009373) (lf 882796796832153638) (lf 4094009373) (lf 4094009373)) (node (lf 7986864231) (lf 1062939679261524004) (lf 7986864231) (lf 7986864231)) (lf 3228021)) (node (node (lf 1368227) (lf 8264952087519248678956) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 6493920521460625080328) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722695729) (lf 8590786640) (lf 62129722695729) (lf 62129722695729)) (lf 810737553593761820))) (node (node (node (lf 13221568645) (lf 963875879145463872) (lf 13221568645) (lf 13221568645)) (node (lf 61026049810447) (lf 9371900858127027437632) (lf 61026049810447) (lf 61026049810447)) (node (lf 121510330671253) (lf 7305649321597894688782) (lf 121510330671253) (lf 121510330671253)) (lf 3162383)) (node (node (lf 11745222795) (lf 6641602569237720039448) (lf 11745222795) (lf 11745222795)) (node (lf 65424633159703) (lf 1071941932861472780) (lf 65424633159703) (lf 65424633159703)) (node (lf 794719) (lf 792716005708529686) (lf 794719) (lf 794719)) (lf 3408201)) (node (node (lf 7896026202252887867526) (lf 6420241642551826022428) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523341879) (lf 1130512369932877872) (lf 8523341879) (lf 8523341879)) (node (lf 7584194605) (lf 882796794214907942) (lf 7584194605) (lf 7584194605)) (lf 3539325)) (node (node (lf 88859811120685952352403462) (lf 8265096202707324796972) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175328511995280900106) (lf 6125057697579801018376) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 7986913395) (lf 1008913529384468508))) (node (node (node (lf 10134560903) (lf 1008916280780783688) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959783715651726) (lf 9372026965513663807564) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101255833) (lf 8707538824106122330132) (lf 15101255833) (lf 15101255833)) (lf 3211553)) (node (node (lf 10134659219) (lf 7895990173451506008088) (lf 10134659219) (lf 10134659219)) (node (lf 12953493657) (lf 137998642053140) (lf 12953493657) (lf 12953493657)) (node (lf 942115) (lf 6494001601647080685604) (lf 942115) (lf 942115)) (lf 3408215)) (node (node (lf 1253525) (lf 7379508363183486566428) (lf 1253525) (lf 1253525)) (node (lf 565315) (lf 107762542248004) (lf 565315) (lf 565315)) (node (lf 1067481769849749676) (lf 891809490222497840) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 810731500307120152)) (node (node (lf 7046832137) (lf 7527172397661583638574) (lf 7046832137) (lf 7046832137)) (node (lf 100344827939107644646129676) (lf 7231916385199915925512) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2056427) (lf 1008900885470511148)))) (node (node (node (node (lf 286727) (lf 918833290969448500) (lf 286727) (lf 286727)) (node (lf 90673421238059478307651620) (lf 8265096207105371308084) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071978770662473870) (lf 1062924286635638792) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1148555359906676926)) (node (node (lf 1006739467) (lf 1080980469741125716) (lf 1006739467) (lf 1006739467)) (node (lf 12953460909) (lf 85221278613512) (lf 12953460909) (lf 12953460909)) (node (lf 2056415) (lf 891794097865015316) (lf 2056415) (lf 2056415)) (lf 3506485)) (node (node (lf 99516339658901) (lf 7379562404179991855128) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466523) (lf 882795697320525860) (lf 1466523) (lf 1466523)) (node (lf 7047258181) (lf 8781532974780047196196) (lf 7047258181) (lf 7047258181)) (lf 3211625)) (node (node (lf 794649) (lf 8265060165114212745244) (lf 794649) (lf 794649)) (node (lf 1630279) (lf 129752774836328) (lf 1630279) (lf 1630279)) (node (lf 9372026984762366017710) (lf 107760730112068) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 1008913529116033048))) (node (node (node (lf 7158066364012550996100) (lf 1080963977066709046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486564) (lf 7527172407557188288576) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134419) (lf 8707610877302113878028) (lf 14430134419) (lf 14430134419)) (lf 3318163)) (node (node (lf 13758472325) (lf 6420169582758764707864) (lf 13758472325) (lf 13758472325)) (node (lf 64324987297813) (lf 1130494775330652172) (lf 64324987297813) (lf 64324987297813)) (node (lf 761933) (lf 738672810045767702) (lf 761933) (lf 761933)) (lf 3522881)) (node (node (lf 5838659603) (lf 8855355973274968883224) (lf 5838659603) (lf 5838659603)) (node (lf 12953559213) (lf 137999850012710) (lf 12953559213) (lf 12953559213)) (node (lf 16040911047) (lf 90168544264228) (lf 16040911047) (lf 16040911047)) (lf 3277175)) (node (node (lf 3557138469) (lf 7527136367765052981292) (lf 3557138469) (lf 3557138469)) (node (lf 57729796874309) (lf 666607518621007880) (lf 57729796874309) (lf 57729796874309)) (node (lf 70926084153425) (lf 1071986461069115496) (lf 70926084153425) (lf 70926084153425)) (lf 878307490923020316))) (node (node (node (lf 13221666949) (lf 1008913531800387648) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943850287122169870) (lf 8855446067257749012544) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65426780905495) (lf 738668412133474318) (lf 65426780905495) (lf 65426780905495)) (lf 3195157)) (node (node (lf 1433743) (lf 7527046284777389129752) (lf 1433743) (lf 1433743)) (node (lf 11437512780695877238806) (lf 1130511268139532302) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843423) (lf 882787997316579350) (lf 1843423) (lf 1843423)) (lf 3440973)) (node (node (lf 1677910037) (lf 7379472334386467536924) (lf 1677910037) (lf 1677910037)) (node (lf 12953575607) (lf 138000521297968) (lf 12953575607) (lf 12953575607)) (node (lf 110016382146554406048989228) (lf 91268055695398) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3441023)) (node (node (lf 1035923583015338118) (lf 9372026947921477763116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 738665111048454152) (lf 1679437) (lf 1679437)) (lf 7852564533) (lf 1144000075715338268))) (node (node (node (lf 11208351879) (lf 954875282128011340) (lf 11208351879) (lf 11208351879)) (node (lf 3288719405) (lf 8855446079352376918102) (lf 3288719405) (lf 3288719405)) (node (lf 1745097) (lf 6493992585651732906004) (lf 1745097) (lf 1745097)) (lf 3375401)) (node (node (lf 7748434236364146507923) (lf 6715425574329711493144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565331554456) (lf 1130533258775068692) (lf 105565331554456) (lf 105565331554456)) (node (lf 1990885) (lf 747687705076613156) (lf 1990885) (lf 1990885)) (lf 3391835)) (node (node (lf 1269899) (lf 7084369465202851627036) (lf 1269899) (lf 1269899)) (node (lf 1614019) (lf 1071964473856475204) (lf 1614019) (lf 1614019)) (node (lf 69826572574823) (lf 1071953475720052784) (lf 69826572574823) (lf 69826572574823)) (lf 878301993096364056)) (node (node (lf 1400875) (lf 9371846805035894243374) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 792708309798223880) (lf 121509793800333) (lf 121509793800333)) (lf 1711438234930479164) (lf 1080971124496269356)))) (node (node (node (node (lf 1204357) (lf 963869287243235380) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307602444) (lf 7379562420672666271798) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62128917192777) (lf 6051198665889813790732) (lf 62128917192777) (lf 62128917192777)) (lf 70927023743073)) (node (node (lf 42334217674757) (lf 1008923977362178134) (lf 42334217674757) (lf 42334217674757)) (node (lf 1080969475564880044) (lf 1062934733338279944) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1728667) (lf 81371645935636) (lf 1728667) (lf 1728667)) (lf 3424567)) (node (node (lf 117110136348821) (lf 8265006119719660945432) (lf 117110136348821) (lf 117110136348821)) (node (lf 9224227824150015983770) (lf 90170356203556) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906676933) (lf 891802891542118436) (lf 15906676933) (lf 15906676933)) (lf 3244397)) (node (node (lf 6510092317) (lf 8265105201110486532124) (lf 6510092317) (lf 6510092317)) (node (lf 98531217821732469624815622) (lf 16845275240) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856946225) (lf 107760059318340) (lf 62129856946225) (lf 62129856946225)) (lf 1143997876691820568))) (node (node (node (lf 4630585349) (lf 900827140743299136) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 9371846814931498893376) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544308438262509879364) (lf 76974404730892) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3514795)) (node (node (lf 95118293049477) (lf 7379400274593406222360) (lf 95118293049477) (lf 95118293049477)) (node (lf 11363716799950764670996) (lf 891797947766325260) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 15101305037) (lf 8707610882799672016918) (lf 15101305037) (lf 15101305037)) (lf 3227973)) (node (node (lf 100615582834835) (lf 8855392002071987912728) (lf 100615582834835) (lf 100615582834835)) (node (lf 12684992669) (lf 1130533259983028262) (lf 12684992669) (lf 12684992669)) (node (lf 13282160193960349040712) (lf 1071946879858491428) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3187075)) (node (node (lf 810742502000967812) (lf 9371810775139363586092) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12101532530700077023300) (lf 6051207670890045292552) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 111225898279995991998988336) (lf 129750291873900) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 918820090991370268))) (node (node (node (lf 2617319431) (lf 1144019869408149568) (lf 2617319431) (lf 2617319431)) (node (lf 97318524477583) (lf 8855355999663247949896) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134423) (lf 8707610878401625505806) (lf 14430134423) (lf 14430134423)) (lf 3490073)) (node (node (lf 11879424137) (lf 8855211858086892765208) (lf 11879424137) (lf 11879424137)) (node (lf 12819292327) (lf 85221681463310) (lf 12819292327) (lf 12819292327)) (node (lf 2089183) (lf 891795196571336726) (lf 2089183) (lf 2089183)) (lf 3211601)) (node (node (lf 1261021641035644936) (lf 8264916049926136627228) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 17114325175) (lf 96767426084912) (lf 17114325175) (lf 17114325175)) (node (lf 132507057823949) (lf 1062940779310055462) (lf 132507057823949) (lf 132507057823949)) (lf 734172511369134104)) (node (node (lf 2617548809) (lf 7084369475098456277038) (lf 2617548809) (lf 2617548809)) (node (lf 59928820162629) (lf 738665113464373256) (lf 59928820162629) (lf 59928820162629)) (lf 69826975260727) (lf 819749701120606252))) (node (node (node (lf 13356032135) (lf 1008918477656555596) (lf 13356032135) (lf 13356032135)) (node (lf 7583703087) (lf 1130480481410842632) (lf 7583703087) (lf 7583703087)) (node (lf 1843353) (lf 738671710534139924) (lf 1843353) (lf 1843353)) (lf 3391789)) (node (node (lf 29139004497941) (lf 7822230218754297856024) (lf 29139004497941) (lf 29139004497941)) (node (lf 417835) (lf 792718756635082774) (lf 417835) (lf 417835)) (node (lf 1990887) (lf 7231916400593078714404) (lf 1990887) (lf 1990887)) (lf 3318163)) (node (node (lf 121506572181645) (lf 7379562406379015110684) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 138001997692998) (lf 1613893) (lf 1613893)) (node (lf 16175194347) (lf 96764808724528) (lf 16175194347) (lf 16175194347)) (lf 878307490654584856)) (node (node (lf 3154468875) (lf 8855446057362144362542) (lf 3154468875) (lf 3154468875)) (node (lf 1062962225558880396) (lf 8707745983091911983112) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2089087) (lf 819750800632234030)))) (node (node (node (node (lf 1204359) (lf 1008913530995081268) (lf 1204359) (lf 1204359)) (node (lf 103915728511141) (lf 7896107283534492270646) (lf 103915728511141) (lf 103915728511141)) (node (lf 1513271053890756684) (lf 7231862344203410636812) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 8657838145)) (node (node (lf 9887797121270128132100) (lf 1080987063388209219) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 92487031301390908245950482) (lf 137997837041672) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1810525) (lf 6125057705276382412822) (lf 1810525) (lf 1810525)) (lf 3440955)) (node (node (lf 7822230218758660702340) (lf 7822320290746845429784) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 532541) (lf 90170356400164) (lf 532541) (lf 532541)) (node (lf 7449944167) (lf 1071946878650286116) (lf 7449944167) (lf 7449944167)) (lf 3457393)) (node (node (lf 319523) (lf 7379481350381815316524) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 129752774918252) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 70926084202577) (lf 108860241739846) (lf 70926084202577) (lf 70926084202577)) (lf 774708756574732316))) (node (node (node (lf 4630683653) (lf 918841539252813888) (lf 4630683653) (lf 4630683653)) (node (lf 26941189316623) (lf 8855355995265201438784) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308438262509764628) (lf 6051207674188580175886) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3326217)) (node (node (lf 1171471) (lf 8264843990133075312664) (lf 1171471) (lf 1171471)) (node (lf 12148056213) (lf 85221547245580) (lf 12148056213) (lf 12148056213)) (node (lf 14832738461) (lf 792716004769005590) (lf 14832738461) (lf 14832738461)) (lf 3227975)) (node (node (lf 118209782161559) (lf 9371909843336049639448) (lf 118209782161559) (lf 118209782161559)) (node (lf 532543) (lf 137999850405926) (lf 532543) (lf 532543)) (node (lf 16040943787) (lf 792724800862027814) (lf 16040943787) (lf 16040943787)) (lf 3416479)) (node (node (lf 8412526040113556504708) (lf 7822338316140471222316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495625) (lf 675614717875765256) (lf 13490495625) (lf 13490495625)) (lf 132507124990128) (lf 954870333855924252))) (node (node (node (lf 4764852231) (lf 918844288233209928) (lf 4764852231) (lf 4764852231)) (node (lf 131403384938639) (lf 8265096220299510841420) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761493) (lf 1062927585304739854) (lf 1761493) (lf 1761493)) (lf 3408159)) (node (node (lf 11812323464) (lf 7084333434206809341976) (lf 11812323464) (lf 11812323464)) (node (lf 1499317) (lf 747682760227078164) (lf 1499317) (lf 1499317)) (node (lf 15101313244) (lf 82471157563414) (lf 15101313244) (lf 15101313244)) (lf 3391829)) (node (node (lf 10268893321) (lf 7379481341585722294300) (lf 10268893321) (lf 10268893321)) (node (lf 11806492703664705601584) (lf 891820488761327684) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1080994218402152652) (lf 882802289357127728) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 774702703288090648)) (node (node (lf 7046750217) (lf 7527136368864564609070) (lf 7046750217) (lf 7046750217)) (node (lf 59928551661581) (lf 747672311913824264) (lf 59928551661581) (lf 59928551661581)) (lf 13798732086116386390070) (lf 900814488306475052))) (node (node (node (lf 10268778631) (lf 1080976073842098252) (lf 10268778631) (lf 10268778631)) (node (lf 62126769446957) (lf 738675560167014408) (lf 62126769446957) (lf 62126769446957)) (node (lf 1558297154291384394) (lf 792714906062684180) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3359023)) (node (node (lf 46732801187861) (lf 9371756720948718764056) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548459) (lf 137998776270870) (lf 1548459) (lf 1548459)) (node (lf 1925315) (lf 8707655926492527198244) (lf 1925315) (lf 1925315)) (lf 3490145)) (node (node (lf 990895282651873420) (lf 8265006121918684200988) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 117111747322053) (lf 10402725968) (lf 117111747322053) (lf 117111747322053)) (node (lf 132507192058031) (lf 1062946277673500720) (lf 132507192058031) (lf 132507192058031)) (lf 918841536568459288)) (node (node (lf 11745452171) (lf 7379562419573154644020) (lf 11745452171) (lf 11745452171)) (node (lf 13624729743) (lf 891787499989942280) (lf 13624729743) (lf 13624729743)) (lf 14093889002893308969022) (lf 1080959579020197934))))) (node (node (node (node (node (lf 155653) (lf 864790088998453300) (lf 155653) (lf 155653)) (node (lf 59926672416781) (lf 9371810779537410097204) (lf 59926672416781) (lf 59926672416781)) (node (lf 130855441318030) (lf 1062924286098735112) (lf 130855441318030) (lf 130855441318030)) (lf 140204511707326)) (node (node (lf 110511187370117) (lf 1008922875703066708) (lf 110511187370117) (lf 110511187370117)) (node (lf 12953460911) (lf 882790748243132424) (lf 12953460911) (lf 12953460911)) (node (lf 1810587) (lf 882786898610257940) (lf 1810587) (lf 1810587)) (lf 3375413)) (node (node (lf 99516339626131) (lf 8264961083723387158552) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564827) (lf 1130494776941264932) (lf 1564827) (lf 1564827)) (node (lf 1876069) (lf 7305793448880598712356) (lf 1876069) (lf 1876069)) (lf 3309923)) (node (node (lf 532509) (lf 8855337961075482624028) (lf 532509) (lf 532509)) (node (lf 8412634141899923931268) (lf 16845275216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114718439) (lf 891820486144081988) (lf 17114718439) (lf 17114718439)) (lf 963877532842246168))) (node (node (node (lf 1597579) (lf 954863182198366262) (lf 1597579) (lf 1597579)) (node (lf 130304812884133) (lf 8855401025763917086774) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309199059) (lf 738667312487628812) (lf 16309199059) (lf 16309199059)) (lf 3227907)) (node (node (lf 112710479093899) (lf 1144046257687216240) (lf 112710479093899) (lf 112710479093899)) (node (lf 1482805) (lf 698140415009931276) (lf 1482805) (lf 1482805)) (node (lf 6241820749) (lf 738672809240461334) (lf 6241820749) (lf 6241820749)) (lf 3375425)) (node (node (lf 3691192343) (lf 7822338305145354944536) (lf 3691192343) (lf 3691192343)) (node (lf 499757) (lf 1130511269750145062) (lf 499757) (lf 499757)) (node (lf 7449927751) (lf 1071946878650482724) (lf 7449927751) (lf 7449927751)) (lf 3309941)) (node (node (lf 1400995) (lf 7379517379178834346028) (lf 1400995) (lf 1400995)) (node (lf 57729796874311) (lf 7231790284410349322248) (lf 57729796874311) (lf 57729796874311)) (node (lf 70926084186193) (lf 1071986461069115472) (lf 70926084186193) (lf 70926084186193)) (lf 819744752848519196))) (node (node (node (lf 11074117765) (lf 1008911876090232867) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 8265105220901695832128) (lf 61026049777679) (lf 61026049777679)) (node (lf 990909030104334484) (lf 738668409583337486) (lf 990909030104334484) (lf 990909030104334484)) (lf 3211535)) (node (node (lf 1171595) (lf 6715389545532692463640) (lf 1171595) (lf 1171595)) (node (lf 11437260579116744491030) (lf 698140415144149006) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8523604055) (lf 792716006379618326) (lf 8523604055) (lf 8523604055)) (lf 3244363)) (node (node (lf 963870386017198214) (lf 6641602571436743295004) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 516143) (lf 96767425773616) (lf 516143) (lf 516143)) (node (lf 62129722466349) (lf 891803992664358950) (lf 62129722466349) (lf 62129722466349)) (lf 3359103)) (node (node (lf 127005875364007) (lf 8265105209906579554348) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679563) (lf 6493992579054663139336) (lf 1679563) (lf 1679563)) (lf 137455262646450) (lf 1080953531236483100))) (node (node (node (lf 11208302727) (lf 1080973874818842696) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959783715618958) (lf 8265105231896812109908) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761481) (lf 675621315750838292) (lf 1761481) (lf 1761481)) (lf 3293473)) (node (node (lf 12013707411) (lf 8264925054926368129048) (lf 12013707411) (lf 12013707411)) (node (lf 1581237) (lf 85222084116500) (lf 1581237) (lf 1581237)) (node (lf 106994141370981130044981282) (lf 7231871364596804927524) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424599)) (node (node (lf 1253513) (lf 7822230220953321111580) (lf 1253513) (lf 1253513)) (node (lf 581699) (lf 138001863475268) (lf 581699) (lf 581699)) (node (lf 1080994217999302828) (lf 891809491833110576) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 878300893584719896)) (node (node (lf 1333091880531165192) (lf 7896107279136445759534) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 100344827939109294114897932) (lf 7305703361494888349704) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8658002029) (lf 1008900880973979692)))) (node (node (node (node (lf 548883) (lf 918833285130903604) (lf 548883) (lf 548883)) (node (lf 90673421184014633310388236) (lf 8265105214304626065460) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 53331750395977) (lf 1062924286769856520) (lf 53331750395977) (lf 53331750395977)) (lf 8658083953)) (node (node (lf 7453250302387237781643) (lf 1144030864524427348) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132504104607917) (lf 137997836746760) (lf 132504104607917) (lf 132504104607917)) (node (lf 1826971) (lf 81370840432660) (lf 1826971) (lf 1826971)) (lf 3522869)) (node (node (lf 117108525703317) (lf 7527136356769936703512) (lf 117108525703317) (lf 117108525703317)) (node (lf 1400987) (lf 891802896575283236) (lf 1400987) (lf 1400987)) (node (lf 7315693637) (lf 882795694703280164) (lf 7315693637) (lf 7315693637)) (lf 3228009)) (node (node (lf 794689) (lf 8855355975473992138780) (lf 794689) (lf 794689)) (node (lf 12027736550504451858498) (lf 138004547862632) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1974385) (lf 1062957271447568452) (lf 1974385) (lf 1974385)) (lf 1080947480969109528))) (node (node (node (lf 1089541) (lf 1144014371850010678) (lf 1089541) (lf 1089541)) (node (lf 8707655931444491223180) (lf 7822320312737077985344) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8929188018558074372242) (lf 747674512547692556) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3326211)) (node (node (lf 11611119757) (lf 6641530511643681980440) (lf 11611119757) (lf 11611119757)) (node (lf 11363464594523139899412) (lf 792718755963994124) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 6241755165) (lf 738672810179985430) (lf 6241755165) (lf 6241755165)) (lf 3547567)) (node (node (lf 5838659591) (lf 9371864807339775852568) (lf 5838659591) (lf 5838659591)) (node (lf 12953559197) (lf 91269867831334) (lf 12953559197) (lf 12953559197)) (node (lf 16040911015) (lf 1062939679798427684) (lf 16040911015) (lf 16040911015)) (lf 3309943)) (node (node (lf 3557072901) (lf 7822284272944942678060) (lf 3557072901) (lf 3557072901)) (node (lf 44535120437257) (lf 8707529810309797806088) (lf 44535120437257) (lf 44535120437257)) (node (lf 70926084153393) (lf 129750291808360) (lf 70926084153393) (lf 70926084153393)) (lf 900809546141335580))) (node (node (node (lf 13221798021) (lf 1080969474624847936) (lf 13221798021) (lf 13221798021)) (node (lf 91277957943850287122137102) (lf 9371954901322555981888) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12618104422856248672326) (lf 738668412804562958) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3277079)) (node (node (lf 9597722761) (lf 7822194189957278826520) (lf 9597722761) (lf 9597722761)) (node (lf 11437512784544503480342) (lf 1130512367651176462) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 17114603743) (lf 8707745990788493377558) (lf 17114603743) (lf 17114603743)) (lf 3457357)) (node (node (lf 13745439023113) (lf 7527046286976412385308) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575599) (lf 1062946279485440048) (lf 12953575599) (lf 12953575599)) (node (lf 132507057873101) (lf 1062940778773151782) (lf 132507057873101) (lf 132507057873101)) (lf 3473791)) (node (node (lf 1035927981061849222) (lf 7084360467899201519662) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921869) (lf 738665112659066888) (lf 44535388921869) (lf 44535388921869)) (lf 7852433461) (lf 1144021518205829148))) (node (node (node (lf 13355835527) (lf 954875276826345539) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622125) (lf 9371954913417183887446) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295834777) (lf 7231862348601457147924) (lf 14295834777) (lf 14295834777)) (lf 3408169)) (node (node (lf 1220629) (lf 7084360455804573614104) (lf 1220629) (lf 1220629)) (node (lf 499763) (lf 1071941933398343700) (lf 499763) (lf 499763)) (node (lf 1876163) (lf 8707610890496253411364) (lf 1876163) (lf 1876163)) (lf 3440987)) (node (node (lf 1286173) (lf 7379517370382741323804) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 138001863573572) (lf 1630403) (lf 1630403)) (node (lf 69826572574767) (lf 96765613834288) (lf 69826572574767) (lf 69826572574767)) (lf 864774695634100248)) (node (node (lf 3154485291) (lf 8265060175009817395246) (lf 3154485291) (lf 3154485291)) (node (lf 130306960629901) (lf 7305793433487435923464) (lf 130306960629901) (lf 130306960629901)) (lf 1711438234930348092) (lf 1144008874291871788)))) (node (node (node (node (lf 1335429) (lf 963869282075697204) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 7527136373262611120182) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716473473078755400) (lf 6051207673089068548108) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 70927023743041)) (node (node (lf 42334217805837) (lf 1080981565829988419) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421747) (lf 1130533257969762312) (lf 3691421747) (lf 3691421747)) (node (lf 2056395) (lf 1062930883705405460) (lf 2056395) (lf 2056395)) (lf 3506487)) (node (node (lf 6641530511650192507012) (lf 8855301930079440338968) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548349) (lf 137999715991588) (lf 1548349) (lf 1548349)) (node (lf 15906676901) (lf 891802893152731172) (lf 15906676901) (lf 15906676901)) (lf 3285391)) (node (node (lf 6510092313) (lf 8855446047466539712540) (lf 6510092313) (lf 6510092313)) (node (lf 14430052551) (lf 10402922600) (lf 14430052551) (lf 14430052551)) (node (lf 70926084202601) (lf 107760730423364) (lf 70926084202601) (lf 70926084202601)) (lf 1144003925751349272))) (node (node (node (lf 1409392645) (lf 918839882200645667) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 7822338327135587500096) (lf 1433647) (lf 1433647)) (node (lf 12544200348022960848916) (lf 1062926485793112076) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3547567)) (node (node (lf 112710479093893) (lf 7526974227183351070744) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170917) (lf 1130512367516958732) (lf 12148170917) (lf 12148170917)) (node (lf 15101304989) (lf 747680009434742806) (lf 15101304989) (lf 15101304989)) (lf 3293509)) (node (node (lf 118207768879251) (lf 9371900836136794882072) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 1071947981182058534) (lf 1564735) (lf 1564735)) (node (lf 7449976939) (lf 90168544362532) (lf 7449976939) (lf 7449976939)) (lf 3219847)) (node (node (lf 1026919682631049378) (lf 7896107278036934131756) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13490512069) (lf 7231799291609604079624) (lf 13490512069) (lf 13490512069)) (lf 111225898279994892218925104) (lf 918841536836894748))) (node (node (node (lf 4764803079) (lf 1144019866924638272) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221927) (lf 8265096218100487585864) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430036119) (lf 8781442890692871716878) (lf 14430036119) (lf 14430036119)) (lf 3490077)) (node (node (lf 96766553849992) (lf 9371720692151699734552) (lf 96766553849992) (lf 96766553849992)) (node (lf 12282290327) (lf 1062934733740933134) (lf 12282290327) (lf 12282290327)) (node (lf 1843297) (lf 82470352060438) (lf 1843297) (lf 1843297)) (lf 3244369)) (node (node (lf 84122774184073) (lf 8855211860285916020764) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325167) (lf 138000521412656) (lf 17114325167) (lf 17114325167)) (node (lf 132507057823917) (lf 1062940779444273190) (lf 132507057823917) (lf 132507057823917)) (lf 702645109250031640)) (node (node (lf 7046750245) (lf 7379517380278345973806) (lf 7046750245) (lf 7046750245)) (node (lf 44535388872717) (lf 738665113598590984) (lf 44535388872717) (lf 44535388872717)) (lf 69826975162423) (lf 864785697394393132))) (node (node (node (lf 1122313) (lf 1008918473160097859) (lf 1122313) (lf 1122313)) (node (lf 62126769446959) (lf 698136016694919176) (lf 62126769446959) (lf 62126769446959)) (node (lf 1646745) (lf 747678908983590932) (lf 1646745) (lf 1646745)) (lf 3440941)) (node (node (lf 46731190542357) (lf 7896017195049270280216) (lf 46731190542357) (lf 46731190542357)) (node (lf 1414164371881738282) (lf 882790749182656534) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1892547) (lf 7305703376888051138596) (lf 1892547) (lf 1892547)) (lf 3375457)) (node (node (lf 846763051944411276) (lf 7527136358968959959068) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 46734412161093) (lf 1130533262130511942) (lf 46734412161093) (lf 46734412161093)) (node (lf 132507192090799) (lf 96765614030896) (lf 132507192090799) (lf 132507192090799)) (lf 900809545872900120)) (node (node (lf 11745468587) (lf 9371954891426951331886) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472097464460) (lf 882780301540491272) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 70927023792239) (lf 864786796906020910)))) (node (node (node (node (lf 1335431) (lf 1080962877555081268) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 8265042165009354391606) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513271053890756680) (lf 7305649320498383061004) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 3162371)) (node (node (lf 10537246859) (lf 1080987068958376032) (lf 10537246859) (lf 10537246859)) (node (lf 12282405043) (lf 137997837058056) (lf 12282405043) (lf 12282405043)) (node (lf 6510321749) (lf 6493992586751244533782) (lf 6510321749) (lf 6510321749)) (lf 3473723)) (node (node (lf 7822230220957683957892) (lf 7896107267041817853976) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074925) (lf 137999716188196) (lf 4094074925) (lf 4094074925)) (node (lf 7986815079) (lf 90167738761252) (lf 7986815079) (lf 7986815079)) (lf 3482023)) (node (node (lf 352291) (lf 8264925065921484406828) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 138004547944556) (lf 1646665) (lf 1646665)) (node (lf 62129856716849) (lf 1062958371630317638) (lf 62129856716849) (lf 62129856716849)) (lf 774704902311346204))) (node (node (node (lf 9463472261) (lf 954868685058244672) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060967) (lf 9371864829330008408128) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295916741) (lf 6125057700878335901710) (lf 14295916741) (lf 14295916741)) (lf 3178765)) (node (node (lf 3154239499) (lf 8855139800492854706200) (lf 3154239499) (lf 3154239499)) (node (lf 846776247694688404) (lf 137998105378828) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1826911) (lf 8707655918795945803798) (lf 1826911) (lf 1826911)) (lf 3260743)) (node (node (lf 819738705199775878) (lf 8855446045267516456984) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8523358271) (lf 882802294390292528) (lf 8523358271) (lf 8523358271)) (node (lf 1941613) (lf 8707655927592038826022) (lf 1941613) (lf 1941613)) (lf 3441021)) (node (node (lf 1368103) (lf 8265060173910305767468) (lf 1368103) (lf 1368103)) (node (lf 110514207752328) (lf 8707538817509052563464) (lf 110514207752328) (lf 110514207752328)) (lf 132507124990128) (lf 963856087936163868))) (node (node (node (lf 4764917767) (lf 954873083104755784) (lf 4764917767) (lf 4764917767)) (node (lf 7010555477762724118670) (lf 9371900864724097204300) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430150809) (lf 1062927585975828494) (lf 14430150809) (lf 14430150809)) (lf 3440927)) (node (node (lf 11812307080) (lf 7379481339386699038744) (lf 11812307080) (lf 11812307080)) (node (lf 12953510041) (lf 792718756500865044) (lf 12953510041) (lf 12953510041)) (node (lf 843877) (lf 1062931983351250966) (lf 843877) (lf 843877)) (lf 3424597)) (node (node (lf 1253527) (lf 8264925057125391384604) (lf 1253527) (lf 1253527)) (node (lf 12953575601) (lf 1130512371275055172) (lf 12953575601) (lf 12953575601)) (node (lf 1080994218402152620) (lf 882802290967740464) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 878296495538143256)) (node (node (lf 3288637449) (lf 8265006131814288850990) (lf 3288637449) (lf 3288637449)) (node (lf 100344827939109294114947140) (lf 8707610875103090622472) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13798700558169410289718) (lf 918828892922937388))) (node (node (node (lf 13490004103) (lf 1144026463994478659) (lf 13490004103) (lf 13490004103)) (node (lf 7583834161) (lf 747682759421771784) (lf 7583834161) (lf 7583834161)) (node (lf 1827037) (lf 7305793440084505690132) (lf 1827037) (lf 1827037)) (lf 3408175)) (node (node (lf 46732801122309) (lf 7084369463003828371480) (lf 46732801122309) (lf 46732801122309)) (node (lf 1548443) (lf 85222218334230) (lf 1548443) (lf 1548443)) (node (lf 1925283) (lf 8781442902787499622436) (lf 1925283) (lf 1925283)) (lf 3514795)) (node (node (lf 8117414155484147122316) (lf 8855301932278463594524) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 112713432342661) (lf 16845176912) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114734831) (lf 1071953476928258096) (lf 17114734831) (lf 17114734831)) (lf 954852741401444376)) (node (node (lf 8633859947400709554314) (lf 7527136372163099492404) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966907023) (lf 74773770665992) (lf 14966907023) (lf 14966907023)) (lf 14093889002893308837950) (lf 1144009973803499566))))) (node (node (node (node (node (lf 286725) (lf 878307492533633076) (lf 286725) (lf 286725)) (node (lf 59926403915789) (lf 8265042163909842763828) (lf 59926403915789) (lf 59926403915789)) (node (lf 130856783528078) (lf 74774576168968) (lf 130856783528078) (lf 130856783528078)) (lf 140204511576254)) (node (node (lf 13490135177) (lf 1008922871206674499) (lf 13490135177) (lf 13490135177)) (node (lf 132504104607919) (lf 1130511267736879112) (lf 132504104607919) (lf 132504104607919)) (node (lf 1827027) (lf 891794095449096212) (lf 1827027) (lf 1827027)) (lf 3391797)) (node (node (lf 117108525670547) (lf 8855256894083166552088) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056383) (lf 792723704772952100) (lf 2056383) (lf 2056383)) (node (lf 7315726437) (lf 882795692287361060) (lf 7315726437) (lf 7315726437)) (lf 3457381)) (node (node (lf 794653) (lf 9371846795140289593372) (lf 794653) (lf 794653)) (node (lf 8412670170696942895236) (lf 16845291600) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140203773452463) (lf 107759119499332) (lf 140203773452463) (lf 140203773452463)) (lf 1008895936929988632))) (node (node (node (lf 1335443) (lf 1008906383028650038) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 8855446061760190873654) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 738667313292935180) (lf 14295916691) (lf 14295916691)) (lf 3260675)) (node (node (lf 10537246853) (lf 1144046259834699888) (lf 10537246853) (lf 10537246853)) (node (lf 64324987412517) (lf 738675560435449868) (lf 64324987412517) (lf 64324987412517)) (node (lf 761941) (lf 8707601875600417259542) (lf 761941) (lf 761941)) (lf 3408193)) (node (node (lf 5838675991) (lf 7896125281440327368728) (lf 5838675991) (lf 5838675991)) (node (lf 499741) (lf 1130512369261789222) (lf 499741) (lf 499741)) (node (lf 7986798663) (lf 90167738957860) (lf 7986798663) (lf 7986798663)) (lf 3162487)) (node (node (lf 1466531) (lf 8264961094718503436332) (lf 1466531) (lf 1466531)) (node (lf 44535120453641) (lf 7305577260705321746440) (lf 44535120453641) (lf 44535120453641)) (node (lf 70926084186161) (lf 129750291808336) (lf 70926084186161) (lf 70926084186161)) (lf 864780749122306076))) (node (node (node (lf 13221601413) (lf 1008911880586788928) (lf 13221601413) (lf 13221601413)) (node (lf 91276186993368266130636814) (lf 8855401031261475225664) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1761367) (lf 738668411193950222) (lf 1761367) (lf 1761367)) (lf 3244303)) (node (node (lf 11745222791) (lf 7084324427007554584600) (lf 11745222791) (lf 11745222791)) (node (lf 11437512784544503578662) (lf 1130494775464869902) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 778327) (lf 7305793441184017317910) (lf 778327) (lf 778327)) (lf 3375437)) (node (node (lf 963870385950048390) (lf 6715389547731715719196) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341871) (lf 138000521101360) (lf 8523341871) (lf 8523341871)) (node (lf 7315693613) (lf 91266445082662) (lf 7315693613) (lf 7315693613)) (lf 3383707)) (node (node (lf 819750800901554310) (lf 8855446056262632734764) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758980235) (lf 7231862342004387381256) (lf 13758980235) (lf 13758980235)) (lf 7852679253) (lf 1080949679992627228))) (node (node (node (lf 13355786375) (lf 1144024264971190339) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 8855446078252865290324) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761433) (lf 675621316556144660) (lf 1761433) (lf 1761433)) (lf 3227943)) (node (node (lf 14161191059) (lf 8855220865286147522584) (lf 14161191059) (lf 14161191059)) (node (lf 1482905) (lf 137998642249748) (lf 1482905) (lf 1482905)) (node (lf 1892581) (lf 7305658340891777351716) (lf 1892581) (lf 1892581)) (lf 3490135)) (node (node (lf 1286299) (lf 8264952078723155656732) (lf 1286299) (lf 1286299)) (node (lf 614467) (lf 1062957274601717828) (lf 614467) (lf 614467)) (node (lf 1957999) (lf 96764003221552) (lf 1957999) (lf 1957999)) (lf 819744752580083736)) (node (node (lf 1333122667527847972) (lf 8265042160611307880494) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 112713566560397) (lf 792708308187611144) (lf 112713566560397) (lf 112713566560397)) (lf 7852630077) (lf 1008913530458210348)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918841538447507508) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651596) (lf 8855446060660679245876) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843418185) (lf 1062924287440945160) (lf 62127843418185) (lf 62127843418185)) (lf 8658083937)) (node (node (lf 1155085) (lf 1144030862041055299) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 85221278810120) (lf 16174686381) (lf 16174686381)) (node (lf 1728715) (lf 1062930883168305172) (lf 1728715) (lf 1728715)) (lf 3359031)) (node (node (lf 99516339626117) (lf 7822284261949826400280) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056363) (lf 1130512369127571492) (lf 2056363) (lf 2056363)) (node (lf 7852564549) (lf 882795694837497892) (lf 7852564549) (lf 7852564549)) (lf 3309929)) (node (node (lf 4362313753) (lf 8265096193911231774748) (lf 4362313753) (lf 4362313753)) (node (lf 12027664485213765386246) (lf 130852286480488) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129856946281) (lf 107760730308676) (lf 62129856946281) (lf 62129856946281)) (lf 1080953530968047640))) (node (node (node (lf 872488965) (lf 1144014369366499382) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486540) (lf 8265042170506912530496) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1744981) (lf 8707745985290935238668) (lf 1744981) (lf 1744981)) (lf 3449251)) (node (node (lf 13758603405) (lf 6715317487938654404632) (lf 13758603405) (lf 13758603405)) (node (lf 11363716799950764785700) (lf 1130500272888872972) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 761885) (lf 738672810851074070) (lf 761885) (lf 761885)) (lf 3178821)) (node (node (lf 5838921751) (lf 7896161310237346398232) (lf 5838921751) (lf 5838921751)) (node (lf 12685058221) (lf 137999850209318) (lf 12685058221) (lf 12685058221)) (node (lf 15503777959) (lf 1062939679932645412) (lf 15503777959) (lf 15503777959)) (lf 3342711)) (node (node (lf 29140078338053) (lf 8265006130714777223212) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259970569) (lf 666607519426314248) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454063665) (lf 129750962897000) (lf 62129454063665) (lf 62129454063665)) (lf 900805692213452828))) (node (node (node (lf 1006706695) (lf 1080969471201927232) (lf 1006706695) (lf 1006706695)) (node (lf 97318524510375) (lf 9372026958916594040896) (lf 97318524510375) (lf 97318524510375)) (node (lf 12617996332616565440534) (lf 6494001589552452780046) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3326231)) (node (node (lf 11879440525) (lf 7895981166252251250712) (lf 11879440525) (lf 11879440525)) (node (lf 93696104730988573316399126) (lf 85221681266702) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827031) (lf 882787998121885718) (lf 1827031) (lf 1827031)) (lf 3490125)) (node (node (lf 1677910025) (lf 7822194192156302082076) (lf 1677910025) (lf 1677910025)) (node (lf 17114341567) (lf 1130533260654116912) (lf 17114341567) (lf 17114341567)) (node (lf 132507057873069) (lf 91267250585638) (lf 132507057873069) (lf 132507057873069)) (lf 3506559)) (node (node (lf 8486322024707295297670) (lf 7379508373079091216430) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710789) (lf 8707601867903835865096) (lf 59928551710789) (lf 59928551710789)) (lf 13724904574675183108148) (lf 783720904101576748))) (node (node (node (lf 11208417415) (lf 954875284275494988) (lf 11208417415) (lf 11208417415)) (node (lf 62125695688749) (lf 9372026976508780085344) (lf 62125695688749) (lf 62125695688749)) (node (lf 1745049) (lf 738671708118220820) (lf 1745049) (lf 1745049)) (lf 3457321)) (node (node (lf 29139004465171) (lf 7379508360984463310872) (lf 29139004465171) (lf 29139004465171)) (node (lf 499755) (lf 738675561106538518) (lf 499755) (lf 499755)) (node (lf 1876131) (lf 747687705881919524) (lf 1876131) (lf 1876131)) (lf 3473755)) (node (node (lf 1946329101) (lf 8264961085922410414108) (lf 1946329101) (lf 1946329101)) (node (lf 1663171) (lf 138001863589956) (lf 1663171) (lf 1663171)) (node (lf 69826438324271) (lf 1062946276331290672) (lf 69826438324271) (lf 69826438324271)) (lf 864780748853870616)) (node (node (lf 3020251147) (lf 8265096203806836424750) (lf 3020251147) (lf 3020251147)) (node (lf 1062970472097464516) (lf 882780299124572168) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1711438234393477180) (lf 1144008871808360492)))) (node (node (node (node (lf 1597573) (lf 1008905283517022260) (lf 1597573) (lf 1597573)) (node (lf 130304007577771) (lf 8265006136212335362102) (lf 130304007577771) (lf 130304007577771)) (node (lf 1513262256791060552) (lf 6125057699778824273932) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 8657969249)) (node (node (lf 9887652997285959254020) (lf 1144031961552699459) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3557187603) (lf 1130534357481406472) (lf 3557187603) (lf 3557187603)) (node (lf 1663131) (lf 1062930883839623188) (lf 1663131) (lf 1663131)) (lf 3359035)) (node (node (lf 7822122132367603810436) (lf 9371810764144247308312) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362575925) (lf 1062939682415673380) (lf 4362575925) (lf 4362575925)) (node (lf 15369543845) (lf 90166933454884) (lf 15369543845) (lf 15369543845)) (lf 3375473)) (node (node (lf 1297089473536032792) (lf 9371954881531346681884) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 15503909063) (lf 16845373544) (lf 15503909063) (lf 15503909063)) (node (lf 62129856913489) (lf 108858631127110) (lf 62129856913489) (lf 62129856913489)) (lf 1143997876692082712))) (node (node (node (lf 2483134469) (lf 918839888039215168) (lf 2483134469) (lf 2483134469)) (node (lf 26941189349391) (lf 7896125303430559924288) (lf 26941189349391) (lf 26941189349391)) (node (lf 12544308438262509879316) (lf 1062926486464200716) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3178761)) (node (node (lf 112711552966797) (lf 7822122132363240767512) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685058213) (lf 85221547048972) (lf 12685058213) (lf 12685058213)) (node (lf 14832804045) (lf 747680010105831446) (lf 14832804045) (lf 14832804045)) (lf 3162439)) (node (node (lf 100615582834823) (lf 8265105198911463276568) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362592311) (lf 91269867929638) (lf 4362592311) (lf 4362592311)) (node (lf 16040960235) (lf 7231916401692590342182) (lf 16040960235) (lf 16040960235)) (lf 3375485)) (node (node (lf 1026915284114751620) (lf 8265042159511796252716) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514274869385) (lf 7305586267904576503816) (lf 110514274869385) (lf 110514274869385)) (lf 132507192107185) (lf 954852741669879836))) (node (node (node (lf 1543626759) (lf 1144021520621748288) (lf 1543626759) (lf 1543626759)) (node (lf 131403384971431) (lf 8855446071655795523656) (lf 131403384971431) (lf 131403384971431)) (node (lf 999917328870719638) (lf 1062927584633421838) (lf 999917328870719638) (lf 999917328870719638)) (lf 3522845)) (node (node (lf 9530605704) (lf 6641611576436974796824) (lf 9530605704) (lf 9530605704)) (node (lf 855784546461073558) (lf 1130533258372415502) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8657838161) (lf 1062931982679932950) (lf 8657838161) (lf 8657838161)) (lf 3342673)) (node (node (lf 10268893333) (lf 9371720694350722990108) (lf 10268893333) (lf 10268893333)) (node (lf 1581121) (lf 96767426166832) (lf 1581121) (lf 1581121)) (node (lf 132507057627309) (lf 1062940780115361830) (lf 132507057627309) (lf 132507057627309)) (lf 878287699444989976)) (node (node (lf 3288653833) (lf 8264961095818015064110) (lf 3288653833) (lf 3288653833)) (node (lf 59928820162573) (lf 738665114269679624) (lf 59928820162573) (lf 59928820162573)) (lf 69826975031351) (lf 864785690951942188))) (node (node (node (lf 4899151881) (lf 1008918479804039244) (lf 4899151881) (lf 4899151881)) (node (lf 4362477613) (lf 1130481580922486792) (lf 4362477613) (lf 4362477613)) (node (lf 761931) (lf 8707610881700160389140) (lf 761931) (lf 761931)) (lf 3457325)) (node (node (lf 46732801155093) (lf 8264952076524132401176) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564861) (lf 1130511268676403222) (lf 1564861) (lf 1564861)) (node (lf 1892515) (lf 792723699739787300) (lf 1892515) (lf 1892515)) (lf 3408225)) (node (node (lf 990878240020267148) (lf 7822284264148849655836) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681079912863791333380) (lf 1130534361642156102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140203907735783) (lf 8781713125362212110384) (lf 140203907735783) (lf 140203907735783)) (lf 918823944382414872)) (node (node (lf 11611234443) (lf 7379517383576880857140) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 882780302345797640) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69826975227999) (lf 1008901984982138926)))) (node (node (node (node (lf 1597575) (lf 1144013272338382900) (lf 1597575) (lf 1597575)) (node (lf 130304007577765) (lf 8265060179407863906358) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396716473473078755400) (lf 738667310071709708) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 3187075)) (node (node (lf 11610988683) (lf 1144037461594194016) (lf 11610988683) (lf 11610988683)) (node (lf 12282388627) (lf 85221279006728) (lf 12282388627) (lf 12282388627)) (node (lf 6510321741) (lf 7231862349700968775702) (lf 6510321741) (lf 6510321741)) (lf 3506491)) (node (node (lf 7822230220957885309060) (lf 8265042148516679974936) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094074909) (lf 792724804284579878) (lf 4094074909) (lf 4094074909)) (node (lf 7047274567) (lf 90167872978980) (lf 7047274567) (lf 7047274567)) (lf 3178869)) (node (node (lf 417827) (lf 7084360466799689891884) (lf 417827) (lf 417827)) (node (lf 44535120453701) (lf 6051198663690790535176) (lf 44535120453701) (lf 44535120453701)) (node (lf 70926084186217) (lf 129749620686928) (lf 70926084186217) (lf 70926084186217)) (lf 878296495806578716))) (node (node (node (lf 10000343173) (lf 954868679756505152) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060943) (lf 8265096213702441074752) (lf 61026184060943) (lf 61026184060943)) (node (lf 117112149942421) (lf 6493992582353198022670) (lf 117112149942421) (lf 117112149942421)) (lf 3195149)) (node (node (lf 3154239495) (lf 9371648634557661675544) (lf 3154239495) (lf 3154239495)) (node (lf 1499191) (lf 1062934733606715404) (lf 1499191) (lf 1499191)) (node (lf 6510338135) (lf 8781442895090918227990) (lf 6510338135) (lf 6510338135)) (lf 3293511)) (node (node (lf 963853893275631750) (lf 9371954879332323426328) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228309039) (lf 1130511270421233712) (lf 4228309039) (lf 4228309039)) (node (lf 7315742765) (lf 792724802472640550) (lf 7315742765) (lf 7315742765)) (lf 3473789)) (node (node (lf 3691372583) (lf 8855355984270085161004) (lf 3691372583) (lf 3691372583)) (node (lf 1663051) (lf 675614718815289352) (lf 1663051) (lf 1663051)) (lf 16175186096) (lf 1008895937198424092))) (node (node (node (lf 4765048839) (lf 963880277192015939) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959783715651750) (lf 8855446073854818779212) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101255881) (lf 6051207677487115059220) (lf 15101255881) (lf 15101255881)) (lf 3473695)) (node (node (lf 1204243) (lf 7527055291976643887128) (lf 1204243) (lf 1204243)) (node (lf 1581239) (lf 891797948303196180) (lf 1581239) (lf 1581239)) (node (lf 876611) (lf 1062931984022339606) (lf 876611) (lf 876611)) (lf 3539285)) (node (node (lf 10268876937) (lf 8855220867485170778140) (lf 10268876937) (lf 10268876937)) (node (lf 12953559217) (lf 107762542051396) (lf 12953559217) (lf 12953559217)) (node (lf 8855504637150434525356) (lf 8707746005082144538672) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 783715955561054232)) (node (node (lf 7046832165) (lf 8855301942174068244526) (lf 7046832165) (lf 7046832165)) (node (lf 100344237589254090412032012) (lf 747672312719130632) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2089211) (lf 918841537910636588))) (node (node (node (lf 110511187370119) (lf 1144026468625399884) (lf 110511187370119) (lf 110511187370119)) (node (lf 106114751783085) (lf 1130494775062216712) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810643) (lf 882786896194338836) (lf 1810643) (lf 1810643)) (lf 3440943)) (node (node (lf 83417800140907063963435012) (lf 7379517368183718068248) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 2056381) (lf 1071941933532561430) (lf 2056381) (lf 2056381)) (node (lf 1990851) (lf 792723702155706404) (lf 1990851) (lf 1990851)) (lf 3162467)) (node (node (lf 188431) (lf 9371810766343270563868) (lf 188431) (lf 188431)) (node (lf 117111747289221) (lf 129752774836304) (lf 117111747289221) (lf 117111747289221)) (node (lf 140203907735727) (lf 96765614145584) (lf 140203907735727) (lf 140203907735727)) (lf 954846689523949592)) (node (node (lf 1417261) (lf 7822284277342989189172) (lf 1417261) (lf 1417261)) (node (lf 16040648847) (lf 1062924286098538504) (lf 16040648847) (lf 16040648847)) (lf 14093889002892771967038) (lf 819754099167117364))))))
set_option maxRecDepth 524288 in
private def p24260 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc7528ca31d4633dc0d180730a5e072c1298e8c800700c46378d171796076c67481630006328c16a806f1be5000e5e5814f1a2e2f2c0ed8ce91d66345c689851f06ca2f2c1d48021088e0e4c35e87150c9a1aec394864703b633a40d18ea319ee18dc001800502620afc0e3823504a603046224031979600c40a886379a26345c28f836517960ea401084471d620e4a010cd171796344c1d481db19d2068c7518cf700420b540378e01038e31bc74280310d6e1ccc31b8eb7029201e275bcd171796076c6748eb585aa0502010cd171796076c6748ca300423ace0358e8c8bb314cc30985d88043328c5e5814f00413aae1e28400871f068c0e681cb05a2093a010cbcb1a2e0e3c63781631a260d941d481db19d2347c29386bd0e2a193422581a316221e1448e83bd0882012c75581cb038e139c15f83890262037c015811709760082755cd171796076c6748ea31d5633da1c7cd131a3e345c5e5814d0752112c1c74eb18d6e1ccc31b80788db7165469044438e761b6a21fc443087d3aae1298eaa9d5f10c4756c36306f13aae12a84049d0b09547424ea98a3e0e42752c1a31d493a8e7518bca9d4f014c75381a319d13a9e029805119d2328c752c2d51bc53a8e0f18d1687fb0ff424c4ea18bca3482388c7350e2110261e28498880b101424484089d3f143c21885ce9d3b0224009813e8c871ccc3214e9b82c23a3a74cc4cd09b53a5e06581ca8d2f1d1c34b82f49cfb0b0c73e4e95869e0d82740ce811c76341a744ce891d050e3e018838f00f1137626e8390871f18ec35186c106ca0e3a749c1a31bc53a4619582289d1f00fc0444e8d82fe31121c3c36b070d3a2e1c88e89818239b435d4e7b897205da358c6b10e6a017c73d4e7d8d7e39f42ee4e8188823a046834e87878a101a6dbc5351b6d0fae27a84f700550f9e1f583e709313a1668d8e838a4a0e42740c50f1a3939fe351872e8e031cd438084e49cfb1bcc39646b583460732315c62b0d691c9e39987269c8b391403c4e7b8d72393a73cc5370abd38060ab8e009c8b39143584e779bca1ae273ac6bf1cea14ca30fc61f0d5d39d6379870e9c730db41db8e388a4f149c22583929ce7056c738c063011139be02b808b001d39b639486469cd7004c008813c9cd3004409f4de380e6378a733c4cb09b53996269857d0c0537ae1aa8dea828b0c6c192899e8283051400d81408bb7147428485c30a661c2439987270bb515960d08045036502961e28402804300840528dc08ac3159427485609cc71cfc33bc71d0ced092e0f6824a8377145c0dd443f887e1262730c0e3027d397e27384e90b15397624584029bb3144c6ec4e5b899e12626b5cd691ad6163c6b34e3785ea38dc39b43e5869a0f9272cc47d0902100272bc36b096212cc1c447518ea21a8617a86ad0d410b261648e558e961a4e398869282f7059c0bd4e53884a1712390c7350e4139460d281f70055187e30f86b70721393e294839186ca0e4201bc02f006e2f4a229c1a30a5a140a074c0e908a610b2726c4cb0805392e296806503953926044806101b1391e30f86b70721391639a86389c8738c43684e4187620e945444e3f886638f639e86dd8e621b7271dc36b077638e602183869c6f1d1c34b4e3586720d6a719c31b0bd517a625085e886ef0d8c1bb438d86ca0e32718c7330d6d38be242849707e138b64b98189116538ae0308067080538a60358e249c4f0c842f54e2580e6100a711c3630a160eac1bb4e21896e0dec1f84e1f8bbe13443034e1d864a15242f74477899a18221f2c1f504fe098a1f0c3e108ee0f9270dc49d09b136f625585411b7918262ef834f0c11386649e860d127d385e70b8a4d0c1a292a70bc6190c2229ba08fc93d0c32244a08cc1190026047a70ac04b0705188e00786230c41384e1aa860a9c23068c0e54e0b8346382a707c2531c1b068c29781ca9c170b540e64e0986a61812703c2a10625381625b83f49c07012c08d4e0181c6050a305c5df0c1537fe0d181c69bfb0dac0d0804d005537ee28983e907011c9625b84988c971cd4325462b8c561c926fcc517009a0e12128c0e5062502360b5808c849f094412783129bef12cc6fac3c507e1073e0d181ce9be7038c09e4df1866605e26f7c111020e00aa0bcc4b902f137b625d817a9bbf059c6ef4deb8bbe134c2c486089bd3068c29781ce9bcf0cb41b04ddd8d66190639486408e27059c6ee468d8e521c4a31ac6350d19379639a86b09bc714bc0e646e78e261ca435946e18e8e1b82339c73b0ce51b9637e86e68c5f18bc3724de18dce1bf434a4ddf89763776196817a8cab12ec32a4db789ca36dc35746058bbe18126edc6b10e6a1c2a6ecc5370ab91c5e38b85b28e8b1a24398873c8e3707d412f47178e8a1d1c38b46318c621c6a6e4c3231b91375e6dc87369bab06940d383129ba707d41174dd19b8a0d6a343c73b0d0d373e1b783710931373621084509b97150c1074dc9895e371e2a185ee853b0a740fa832f0625371639c86a69b870cc40858db49b8305ec0bb8331023536fe3a8835b0d5718d435546ff8c3e1bfc27246818e3a1a0233dc7470cf536f62d985ef0e321ce639d87388cb31d1c32c4dbb8e9e198637e86609b731d1c3a24db78e661bfa32ac167016e0ccc0bd46338c6619520bcc167021a05e26dac16702f1) (q (ReplayFast.packedGroup 6 0x91465486670316107420b85a107961cac65346678cce106449083d70b6e329a333c5ab195d02660b286490006019c044802d008600f401f817f194a327c60a8c5f01160f5404c425984b205940018ca31c0231ba12cc66700ca1bbc0b2800304b21cc2683c2f705ad199e33380030c9205fc68c4c458a4214a468a466782ca1924001806719d20e6c28c8ddd00ae0224021803d188a341c0458d0b048a343c06082c31cda199a687cd290756343a685cd250756342a6eec2591bb938060218067011137ee2c08e109bf30cb46da4df382fe32826f6c17f1bd3329464d81d91939378e25d8176813302643994ddd994a0eac64f4dcb8072147c3998e770725187e60a8ca51942327c28f805b0072187c3994dc184aa1cba690c6d50d6502666ee809898bf30540b78c5e9a3f1c1406c4d1d8e1214ca68dc51302612c3e1e3808c961b2c3458784989a3332941d28ca09a2f05fc65244dd89ba0dda689cd1519ce076467a46678cce070a398c7311a2a0eac6824d0798420eac60d4cf789ae3132674c52b0735328e62383a5188531be62383ab1881311667583ab19c9307e28f85af0e8f0e4439dce4308391cd62d7859d1a491cce1ea8e228e630e941cf8d088e57144c1c24729890e123c201471d813a00aa38ac4b5066205ea383c4b502ed1c16202870384aa1bf62968e108df7132c05246f3857e0502378c913030a22ea377c52f07351bb60b38dc08d5b0c946e5452786ca149a0e1c19b03850e4e1b283928caf1ab432b469d8dfa1a72367c6fd0df51a8e37e86ce8ca71bf4329462d8d4618b231dc6a30c7518a637986288d7f1bcc35f46658de61992288c71d0a211b3638e86cc8cdf1c7433746898e621a2234dc73b0d35189e39d86268d931cec364469f8e8e1a7a347c7470d1d0a6e38a829a8dd71c5439543c38e520f0a36ac7290da918fe39a863e8c3b1ccc30e45118e0e1442272c70509c91ba638184e488f71bb423d46c58dde11ea34fc6e908f51a76378847a8d371bac23d43c38d8a0f0a17ac69f05e91a6634d82f48d071a7417a46278d320bd214dc6830535003e313800e8c4b1894007461d8c3a003a314c629001d18b6316800e9797059c73d4b1180b63a0a0ddc1a103751cbe0d18e4a86e3178472940e986e203a2396c5df1cc91b6e02f8e4e8d7b0dac70a46b786d637ea323c06f1c1503ae0b480ea8b8b17842e241fd834a07f2301c5df0c05181e2ef86068393068c0e4417582ce05d20bbc16702ed05f60b3817c837306840dc41b5834206d20dbc1a1036d0e0e1b5838287130dac1c4439b86da0e6a151c1a7054510b61b8842c836706840d9438586d60e121c0c36b070118de1a98e1e89c701cc6f4403186d637e2001c00309c6018c3238d130062017c67486370d6e0b54735846501111ade31b86471a2600c402f8ce91d6a138a0e5c02b09ea072a334c0631cc1191e27184550c8e000c271864980c6056474e46478772000a31bc4e302b2000a119c0650346094c0e5422d845a0bec11946218902101a2ecc1a31d2d16b62c085ba89c7000c2d680650346328c68b8d1f0a3a05942ec803106da14bc6f183b903960afc74d8089073608d40658c6f005a010c01e8447188a03846838c1f01160d8c06086450c921cd435186210e5e138c73745d9800616b403281a31946017402b8d13188a14bc74b45ad9946176467445958b1e14ca12bc47b05ea095c37844e389c61772220c5810b7d0de606580d8857311f42408402806300c40a48d130006345c5888379073a0e84683836b0086165467b864d0112034c651801b029631bc2208e030706045c15c8dec8b2b345c0ec859486f319a468b8d130a3e0d94001863718de16b4651864d1a0e00ec1bc8d1c8c6f00c40a48003007e191c2d6c5950d6e344a14ec3510539165601881491a2e344c0018ce900ca18dc2ca42598086022212bc6fd0d3d073603281a31c9614b412b8259039916566748d171a26147c35e86bf0de61c3c6748d170cd214cc69081a30006345c2d6859519ee346c12a8e4a8d7b347c01881491a2e344c28f83650726149c2238eb5194519a668b85091a39193e35186688bb3193c67b800301a23a32018c0311a26000c2ec8d170742341c2208e3b0a2634647508d1c839b073416883128bb3000c0b0803f0bb233a435b86479946018c0718e7308ca11ac70082db0235176635e800302c2345c28f836500ca191c74d8d1f1946348468e846508e2112c29385c3126e1afc379870f0e5a176235ec0031a2e14142858e808c9f076468b4131878a0fd2018c0031a2e344c32783a11a0e34740988ce918de147c3268ca301c2347c2e1844b058600c2327c13119d2344c3278ca30d6f345c28f83651a3e34742e1844b1cfa149a327cd1318de000c68b851f06ca3474284864d1a0e00ec1bcc43106f1193602183bb1ce50de61bc8e470d5d04c600180651a26345c0b281310c6f0e741d080890086341a098cc6f1a26000c0328d1f0346345c28f83650c8e328c070844b0a4e1afc35e86f30e2a1c3c3268131057e073429686371a35191e001816500ca068c68b851f06ca0b540e6852d1a36050422383930d7e1bcc38786379a3a142436d8532838f134470940318262177473f864e804301940444005891e115a001cbcb000601547538d1280072f2c68b81db19d2) (ReplayFast.packedGroup 6 0x95470881c9003200446d681e11a5e0b4c168821b0626085429d81fc87f7134c1c7c3530c0d093e0268386839b1b3436240c187f60ff204bc2bb0371013e6d880971b5a00b40088057181a076c0f181e11aaa35e4697804d009201146c88c97186a0ebc0278d9d00aa030466e82d51bfe08d41298c5b01163a22060c057181a0534111404f8a16015c60683af03b635542748ea518b63374027814d00f218e46f28eaf1b65025e6d88057181a2e745cd80c1186a025c0e68d2f1b5a076c0f183a91aaa35e42928d9c839b015c0e68c0c812f36b402b8c0d09ba05240178b9d1736076c0f181e11aaa35e4697824f003601cc037806b1b3a337462d814d01162c4464b86b9057618fc0d9811503fe05b404b424f84360e3c27381b9036e0ad410a824f06260b4c6ff44dd80ae30345ce8b9b09ba36746d681db03c607846aa8d791a5e1496039852f071e086e10d82b7036513a60368057181a076c0f18d551c1e35e226ec057181a088e2928055005e3ac41c840c180ae30340608d2f039b07846d640c180ae30340608d5503b636b2060cb9d1736030402cc0591af10306111821d036e159427384e9056a0e3c1278019039207f4169831280b3015c60681e31b59015e5ce8b9b018235e402b803d00b20ee46d681df03b234bc6aa80cd039a088e15b822280b3015c01e8165018235e404480651aaa07646d640579b4e03040b2805700860eec7244057818235e461a866719ba36441b1803907aa137435d8c5b0116015c31e806700ca36746aa839f00b118f63338cdd186a05940608d791d36022464b804101c234bc0cc82010c3a18f404d46bb82ca199c66e80c100c23a6c0448c970082052c35d8d2e89bb03046bc839d077236746d6805d0b5e1372333cc35018235e43268d910cce0e746d38dad07aa10742d7861e8e6b1b5420c4667818235e473980410cce34ba399c6dd08f51c16058825a8847108c72d46fd896e04c235dcd91035235e461a822d04b608041ea88ca8ccf077c6d64223844606ca1f9c51703710586181822e8183369c06081611b220eac6d6416181820e740b08d5500ca199a060c1611aaa37046d8806501a2316c1f98d9d00b62c4435c86bb1bca39b436a80d3186a022c6d380c1046a38446d684e70b2e107420c8d910796010c1dd83848cd3145c0db43f381a2316c0b08d5500ca0ee4377845502fe33720b0c66902c20eec1dc8d911b3a369c6d686db07e61ae20b0c66902c2325c06981651b5a1bf40a58cdd1ce601040ea8d2e8dfb325c61a816f116607540ba8d2f06660cc4379c041036519a63348da68da3133c74346699b5a0e741d283ab1b3a36440338667808619160b2808882c300fc0b086451b3a019c324c3b9011119160688c5b01a6369c61a86490cce35546e08645162236c2333cda70c92034462d80d3186a191436d4649874a36b2322c6b91bca05fc66e864d1b2210746d645d982160cc41fcc4bb1b690fce6f2841d01a630d212dc3f309020fe206fc52f0bb1026612d86fc806b000c04c80df1436310c01a8c3b00ba0e741dd8c471882147c2858c4b0a4e112c7188dcb0e1230440698c3f0b5e14ca0e6c1cd080900d601a80650c8a286c20246458a5a382a26ec4190da61b446f28e3109b9190e2d7859719f90c26131830903f600ac0758487890e123c20340df806a037c02d800300ca02641ce83bb0c861914324852d0d6a0b543798c1f1a2d192602d86670c921cd428f87468ccf33e46798cfd0a3e142c2cb8e751621190e04c83bb01be016c0018035073a135c3218d2b1a22340c28f850b0b5e39d41c8464f891a125c20146438716190a324cd250e6a1cec588464581be0e2c01a864380ca1c12294c38b0809070e278855a81bf286c01a8065080a14b435a82d51be500d606f8c3d006a30fc0ec8c4681bf1ccc00180350132070c6718ceb00b60e7428f85af072238c438483bb01be33920e1c099073a1ccc36d86c10c9e14a402d86670c8608ec0e186488c8702641ce8733006a199c1dd8cf319f2142c36d86b91bca190c635817f0cd237a2321c03b1d5a10c467f405984760164045803907aa030432286430c7e1b4404d827908311cce01a80990772344a379c17f193919260ec8d1683871bcc0e1462d87a6388a30fcd21083100d604c8003143600d461e8c4718860eec620839d01a6192460840df8a1614ca01aca1b01320e7400183bb006a33ac6738ce500b6147c1c886b91bca10740698c16806b1ccc1ce8c4506ca1b6c35c86c1006a0e74069817f0c3d00d60b2864f00b2066c03180d30c5a379402c819b027e050473080df057e070c05e8623006a306c01d8c12806b107401a8c6c8e6705946f98d051a2a01640cd806301a61ccc60e462d80c6034c610808b027e398406f8c71006a18b260ac5070b4214ca50dc3b901311cce1b1808b083a00e4357861d01be04fa333c08701311926358841c813302640328165011200f43778d1e883b00e439944178a1e3ab212cc127024a286a04cc099187a311c12c81d9187d096604c8c3d188e192461d825902ca000c20b8c430db61aec36a8cf7083a16ac626441780ce034c74d8089182230e40218c41029605bc1ea88b31bc6246204cc6491bda05fc0b280d30132096432480031942329464d861f182a016c36d804301161aec73686d50182))) (q (q (ReplayFast.packedGroup 6 0x37fa464c8b304b217a44648921183a247c47784bb123215842a284110c2e36a2477c32d0d72237413782df11fe05ec6da8543011e03b460b831d052a06ac1568d21042522ce12c85e91166246c17288ef123a232449081ab04f2252c49185430c1a25b66818d7b12b714540da494b869e260248ec8b30bd2096448d82df12da0b944778183024a252c4c2831d035609e44ad834d123a18344c38981899a181a48eccc51a0639ac0d9491b850a0b7c4b682e511de24740c1891b1295247617288ef05be25b414288c912370c744ad48b3923622cc0c3891e9237060c0c5898284b30964196832911de0b7c4b689811166061c48f846108d2050448e891b023204bc2e68c40930325b44778183031604944c1846108d2050408c898101ee1734632496d91fe060c4b6495b852a256c0c188c9134a23724adc94b12b626960f6899b84d6258e0df868291df23bc0c189628d070d0434142598bd20a1c16f82590316232446e88ff068a07b417288ef063a0a5413581bf0d071a6434186930d0230e212cc2df050e17a412c89b7123e279c50e8125068a07b41728ded140d096616f828705220d8474a82e5066a11842df8567188605042f4899b11fe27544d289f70306096413581ab12da32742b282d2933705042f4899b1192237449188ef123a07b4264831d0d75266e2f4818304b2273c4dc899b136a06fc2eb8cb4939f37cc0df895b13d6273c4f282d30356175c2b28cac9be732d4658826b13d6175c4f24ded863a0a540df86270d220b126f1c1bf048d377e3a282ae9bbb12c47334db384160bcc1574db1865a03b40ba4dad9b3a17ba6d3c0cb04c536760f687370e7e19ec33b86310492082c0ea85b09b2319e431981709af302bc6ef4287869a0a1c1b04d5583da09bc1074d2f8a9212ac2f84d2989563872692c3c507dd348634486749a3f0c640d585cd06b60bc41574d19852a345e2e687469a170c646854d13863209b471a4d118b02343e06584069a17374470e4cfd896a3a62608c6dd086d0f261e48c108a9f15542a785028103020406e4cf7869e0cac145836099cf01840444ce5864217342f6445189d2114266ec56d1b7932a61468e94994f0ccc056817502020424226848100f600ac7288c2101a20232652c57d0c1531b60548c6c994707d414080cb0b120d541314ca184fa0d6a637c56d0bfd31b604f802a98230314046448989120fd23a8c513070d194e34e87408bd317a43298c11068231b40c2818d19422e743a8891f066637c40bd817514aa126c076810b0636281c14a85cd0e8e0ac430c868518de295a650c5e908e630fc6064c9f8a82326e1ad8dc50bdd31b660883410bd2194c48582e713f60a542398c6c89bb13741ee4c979caa17f2636c9fb173a28bc1998df1145a129c1908c6d0b9a1d1c15886170d0a28c4637c697051e07ac6104c6d81da03ec4b987b186661ec23a3c3210e8e17b262fc6930cb931160e484e30b0a1012621c52d0391310607d8c64987f0ccc6204c3d9b7217fa608c5e9187e304461e8333188530fe2f48653187e31046068c451879316e21380ea9897074c69d4c478dbe18d41594c459882310e0c282e112d9310625a844c987f30fc485818d123d2e765ce8973031a260a61fcc3f05c2287261fc18d187b0b845094c3b906606344314c21815a308261cc2c502fe091a610c175184208ba61acc1f045130861148109183f14540dc4667865609fc33342c7837e0b1a3d8c0ad02e91d4605689828bd30ba42f4424d858a05fc12647178ada1c5a2f4c28b0ca61ec4490832b0ea2247c0c388b3089a195425c8919123615042f48e95124517a630b84c30692307c2ff87490e7217a42e68c1785ca23ba3a8c653182e22cc1958361069623fc18184cb09b6126c25887511235307e2b3856d07ca237260ec4b51ccd1ec6146832b0ca61ec41b08303183e308448c80ad116612b4195828d06c20d2c47f83030ea211a448d475186560b943a888ee8f630cac146891f030e22cc05681750f620d8260dc74118271b3c26c47b186560a34181822f045215543d6c049012d194e0a481890306062c6088c130ca6260c056828b02920d84181828b1841194e145814918360d8435c830106060d2c61080a9013e02b426483490f621eb44ad896d024a307434a86610ca6060405d80db00ea132c73382b902a611fc240806701da101c0158ce908aa03aa60ec1bf058a0a5460e4c2181b2037411480610a49307e2ab80b1045d3076172896287cb032c1f24c13981a304c25a8a2e98370a2c74a8987182f02b416947178e2e17fa609cc11089a3032608c32b0666303671681850306242a5cec187030a28ba5cdce630415286e14a81bf0d061a0412446bb8bae0a5435d4751852a1a2e19085cd01f60ac434586890c661cf40b885f1011e14f411747478e8a0ac239dc1131b691b9636e84328d771d4430046b9850a199e1a683608c7f12d46fc463d8bae17f20e6c1cd07b914ee18e84a5012a03ec0b8452580820222274c6e50e9d13763518740889b02b40bd4417845207e42ad43fd809206ca169c4b50e25095e210825681cb039415142d18862105a04cc06b0131015e34b8671041d013e6d6804f1aaa015c0ed8c0c849f145c127421b8dc6113210ac0470705016628b804d0711013e02c804f0a5a015c6068b9d1736) (ReplayFast.packedGroup 6 0x1445a08b1f1d4a2bca048cb0703322cf41b18b51005a0bf40b384850616124c0f081d515022c7c0b2803f0c8e2b7422282bd16a62bcc21882ab0b8603844b289a111e63a7c04881230c3a1c7a04bc1e1012e2c1a52acb4902d205ac52a802b0342068c561cb0703aa2c7a52acb4516922ab4100849702ce12141b584ed09f62cf41f883d50f6a29542c6855a94ab107435986d507aa0eac0c3841e940f061442343eb82d205ac1f549bf873e00da102c4f10ac508061008b4d16a217945ab4201840a0bf4186822f140e26fc5b38a551526010401f8ae90402121424b83f7157e2dfc1ea8b5e94ab08140f18b8a937f01340218a13162d026e045809a840b0bf4186822f140e295457680dd1586010c1028a8503be2d8a102c485092e010c1fb803f008208141ed8b5f15b22b842d489bf03a22b6c2968dfa96bf059c5ce4ac394e201045614b1983ba2c4a576c07501b92a16542804d008629ea542ca8500822c2a55bc2d51cd5295652a8ab715da29ec0f18b1295db2adc0ee81df151d2ade52a8ab715872a9c0ef8aba956f121424b8a0700860fdc17e830d045e295456182010086164c55b8b5f16152ade02181df156e0f6c5b14ab78b262ada561cb1903be2e3a52aca0705fa0c34117849702d2059c242816b1bfa01241fb8a5516d62b0c57683db040a2e760b7894c94ab121424b816b02d237f41fb8a0700820bf4186822f14aa29c40f18aba94ab164c1028a5516bf0f6c55bc5bb137d295654281e316c5284e0ee8a928397068c0e542018402284c55f42018402081458b4a0785fa0c341178497090a281c5a68aad156e0fd4583820714aa0f5c5a24ab785fa0c341178a2a94af1234528c36d080528ae0b4816b14ad281e50382fd061a08bc5158497090a0fd45288ab19552076455d4a5182d205ac1028a5514a20f5c6fe8b2903a2000a52bc1b7034213b40154a5582d205ac3ee87df0055294652883d707a62ac2528cab707b62d7a516ca2d03be07645814a2d962607445964a0785fa0c341178a2b02d205ac5988a07005606845164a0785fa0c341178a2b1662281c516c1d1162d28ae24b8169090a05ac0d1802b06d613b41fb8a2b157e28b40db8b16945b0dac5b382010fbe0f545bf4a2b890a125c1b583f71456121424b836b07ee080c3ef8a2d15620f4c55b4a2d86d60f6c1eb8b5e945713b41b58a2b040a1f7c1ed81b7161528ae0db8aa69427080c5534a0789da06da2a6c54d0aa6140a177c36b06de0fba109c0b502f9083610982ef041900162678005081527ee6c38bfd0746365a12cc3ad0756302204ecd8b17ee0ec46c74037806e096460685e9183a02724f3c27b06b527960648399080926de2b185ba935318644f2491f894e17342f88e3d0daf108421b45e983160634485409d945e062448f403784b217a4239809d031a26dc19d8b9d006e1b5c4d48a570c320c6413d8543143a295425385ef0e861aac39e86891a3d1d1626986068daf26dc52b80af14a2151413d83190956186464d4037831a26dc18c8037011e02bc52887450a9234bc39f867713d2279c36b847d0902344236bc18d015e294436b818d011e02bc52887450a920c64697873f0cee27a44f382f705f630e24f4c31904da27a236bc1791b6a1b5c52a4745831a1d142378a5493b32f3c69181db19d91d160c685cd05ce281a01bc9b7006e1d1452849a99232281a3a2c549143a295418c82770dae05d41988a070b9a06ac697873d0e7e1a2433b8db28daf0c64076810b140e17340d58d2f0e8a0aca01bca1d14aa16344db8149079612ec0bb8109021606cc50381ab0b9a3094001815702be107c6558bd3006e1b5c028863b00f102765ce89a9145e0c9404e8a2b097602bc0bb8a1d01da04240858a2d13f6128462081b30356000c26b8a1319ca276439e837308771b7421d4a13894217c439e868905c20ac414a8a1298231d446fa49d98a7a096a04ec9a9064a152404e430986aa387a04eca2f098626a45ce8c3b013a3042132c411182d027641889d90512032c2c080d901b6101404e80a700f600ac08082610dde3a4c09a835106110986132830304c128760868bca93b328744ec4c41821604346324a1d893e310450e8e1c98cb28b42e689fa98831cfc33b81ed04d6083c105808f035627ec48cc331123130e606585810512098a608ca310822304260bc61713ed28763078a1c982327dc30b860f146228763968a3293ef127c60d8e1c93d709ac4f4c1ed041d279632985ee93ab02bc0bb49cf8bae33824b1c29512c526e62e682b0936b19ec338467f89920d242eb867e930f01ac6ff498583da06fc12449839d2610124c0cc110e7924862b6891d869213242ff491b8d120aba12cc2e904b12466085817491ff14540db4657895e150c3068dac8a770c8c29d85cd0cae1d0c69748c9895617ba459c1ed00ad19fe09786011b76060233ec6970ce2082a12cc5e904b222cc464818b0cfe0cb433e826904d609e41b0834d13d119fe60e89b68cfb23240c588b304b219f460e8a568cfb23240c588b305be23fc33e8e67143919f6196817b0a86023c092867d0d72399c4f3467d868207b40df867d0492159c2b68e6714b2182626986088cfb19f433f86730d26355417682c491ff062c19682df096a287435c832513ce07b40df8683052a0b9450348ef80de)) (q (ReplayFast.packedGroup 6 0xb9c0a04045808a23fa42cc04d10b101b61008a13044201b4008885901222592509c06d00222164048848d14262684039806b0149284e036801110b202440b3816b017225964d0806b01ad01b60b4816b12ca216410f80451bfa295c036856092cb02444d08703091a125c4b284069343284c4d08a8e94af125c24280ab07e118ae3158e9e9427284c59681d31625284e0ed81e11605268659e8a7c81bf018406f48ff8a2a089c0db43eb87d606140c687c287d71eac0c3884a860b062c0c4884a8123059404840df819a03440164091860a024406f806500c62bc457981d915f9037e0488305005a00f41f580df1426191c5778af303be2bf206fc22713410246182816914ae037c5778063027e04f416a80d316062a9c58980030122111c24b848d090a124c58683a500be19346e58b0a81bf037c182806500c62bc40ea8afc81bf037c47f452381a2100a06fc30501be024424b848d09262bf40ea8af11b82115c6878e0c81bf034c0b4813f15fa2a940ea8af11b822bfc580852301be370424b848d1c1a094c20340df83462ac457a8af9074200dc53c82331c222b1411a80de94f3020c1f54a5780822162182c305002200f40168043010600dc0688a5702fe2b3a52bc17f159128b6273855a860b125c2428305145a02240698a5700da0eec1f8861d0ab50af608b82bc8c3b05a40b5861c94af05a40b584fb09fa00aa516c067060a23fe068864e860b28b447f802d019a284c24b8169091a05ac0d18304945b125c2468e2a942728b45618b4891ff125c246851510b206dc1138e2b0059216610f88fe84032dfc24b848d1426100c1008abf14f2011c1b58859162e2a145988a5703a22d3252bc201157e034c5498a571426193a542c16902d6068c039802a94f3284c3278859090a125c1f78201157e29e452b8a9294f30c3417e816702d600f4069822b0171295e5098859162e125c24681dd03a62d3459880730e06101a509c201157e2a7c42c8b1704022afc0668a1290b3080455f849702d2059c242816b008a21645988a791bfa0fbc05c821d169a295c0668a8494af080455f816b008a125c0b48a790342295c0154a7994f2125c246840304022afc5458a9f819e2d32545c061152621640eb8b30950b075c5494a7b8176100a53cc067152621645988201157e29e410e81d71699216624b848d1c52216253cc045092e059c242816b017219a41f7485984022afc02281a1092e05a4246816b00560db42018201157e05ac022849702d20684015836d091a02642004201811e216456a8a7904022cc253cca7914f62a4a100c06b04022596129806b0e06259253cc85915aa023c53c485990b2125c5428a93091a02ec1dc840290b3125c242808f07ea2a14549848d0176100c54f8b6707aa019c1b68a8b166205a40b588590056010458b81d51715216642c83ab17152a7e033804315620edc277838495172a1454980bb092e023c2468065040237042034a858176125c047848d150a2a2c712802c95172a1405d8497091a2a2c2034a9980de0b546ff4a8b8176125c246825515d2100a542cb3114f7076c5c54a7980c203441004965892e123453c406d892e12345708adb00da25941298a7995d210024b2c485091a01b456d84db15c2163414780d112ca2c7c24b8167090a29e455d8b95165a135c0e98b130a2a06dc026804907e22d8c57283d502de262a53cc3b103b6078459a8aa91606146c28a81b7166e01342848b2314e314cc6ed841c92cb121424684db02ce124c5458a8f153e29f453884d703aa29ec28a81b712ca2a640268a8514f210c4222816f131d2cf60ea8a7a965307540014b1f96f6076c594406d95b62b840364199895e0c9c2f7406d805a01b40cc4ad396920ea45a04ac995a60eac5644aed83061dba574c0731c192b6e56d8ae18b6e03642db802d00c2037256fcadf163e078c5964adf83ae076c5a44adb892e12342034a75805a2b6c0648a7495b702ec06a4a518b32219230ec4ed09de00aa06fc05b0c3900b601680df01320362182ca510055037e016830d060a037c0cc4ab386da1002515c0f7123d00b65158a2d00592ac60b4816b06d6010c0154a5589fa158a515ca2b02d605a46fe8497090a0fc40d080dd008200ac52a802d15662ac256cc78b03061f0a559c16b02d20684020802b1bfa2acc59181d916c52ace0b383d5073e1ed442d808703061dea52ac36d01ba059c5598b5b07aa1ed40b7818315be057c3bd4a2b965200b40ec8b7a9343010451540df9c1a037c131496582d2059c02482bb02c60452479c9af030e252230ec08b1d150aae1de80368333125c24684008247077c53d40e18a6e114a029c1e1160d00b65a48aad14aa014c5a0851f005a2a040218041167a2c1c1d081d5163e2d140b2841d156e2d4c3578af31c6201742258392805b00b40f083a903b601545838b1f00922b745a980e1029205745798eb10a4d038602a802d156e2bcc293814d1d61014e52a802d16922ab40298a8103c20384583804915b9014e0298a551692080424b830d05fa12341828485008601041148b0703aa2c7c2978e11019630e420383f11cf103860b4816b03c2076c5838b1f1bfa3a940288b3d15e60ebc0a68b451c8a1072048c16908aa04fa029ca5516922ab4100830d05fa139c289851504520242028c05500a6) (ReplayFast.packedGroup 6 0x19c46dc8ddb8c1a284a612c34304f20c746124dcb8516379a68ec96d065a35e435c834913e60b7c51382951a3a36fe056828b02ea379c18182291b7708bc0248c1e9a3b30ec4e3831d04d607b454f867c92db25b468e82e911ed34764b6818312cd261613c856d130931060f6824892db25b44cb818305d224fa4b6c2e912da22ec16f896f052a31043068bcf172a263c578c45b132525b6174896d18822bc416f8d1d1b76199c6df8b0d84e615b4586496d85d23104578896c9b8f06ac13c8c6a92db36ec4b68d209b77060c70c4c41932a060c174893c97c3150c33e4af185be09a4145828515e20ba45f0424d8cf61a3c1264be1962631044cb89c9127e27d451481ab03da0a545f04c419b7625bc4a9895d18820a5418e81ed0d0536ee6dd8dbf830623926ddc6571a412bc64ca8af1138e27cc513831f1b6707b414a86828caf15b419186569b5b18ec4ad8d8f8aca096a6c3c03501ad26d64da820a9a5f06ac13c8d0292db06ac4b64d21830623424b6c2791a0625b431d895b0aca096c54f4d1f9426375c4644d1d92de060c4824d1b9bae17ba68bc29517f1343e2b38602954b15941fe8174913b2a9444e4ce5897205ea5bdcb7b134d2a960928aa495e32bc44f94109816604240ba47518a821d42670c5cd01f62eba151c2a30625048609081808b3f167c2f28d728c030d0c2eb86011caa0b1a586cd7d037e2c32656c2e7141d32ae23a80368e8f05d42e680ed0e8d305e25d8109182d329e6df8506994b0c6c1688c6f9b8a38d2632c12f16cd317e14a84c9068e175c09782c718be06020bec33302f9312e0ed8d3e988b0d0c3004c4192ba06fc4b74bbf81e62efa61dc1ab138d30962b681ed14350ac618b82b0982f02d40bb4c0d863617ba604c42909312ff63a88a3e8daf03dc36b4bf983da0c743134b4d864217c2153c6730c4e0a9c1054a9f969a150454f4b4d969a271a5fbc2290a6e2f5e28a855a86a70d4c2698bd70b06182a5f0c0f3063e2e2e5c582ac97af134c28185850c150abe14a82ae8c4311f43104bcf8b9a129c07b87468c0313143004bbf81ee263a5cec32111912e560948b669237246c34c4a6d898e29b25c7c3530c152e2e344869896272c4c4eb834313e92dfe0de80bb04b92dee0f689d696d70cfc2b684c50d752d9e1a185d70592141a5adc2290a2a2d6a5b1c2a106e12d7e507860d14212d6e02081b8937303ec4dc4b57895e03ec68b4b539402184450843f3809a0fca29cc3190415102e29c840a96a3004408b4b4d8a92297a5a4c9af168b18444e44983930609825a0c8470c22227a59ecc5f058918062eb8600966f14b435a421389760cc4109487390e621dc0154b35898a175c283842102521142598c1671b9e12ec43b4b2d864a083c594ce630be129863088a60964712ac2a085f085eb198417a4b1f86ea10cc23cc47907b90b061a3867b05812c661a78abe841307b41044b17896e0fba589c33f068e28a2585cb0b19f2312c5f34b0b9616076c0f08ce2961b310c69f4b0b978a07545ec4b078a5a162a581c5d702522efa580c3a117f12bfe5f08beb03b2302257ec32f021e02cc0ba4af98e6e36e42834af580c604f2579c395099e1002567cacf17c12bc60df8a2695df1a4c1654ae598861812570c0650d692b7e2628a12822712e40894add8afa382256dc4cf06a63292569cc4315a5175625583d70bdd174e2e985d50dfe3472002c06f00092b5625d813095a7138c4c38404959f2f5c0ea8c08959304a42eb82ca958b186444c4ab38ace2aca561c55704592afe2be86049577134c7434ab381763a1a38dc395080907160e2871a891311f424441f98bc607e418942c1858209220bec0b702f92ab639c85ee8427043c1094aa9930e3112315c5c30c551b9e373854a954f0414087802a954b04bc49b489d920a049c511462b8c5600ea44cc899113a140a54fc543137905f625d817c9527097c5498262951f0ce45474a9380d61ad2547c33713ad2a2e1b78ab2950b2ca46a44a81837e34fa53ec0651bfd29e632a8994856b0ad41894a75894e371a089c11302f9149e19885269193150446445738ae615e42814a57866236d22bdc4cf080d15d62ba857b0a0528ae2468ca694270d1c6374493878a124a4b2c4bf1b99108e28d84228ea30c845154223874e088a14dc19f05350f0e1b383c28b2b13242ca45078686141a39dc4cb1d0d1bbe259813085a3129c672403b80760b42360c3251a5d1136199844c8a4f12e439d405d80ba149a334cdd11c4d18f619681788c77013433445fb80e61bba0ddc04d037516561a485fc8a0f131431e4497899a0e3a249cd1b07e112360568918887f02bc50e42c19b7217ec16086968097012c21f875085e312ec0bd42cd86aa15fc30242cb859a0bc416544238a0e1652091c4b7078a108a017cde5005d025e0c28a3881231fdc0c387a080db0334201405381621572028c187116100be2858376805b0804036805115be014c022802d00e601440298045005a2b7c035802e80a702440298b488123078c58c402f80a2125c246802f081501460488a7515022a3c0228122805f14dc185849315be14b4323802f03c607745898515008a00b400f85c508a500be5698af316822d2402881e10a3e2c1c1c88515008a1b040168aad0c7600440178079012e053456e48ff85b6)))) (q (q (ReplayFast.packedGroup 6 0x26ec2a1853280bb093c022851516da2d1c0f18a8d00821eb42708b870c562b8a005c1ff071a09545be850b049e2e042918b830a6a163c0058ab907b61b9c70a400b84aa2e045be8523170614d41c68b850a16147c1b2824f043a2d1c0f18a8d170e170c211870b0e1237943808e310076002c1c9805d16222b8c2238afb15a2057c724452384aa2e041c68b7d0a16147c1278523157208745a381d90b462cac2968b870c8e2a6c57d452384aa2e040ff838d16fa142c1c5824f061e125417f848b011e00e41ed8e15045e1acc73686411656076c54680d101362b4220fc0cb080509561c6825507a60f5420f8b8d008a2af220fc41f15960e3412a83d514ed107e565838d04aa0f4c1ea841f0b1a19141278b6d171a2b040678ad7160e39d220fc645071612542458af7171a2b042878a7684ab191420f8af704aa2e345c985e5172d095620f86450716093c358825514a60ef4068870e84ab2b2c20f86b104aa191457b838b092a122c2d08b3303b6148c54a46b18c8a107c57b8acb071a0e2c12786bf013229cc20e86af0d6638c436a86db08321684599441f9596191420f86b1008a2db455e8a5d14e62a8a53bc38b092a122c2018a73813229c45398b2103c6033453f4a7383b607640668a8294e32abc0ec8aaa8d63107c565838b092a122c2e08e6d0d62297453880cf1556076c0688a7294e32b1c55181db01a629da52ec38b092a122c53d46b1871612542458abd0a1f033c201441f8b1a2b2c1c6838b049e1254245841f1cda143c5c68b2f0a1a1ac470a450f871a093c538441f871a163401c824f0a2a29c45cb838d0c8a093c24185df09221eb42878b93088a2b9c1bb84310d66297436a860f083d29c628f850b14e12dbe24a848b1cd92bde2f18bd68c570a94315438d871a2d92565c38b1c191c3e1c586bf892a39721c6cb610c8a093c28f838d159639d435f870f15ee2cfc5b68c1516d12db62f18515043e158a57bc24f0b5e2db4299438d8a3e2d841278e77167e078c0ec85af150e2c945b68b6f0a661c24718838d00ba111c57b815b1d6939de1c580d1150e076c59280991c1939d602d8ea89cdb02642014e4188a63832287c50b0a1e2e4a70ac0391cd92c1e5b6851f1ce92a6e73a805c84ab178c2ef8255160d191624a848307e201141f7424f953619141278a9116e60e9c5be4a9b849e19147208a8d07522dc2322c64500c2122c127849508052a5e2a580308e472c940ec8b3e8c8b0e7432244e1861e0bfc0d981b90a2a08ba127c39d09c239dc12744e19c2a0e742708b650062152c38fc1a10a2e1bfe39a868d965e075c5a5454b892a120c42c8e5307e9138670a83b103b62d840d085170e6a2caa26fc5350b1e152a127ca91049e142454d424f9c2a2a1c732852b152e068428b873514fe0e74127842f00620f2c1f982a50c7607fc54886ff09be138454685971536173c391868d0a9639ea37fc1a11c2a2a1c28b873514fe39942958a97153a2a440cd839d049e10bc732851907e60a9454d85c30b9e1c7c37f85351cf72a540ec8859150539e653f81d91505385670a83ab075e0e7473b8a8c9c2b3854548839d1cef019c322c0410c8938561d68b7c8c5b00cc31647358bc617841b68e148e1b1cd43864e6f874200ea736c3db06ed1bc602886f10312060c4bd4e658bc617840d0836b0a2e140a5b6c50b0a122db208bc11705c6047272dc32d02e93956195828d06c11c961e287249ca7087431d4e4f8d56328261dcc3b141d392e20680029b3b01947084b5180362d42334c31704f6150c3344b95852a2e52302c3550c09260616885cd13012f9e1a4818096bf2f9c1d783a91ab106d60d981b50022139c35a430d86822d7a17ec30d005a14f417e822e8d17129c3454a1b867e286a4d4c2731b391aee18d89a886870d0c35d4c2186663082724c0691cc1274e1a189d29c8f077c0e88d469c8b061c0c587569c5b115470c4e2b85ce0142714c3250bd936fe0c68dbe9c4f13541f54df3831a37ca712c47508ce0e6a00cc019002202e270ec48b092a101a70cc07107353856297850297cf35741d18d6297cb17bc39c833d0d4e0d6a5f1cbe717c60e845f24e1389ce0e6a115c1a10455383e58582b516962a0c0ed8b209c1b122c24a840082270cc4089422b834a08aa705c5150ac53826127825a992f14f4016410f821e0e0a4c4c343192e0b3a251c4a3093e12744c4410f8662043c02381749bfb12ec1f740ab815600aa52ac4ef14a9081627382049bf705040754df3830e1e9a305c2f70c152aa62698b8f155137b60c6818712e901460c6818b00a10ade2898380856b0adc15a42f1815e0bc26dfc18b0edd0b1e19f82c69a3b02b406e4c41918e34a44864c25897211325f0c47f0b892d7e263812f03012c4e1e280b11c092c3617b86068e9b1d344c2c4d3069e181a4b6c26b18811d364b6832d1626283c50886b9069213244e882df13f21d34145860d16191d364e889f9141e28444d189850d021d345af8a12962725b41968b1314de1ae44fa834505be36fc4fa8a29052a09cc4e48b7b83560c740f68be0962725b41968dbf05be34744b6832d1af21ae45528b13184a0ba41398b7a984b26740d5899d13da15142b0860d1a612dee2648b7b052a30940df88d1024a0b14349874b1bb52dee5bd89a7143e06ac18e85450416) (q (ReplayFast.packedGroup 6 0xdac25d80af07ee11342ae4113815e044a1edc55d04b50c165d08ba303a22e7a0aec2e903061e2a036c15d04ae05743c580ed09f613b41b58151060a222407b881b0662295c0ba847d090612ec59880ad00da158c1bb8bf30862302a036c0ed02ba1e2c036830581da05743c584b91b6a0cb4182406d911203dc40d833106da0dbc52b817508fa01b20aec46f111211d44318467112603b4173881b01f61f0c0ae837510ee0f6625d89d482bb17341b6836b1b0a0574667844b1b250f4e46485410e7e1b341f0438d8642374416843778a921f9a187c85b08222192183c3070ee6060c3d54307831206143ab42ef82ce12d402e42bb857621ec2a487ea857715042a187de84af391456c4255865632a2129c4fb09ea13b427f82531132183445142538c2e183c453424f89660bba111c4cb1515067e2658498833b0ebc580419b833a067c313409b86520d82039c57d080101762ef84cd1b9d01660c5818711790136196828680772d7c5f14039864a150c25085ee806310346f6400b84e61c5a003c00b000e399428c851706d6093c2f185e10072114c0188b851706142401d84230a662e042cc8859168d00ee005800707e62e140188b870a12170c28b82a50e161c842e7842f00b238ec2a58a8d03c62d1a01cc00b16fa002c01d8031000e002c5958a970776076c546403196fa002e003863b009a002c1dd8031152e05940448061006702c406c400b8016001c039809b00662dcc38f8859171900ce04d800700e6002c0198b7510b20172019c0070066068400385170e6a00e404dc00700e6002c28b81a1152a2a2442c819a80e7002c003807310b22a54005800710b239945c6809b173214b4129409b800e216400585170f5a2bac7298ac102a2088a039c38b0bc6001c1b585e10a2e39040398b4b00e60954548403980720fca039c00707e600e473c400b800e399428b849509160684005807301362a44541819b080214b41ed419b95062a4439a83da8137001c31d853d061e0bfc039822f01361254245806c8137001c31d83b7016200c2039c0070a9601642358a9680670ed454b400b800e002c019854b08d60162019c073000e39941f980330a5a00e2039c0071cca00cc296868c807301d41878311060e078c7074033800e002c1da8e0c8017001c24a853d006218ec24180b107e9001e005819b15d201cc1ec81a10016066c39a8505013600e4003824f04ae2d945a5803307a60ddc2d4861e84af0684005819b0e6a141404d8039000e093c2d082570c5a379438581e316aa147429942578072078c59f419b813600e4003824f03362d94019850d07a60ddc35986d5083216945cb419b8072066c0ed8b248337001c04d8039049e18b46f2870b03b6305428e8b38813700e40cd8b8d0136094e0ed8b328137066c0058253173201cc381809a84a7066c005830f060e159c12b8b3315d2369c0cd800b04ae2ccc574856704a5095e0cd8b8d03b600e20cdc19b0016001c32281a1008a14545b6873504ae0f545388abc84af068400585150e6a19145b6872316c9066e322819b16d22db404d419b801600e432281a103362e3428a8b6d0dfd09560eb8b2e833700e401980070a16388c6f2870b001600e40038645049e026c0ed8b6d166601cc381804f173214742cb85328137026c005803903422d2c5a781db0a2a1cd4590409b80160db401c86450bc206840f181d7171a2cbc57b82bb0a5e153a005c0390c8a002c5b9809b16ea2db402e409b80162d745b980070072093c24a848b0c5a37940ed870b164e39b42118b768073001c005824f04aa2d745448b7300722dd41e985a101362ad430f841c8137034c0058b731686066c5b78e0c8073002c5ae850b000e1914127804516da2bdc15d8ab5168616340ff803907aa10743598de50c821c2c04d8acd033602645bb851b0a65095632281a104aa095c1c68a950a2a2db439a8e7887b7076453f425784aa0db40038645049e178c18785e1060e06845c68b651522011428a8b6d157a1cd42818b4b07aa2cbc2958b9104be08f41dc89e284ab093c12b825487b31c0c129c2531c390e361278257877200da12ac007049e2a4454385a107a609543868c1484ab2a4428e8a9c83370764593405d83c62d0a003c00b034219145b88b7d000e2e0428a8b6d0e6a00ee5a381d91655001e0058b7116fa2e1412a81ff16c2142c127803b16563a4c03982bf170e170c28e800717061c0c5a385a30a661c2439385dd088e33a41dc81e31519001e28e85c30a160d8c29a858f0846176c38587090bf217dc3888de50e021c9c26f819d000e067c2ee83cf07b2179c12b8eac8077002c5b88b7d170a09545b0850b06c6093c0cd85210076139c1c68b830a6a108c385805d0e010e365be850b049e0e343858de51c2a2ae410e81d9168d0e3629085e30bbe14cc2c685a30b160a045a3403b96fa14840cd850b06c60db412785e30bc206843d68503170e2b8c29585c3007636dc5c142558c8a0aec5c0825517090aee2f18e0a84ab17945c4405d8b862e1a005c24f0c8a0e3412a8b7d0a3e142c5c2805d1702002c1ed8ab90aca0aec5718e6f1bca1c2c2228b470b4614ca222c38b092a122c28743db8c8a0e3412a8b7d170a01740058b810a3e093c1ed82bb07f90f6e2858e151bca1c2c1ed8b850906124457184450862) (ReplayFast.packedGroup 6 0x19c2378e2509ce38e21fac42107d7129c4c0436f80860e0a1b6cdd70b290dae08b8d2112a50c3e58481d516410aee0ef82ba860f076400381df16090aee0e88b2e85570eac01b4233972e08cc5bc8b8905470e9401b4233800e2c7424a8b9703be07540f08b5916762a846e085fb0a5e08cc2bd4263875a00da025c3f5009637d20e5c1cb11e606144a942578e62000a129c1ab041902ae00b80a10155029e00b80a70e39038600b851501c1088e0098e68812f37b404b898a8397061c0c68948822f061c0c588a880db0c5c6504017844601b40c681cb08ea005c4198117039611cc237806d04a6108c41d840d0a15094e00b81cb08e60faa0fec6dd0d95045e0e5801704a6215c0fe811684a7005c2f981cb08e6094c036422783ea0a0413141cb839601b400b82a28397005c60e8306836f1334301401f8906122c26d401785d2088c0368e45003e0a2c00b84fb09da02b46bc8e5b0ab61eb4116405d8982284a00bc2e9003e0a3400f832b044613b400b836105ca0c0c0dc8257007702b411440298c1e34a2012cacf03a607846a8401f803e088c02e401f884613ec2768563044601b41b7801f004a00ec113402589c20c3a00fc4fb09da158c15d836f00760db41b58d991b4a36246cf83a1003e0aac5288d68803f13b4014801f002e009414281cb036e2a1215dc53d0076107c2de82ba883f0a4415d436f86da0dac01d84051cb20dbc38980cd07790dbe11184ff00d90aae01d84fb09da26da111c03b0445089e14885bc80e70e941d88bec807701cc036803b096a136c03984cb00d9073e253842101ee260201dc07300da00ec029c4b31ccd00ee029807300da107c27a836d003e0dac282828d0cce39541a581cf06de145c06682ab0b820ef411380370e6200ec0eec1dd03a2077c5ed42ab80e601b41b780cd092201cc036836f019a0db41b582aa8a2f014c72a828d06060cac27680170a2d141620f84fb09da158c02982910b810dbe1b6836f1c99107e039841f00d911b60688034822f11cc036407380e6183c250811700e613042b3891d06ef304c3a74117822e103401b851900e6159c48e818b0e921ce4282846d1c8a30941bb45058a3201cc2b3891d0e9e19843a487390316045c206803700a614141518e450f020a4469482d10eba1d9405682d901b21dac05d830d08ca1e12282c117081a32aa08bc51900e6045c2b38505123a061c0c587490f6a1dec39c832d02f221bc16882e3101d146630780728a2f08a417281b880e71464029807306da0dac1de80870a2d14660298073022e21fc434840d0922014c03981650a2f062c3cc424f9a0634ac0ec8cf0822f045c02980730846093c23a85170c1e06443e6424f80a601cc08b825305d2014c03981170a32093c00f80170112124228cc60f10d1145e3078798822f093c029836f06d6045c25d8dfd07e216dc6b68da303be0114001424f86de0dac1278dfd022d093e26b824f00a6155c29e80730ace108c3e6879f0942100619282ef9a362472129c60f0c36215a127c16d022f1354713805d85d2095a029c11700a6094c02e824f05de11cc20085170a1a1ed228bc24f03061dec286c40f0a3910063e481830f21017627d84ed0a7a156c259802d00b9045e029811708020bbc20f411780a6100428c85170a1a13ec2768029002e0dac01281170aba399c25980b9057630c46478d8902de1ed43dd83750a3b11c401b451980a607f4234806c8a2f145c029450d80a6143428bc2ef08011436029840100a633dc20fc473060d0fbe1958e9484a701b40fe805384a613d427d858b09da0db41b7836b01960ae41f8805307dd094e27a84fb0b160db41b782530996107a129c25300da13d427d858b019614341a682851bce00dc722850f810e036a286c06d006e11d415144ff88ea3912129c25300da13841b6836b1b16366c1d08da289c3104c206887a84b3096404e440180da07f620081fd0547062c0c6877283fb1004014834f07f6177c27d84ff004a37ac7228167065a379c14582e503fa0a8a200c40100e611d4237803709c20ba4282850d031a2142286c4130c2e142e24f84c3031a13644fb88410dee1f6439c848d05a2201a282c18d1075138626a84e0880301cc26a840109c30ba41f5449186da0dac24889fb0742137e1d48bee89230db41b58d81033a365a1bbcd290eb901ce1b6836f09a601ca0aec4d30b161012036c06d10960ba41bb849100da212c148815c892301b43a6884a88a71cfc20cc631086d0576036884b02ba1f0c19682df10520ddc3c584f50052007c1b0813d069a1ad409287f9037e32c420c826b0fcd0dde03682e5109501b60368376888b02b406c406d80da0b9c40d44378a6216d21bbc1890f1501b61bb87c3031e1e2c03685cd086d01b61bb87c3031e1e2c036843788de2222036c3770f86063c3c582a500da0db4014801706d610bc08e8c8b190a11d443183a119250dde152806d09f613b4014801f002e009422288890b9a10dc08d841907b2158c4398377192910de22288890b9a129c18b806d09f613d42768029003e005c27f802508ce224c2108981086e186436f86dd113218d439e842305662d3443981a90a7a0ddc056828f045911160c4846f0f151066014801706661062211c36f06d612ec05783f0883302b4612811b02e9100627d84ed06de))) (q (q (ReplayFast.packedGroup 6 0x1c3e06887028e1b0c94694854917351c2e0018c2707ae34c2381c1a3034200960128acf19e2076c69547018976163a37fc61b0c2e2132358c6b116811b9e30b860f11491b7e24184851ba91b6e2be8aba8d97128460d82d08d7f0a5431346b585ca050a359c1a503420ccc11846b18c36183c42946039886180a212c4250e490a0e1418dd28d1b0fcc12d45a7868e169a32bc48d1841160e2c18142810b001c04240b5897602d20cec3ab03390c4e147831280bb184c02e464f89922f9a322c25d12e119060038b1c8073185c01c424d868a0932153c31d054d169e1378656868713141a1459f8b4e167a31dc3271371043e293810e856b001c15a416b8246193c0b58169073202ac015837f1c5d18d61a78e1e8c5b1cf434482b08bfb1ae43d082e903061d7a2fbc1430b1d0c4e0588ac2834f06940d385df069e0c4a01dc3330075173e2e785f68bdb213430b8847028630fc2c145c3852a3192182c57f0609047600a80270239093e0d1824f0b8634fc0ea8d748b8707440ef8d50860b2bb43d34193860a080a08ec11d03250ac614a82b0860f068c0d28355060d161e20780368b0713342398b0d057b005401381a7034211a415e457f830a0d5c2bd818d0f7d0c3e14a8bce860f15fc12f42398472160c3be42398b86161c408420385ca080c183834d069e0cd40a1862d061e1fb43e887cf0fc60c8414a84c90942183c0df85ed0c6a1cdc6dc8697047217fa187c62d060e0d341a785fd103e0c3c3fe45fd864a18b40a18203060e0d3431d87f10fee0a540d58ddf0bf918ee3168143037e0c3c40b860f04d618d60d18d3e8c5b050c183834d06960d3c0d087d3105a1ffc3f9882704d606ac3078d028bfb12843078e28861f068c0d0826b037e06ac67142c3835609ac681423d847a209a101c30f060e0d3c10182e903161e52101c30f060e080c174834d03161d7a101c30f0c1e130c250830706960cd400e80270c5a17f448e863505d204f4101823d83161d9a101c32103460a541018d3f05863312101c1a3034208f411c8cf1196e1a8409287430eb2080c2f746358c6a0c3a316c30f0c5a18d6174818b0ec118b63a48739060e0d2c31687d300520ba441087671af206443d2462d8e920c1c19a829517f20ba40c587588c5707b471b430f82860c1c1a6834b066a1f8c41387f7102e1734442829517f21a4418787bf0c7a1e1c09285a5837e0b12187c18305d21e1a183c5a505fe0d8215dc1a303420aec1878b4a8577068c0d0830705762c5230fc61f0fd215043ee45f98fc6185c3f445a58bf20d84194832d05d214f40a185c10b49187e2a4854310f1176e0d181a103ae078c67545a58bb616943d145db8c3e009c00a811509fa13dc27785010342176c3c387bf113203cc6e345db8c5606443e286170bb518ae0d0878f0c2e34ba30fc62b0f3517e60168dd506520cb42fc861f0f36050c174862b8fc606443ac41d998f231ec0ec8c928c3f068c00a80270342050c17481150c3e1e1c3df81ab01e631ac63481d918e1187e0d081ab049e135c001424f8346068412745f9865a0ca43d1814305d2169640b81910ec10c160d281a7065608ac64b83128327064c2fc83048b1f37cc50387be860b050c3d18187102d064e182858302860ba42c787a3102e064c401458f85d203ec6f987be8b0716943b041958b0606540c887a68b071efc0c78846860b170c0d08583060a2e7c0ea8baa8b07068c0d08c691742078463a430583a6076c63841438346005401381a108e615ec234811b0b06050c238861f0c7e163c31585c3101201dc14883048b1f15ec00a802708e611a408d863f09de160c238861f070e204442e87b700ee03cc238858e8c5703dc2fc458f89ee0074230839b0b1d17e60d181a10b9a17e45d7461f89de00541c381a303421d843be87750b9a014c3bb837517ea350c0e98d0c8b4b03ec3a9414388e615ec2348583002a009c08d81430ec21df42e681a3034216942598df90ea6338407d85f998e6074c63c45a58f1e13f427781a30342156c3bb85411aa634b40e98c0a8b07005400e858282870054239801d08e2022400e84f708e615ec2778469002a009c08d8471070e11841cd85f9028600dc03b894b0c3e16943ff881f1606204a30fc823111a2c0c44045f985be15ea2c3c0f30f6d15ee60e857b0306161a2bdc4730ede3074239857a8bef213430688528bb713f4277855d03421e8c3e285db0f36179e0d58d308bb7150c3cd45cf8c22186445245c381ea03dc3d145a580ee03dc2c7cba7174a0e845d5458b86ea20c22c3c1890f4d160e23880888af706143a9457589fa13bc2ae457390161734435454f899e0e54052454d894e1a6a2a5c25d12e2061450c425d983a289c12e818d143114d62c386048a5b129458f4523894a0dd41f1425d84ba3074513425d85d2062c4834225854e2d32070c1f504ba374c0708228843316142c1848a810b0864112831280ff021403f802a8a3b156c2ae82211be914661d284151c863aa21bec25b0376000a05ac37d016a0fc228bc421097e113a285c4b309b5005e00b8aa686a7005c1a94505802e15ca281c0170a9d13fe00b857489f7005c2a644f5802e37ba276c01718d9138600b8a2a8923005c728448b802e140a015c0170055108e2688602870b010c03383b7073638e40918384883f) (ReplayFast.packedGroup 6 0x80e10d830705be0d8c1b4836708f6080c36e85d7086a03d43b4420786ba081a12cc21b060e1d543b480fb05b21d8a103c4b307b60c1c1f3820704b10f9e4a5821a87b7086c230889710e2103c58c889486bb12d4264830708c20d8c1b4836708f61b7421a835d07b61ef423981270ea90f6e183836906c60d9c23d86dd086a086c07a80fb07b6080c2eb84730ec60b643b443db88c211cc3c1435d860e118418287bd08e603d43c1421b84360d74239877086f70da41b384c50d3d0d7e253843486bb0c1c230821b040e210a1a9c12704790d2e029887c84070da41b28202860f0c1c60e8ddd0f710ca6255823c860f11cc23481830efd0c16262823c83fb12941ef81fd086907361b1836906ce12ac0e642bd90da18f43bc41cd8a82073211ec36906ca08f210dc473060a086c1b4816d03121de41ec82f101da0cc43b184690efe0fac30882bc84b70d8c1b482d10b9a38fa10dc25b0436062412c421b88e633f418242038406086a15ec79719fa1d5212dc46908e6096c15e8305830a06243aa42bd894a0da41b382bd0db2132434f42bd896a12941b18369086a03b46da833306d20d9c26481890d3e1d6c39b86111a510aee1c183810022384a143c7330869096e0c484730efd093e1b18367049d09662398796849f0c6c25585410c321374464423d84061b8c22742398e7e1b341f14231888610d2103c4c706d20d9c2a686e3040d08ae04380d684331b9423d420786d20d94093844e84070d9c1b4869a840325f4306897e806300c401b41dd8632279a0d3c1fb0119069601181150236028c67241a3894e34620b5c5370815005600a816a80ff005403f41a1802a0862053c015014d02ae00a80aa802f005400b4195802a0d4a0c9c0150a09057600a85028287005427f413d802a2ac205cc01509f5024600a84f4805b0054276402b802a1382013c0150915008e00a802a803b23f4462826d11b1005605c82e9027a081c01180b904060cac115853d005a069c00a81a5003a009c0d0815d07b60b7c0a18193011200ec14382e5012204540df819508d608e20cac1a3034231a40ef8c748327008c05c820302ba06940d0803b004602e4101832b045614f401681a7040e0f6c14382df028604f40d181a103ba02442ed81bf1785057635a80b8828720b43078826827b02e417480230172080c195815d034600540d2801d004e068458582bb0112064c01d80cd069617f409e8143047a06fc627817f1961050e73383b9057102e605c857b040e008c10086b0817302e401181a50342050c13b82710f9e00ec2bf414381721fd40a18473004606943fa81a104d61f5401d858e8287008c0d280b9034209ac3ea803b0ede065401181a5034209ac3ea803b02860cbc15e40b98342068c0118b0b002a00740b2808908e202e2103c023049d0806183825882bb008c0d281a11d22080a098c9d9026235340e98c04826307840ea8bdc817308c46df81890f0d029619882f0804713f42778207014a008c2ae828b06b9008e0528291051e008c10384fd09de158c1f4872d1cce1ac2052c0a5052202e40ae8206814b02e4103826904b20f6c142828b0c1217e42b380a504020c54194874d0c2e0fec3fd881d105607b450d40a5840e02e412c83db09a6177c142802309ee007412d813101a6033c052830506f618d41cd430589de068c00a80270a0206841c3854f085a26841f3425b840e02e412c83db069e0d7c36f415d8d6204762be85b88173008c27780151cae399a011c0150046057408e828f0522096c1f68e67183a12c405c857f060a20f43ea87170a9230bc238858a87db047414882070e5a1ac212dc11d05220574103825b00a6033c36d86b0823b057410383ed078a014c1c28d25162e096c1ae83db090a034c0d383290e9a047430b888a87db0574103835d06be08021aec5cf04b230742c14201840e0a2c30f8201034e0f6c00f835d1ba90f6e37384fd09ee13bc280889f0c1a226212cc4fd09ee13bc28086ff158a211a0aec15d051e0a2c10384fd09ee13bc28083db0ab6173c37f84b3158a17b20aec15d14aa0fb41ed829104b10f6e27e84ef0a390966057871e82bb13f42778a5500a637d42ae82910e01029627e84f702ba029204ec09d04b2368c1d78c02870b02bc56a43058afe20da118cdbf108d081e0d181a1040e034c0124207834606840128231040e0a2c0688655060908c62b984fd09de156c10381a1034a08c419786b3051617da182c4f7003a163c1828e67010e0ae4231839a840f15cc38180d101a60f6c27e84ef040e15d41c284830abd15d627e84ef08fa157e2ae8130840f13f4277855f040d0e1627b84ef014a15d4098825b090a0e121edc4fd09de00540d08b1b006a190469586490a9e048c1c383da8c93068400184fd09de157c698870b0b4221e22b9c57301a61c0a2b9c70f01ae1c7439087230e1e0a3c0d086ed09720ae432482070e1615cc69a42078e2207546d18c33040e36ba388c1a30e21192600a801d12321922376c177002a00740138e9b02be11ac3764723851e2952390c71d02ce1c3c27b84ef078a02bc25d813107e216dc3818e1d070a101238ec71d05221c7e029858e8e3b0a441478015004602e438e857f0e2d1c760d181a1185a309c0ea8c328e2f1f543d38095106d1c466ab8d4b185a081e10383d70fb9)) (q (ReplayFast.packedGroup 6 0xf7e3078a0487bb186c3078617149d0e5e0c983971d5502de05b817c87b71ca422b40b782ce12ec05b83c500950ece2ac8551004d0dee4fd819d09be360209cc33d068e274a09ac4290b8903060608456816704e409a40a3814602ca1b4ca3505a227f21b3c40d1c3504d609a80228597130436541b18c1e185c4a040b38166008a0d7c1af03620b2a1b2caef0e950b062b681ed05821cda1b1c29516ad0426199810886bf398c35642cb85960b4a073c0e71c050d2e2538c0c860f178470340098012174a171c0090c49003e004800e85b3002437442d380121392165c0090c510af60048622856710f43924287894e17345a6425b8c42399a12cc32514e9093e35e870684731ce41538e328463185c30d8a4684330d1c68b41cd8c1e186c52440e1865a3a52042cdd3045203841508084826f3724085cdc503b903fe07b82b2801300240c381cd001203fc0c2884881ff073407f82e90f1103fe0c18008805312ec01440b59c9e1d0a014c167078a133c2a780b509320314064842b0045003604380dc801304dc12c824f001200340c580ff021600a43d8875a805303fc1ec810b0ef21284260836906ce194c014410b87b2128430784c106d20d9c0c6869f0e6e042c18a8333065a17bc3eb85491071042e30784a106ce0da4260869b0e9224742b3869f0dea136439b86c7031a0f646da817502f2120404780ad05b2042c436825b05c62032085c029081a2bcc3ed40ff898203b407f821906be042a10cc10d0595042e0c6883e81ff03b425084c106d20d9c6bc869f06be1cdc15e802901fe0ba43bf40ff88ba30943ad400d8c1e003440a825b110606340c588430c7a1e0a006c4c1001a21c4250836906ce062c34f87830e6e123401487e0801b06346bc88428013093c12c81cd05a61e240048849039a18441d988750462003407f8307143a221a07fc1cd011e02b41a58238801b0734085810d06f500260e68259049e0b4c3c4800d00120d5c31e88870992065c6bc8663050e192c10c80fe85a707340c4884905a61f940e6836306d20d9c2648d7910ea08c42a4869f0d8e0f8c04787131cb612e4076828685a707340c488490caa132461280ad1b620a1e0e6836306d20d9c44382d3050d0d7e1b48367094e1ccc1b1836906bd0d2e2a487e4849f096409b81cd0696093c1b288910c6a21221b2c36510860ba40c5878286cb18d41b2872d109d0d9631a84a106d20d9c30b84c30d3e1bd439b84d9007210443eb86551071093e0e6818d11220d9443a872d1136093c207846510c10d961b28e1e8767073421f85d906f7221c12d881886cb0bdc178434b84b20d2c43e81cd114212841b1836906ce0d9442a84c30d8a11ec36686dd06f61c4c72d84b901da10d4447437b839a2284250836306ce023c05683e30a921fba1b2c1cd031a22821aec28f08890d4e694826d18dd0d2e0e688a104b235e40c688548653032c00a43058ace032c3684259839a1f0418287a903160ba43aa4137826e0ca43d482e904b10ca609b8305839a06343e0423986c60d9c11c8c0c847b0ccc0ba4137860a096411e863d1be2287409b8231839a12841184137811e07341b1836906ce04dc43a87e5098e152434f86c707c504de047836906ce12fc0c6869f0d8e0b62053c133026e029a169c1cd05a6221c2528874860f07341b18369123205d440c83330b9a1f9416ec4331c7a1b0211ec259060a08f2169c49d093e21b211ec4c7039a0d8c1b48367047a370c48c848d0936023c34f86c705c60b640c687e505a621d216cc36306ce1f5c1698838847b131c18384a105b208f409782dd04320b7c40042dd85ba2092183c1cd060d0c1612c81cd097610fc6bc8dc3060a131c183c88704322062182c4bf05b3063441f82191009096e253825a84330d8c1b48367094e173410c4259839a09643c484a105b21da40e68789097e0da41b28305025e113a182c36906ce1a6c37142d9839a1e2416f82cb831a1dc212cc12705960962169c54907c50b2e25f84a1047909660e687c10312131c0938849065a0734178832910e908c625588748437019c7098e38840f019c67442038522379a0fec1bf0595073610381cd0406086c18383e70f9612d41698df9011e03b41a5836306d20d9c0fe4207840e0b6418384a906c60da4118825885b3086c183846101ea03ec3c182e31029096610384610436073444b847110be080c1b183650d860ecc58c85311129081e0e684c707ce081c12c81270f2d096610d81cd07ce131c103812f05ba20ba103c307095208f20e6c1cd05b20c1c254818306f61b640b6821b06c60da41828435025e0ba412c41cd80a6081c16c81cd0f6612d41a941cd840e0b64262820304360d8c1b3837b039a1b1c1ee83df0a7a152404782d30f8e1e74195828d02c2395216cc30708c20b643de84c907b612941ae43db88c2086c169808f04060d8c1b483670d8a1b341ef835d80a621c216cc4c9060e12a41b383690d8a1b34101821b08c211c41b1805310e207341ef83dd112a023c04a853d05220ba406e80d90fc20184292822c8407080c103c49b1ccd080e2308471040e217c1f3886705b21184238885f098a12d43d784730405081e1038e6686a7086c183836306d20d4a16cc4db097a086c183836306d211cc10182d906a737e4076843506f61b6216cc3530ea9) (ReplayFast.packedGroup 6 0x1bc46128931015a0ccc0ba89130676113418d88e509e224fc2648611194a0d6c47b86a5187a159c23c862089e31cb404241a7810a244c0d386110e5a24fa22fc1411989069e49488d1122609dc22f4173890205cc00b80c3034d117e2a484ab1226042e18d85ef0e861aac19d835a810b0214172874c810b1bc422f810b05020ccc0568dd3034a13c429b80cb010a141222fc8e512260c6c49e8275023e24a4637855a8217244c49e892911a2117c49f8615067a042c2ad445f9bd6234447289131252047c1a943eb899212721f4ce6717c2064a030c22901ba03641f583c90082018429287ad0046117c6fd42578356095a101c20307d115562aa85c08aef064c2df42ad81da0ab22bac2b70b8106de2bb81b68ae722c448780fb11d9157e2ae89170c3225022aec60d0c2224522adc93d1226156625584248aa3186c30b8a3a88a3150c01c8e6304a504a6283812908a1153e30b897c8a730cb435c45238c1e266228ec29505e5082613582088a0704a42eb8dcc89db173436b428d851a13b227dc27512a9139637b873917390bce19f85a4855b0c5c13b81ab0a720bcc156425184a2046a228c5d708a1094e13c825287db0fb427241218af216fa049c0cb006a036a005c0930bba1bac0074007800e002c0c5818d1219002e090832d09f6001c0c5892b00160a1417288f109ca2a944658561035609e42a18cfa8243001c09044b185be0572003c18b0016063427d8007096224543098309122d12c6005834d1c3e06c2003c4fb031a062c005850300a212c448a8541000e14562b08da8800f0a040568333000e06946e984f10a6e032c282c26115c20352281c00b069a13ec0c582851bce061c26184d5117a104433389f706d510b6216891c8a03186c48b44fb838a002a220c61b09f50c1e307861b136507161448440834b0ccc05682811ba6156c19981f5015a0faa01dc1f5007505762c082890196260a003c351066607d4056828105b600ec0428175000e012406382510349050e144835102ce0ccc0fa80ad1ba60fac183815d0286071227fc523006d13f6065808586a2059c19981f5015a0a04042822689f7183c4bf44f7807a0222101c3510405139614281f509c910b62b3842981961c6a1f6c0ad04fd0fa6065858113050e561a68c38859709e46bd420383ea30e2005c2cb0c6a002a090c18b030e22d2060c33f0241002e00582030182062c46f4203801610b2090c1bf12d90306307818b0016061c45a82cb024224ac02e87490e7200e44658c2501822492090c2cb030e22d409088cb03da0c9417282df11e2240414a899a82430a4422680ad184a120472d892501821cdc6dc891d0ace27945798e8f01b9030616882e511e1002e00580c1031623a2060c00b0316080c06086130822130409089f7118104860c5800b0596061c45582030182184c20884c1184a238417286cb11ad03060c588e68017062c10181b10406062c00589410822130c06089f711a903060c5800b0406250420884c305960484612893505ca1b2c47d400b8c1e130400583470982062c090816704060b2c27b840d006e0e5427187370cb236e42ff856707d203021cac395065a0a2c22680ad01ba10a472c8e5b00fa00fc0628e5f002e06e41f644f78406062c26084f713ee234a27bc203031613041658121184a24cc17286cb11f1002e2088541001513be190849c8407080c165829109de0cb40c582e506c2235c18184e51182119455281ab1c962372277c18b030e22aa270c18711590cd60f6826b0a920cfc277420385960a4416f82e5031604841018303066a13942328037081a138430788d5121223ec27ac1ed04d60c944b144e18522138446a890911f607b42a4832504d613be14a81ab0cf913862778d2909c21cda277c8c5037e00146a5412183160484307818b05960b7c0c388af08ca00140df8037081a352a270cdb909c22472060c4cf072a2bcc38d8e590181123e0d5870c8243061c45f40c1891e02ec09080c089db080c18182e509cb0cb4056803b1b76396a271cd2911a513862b385be89bf248c1ba8934893b183468f41378c3204da212c6190939102e2d4840a85fb178421242b587ba385a10dc3b7043509fe0fa834d04fe0bf419582b480170d1c00544dd8c3219a2165c18d0596062c48642cb859611942068036897b144c2e043db899e0f6a258c90d08222452254c60f146512963078a42893b1504606449984da234a24ac0f513fd0b2e0c682ca890b0a543a3435386360d4a165c18b059511ee19980ad051e05d406c8479818a032400b42cb80a2243446d83450986121423c891708b60b2c23d89148597014424284c3121e0b2c47689f7118e02b4147846515fa036467380dc88f3130c242849f0e5a116c48a890f0a8227dc4638333015a05d407684d90dee1b24221846512160dd423c843489170c941378dbc890b183c30b89170e5a245223dc5410015118e2b383bf080d115e2a089ca888b0c840a2443d89a218dc30141e3887a000a0ebc1e303ae354221ece471a7207546b342b5856a08a2219c4d1171d10b60c5892c885702645544429872a0ae20e1c4e70385105e6b5840b1b3e16646d2440b8b26168c6d0425182d209421f6c417045900162718987188600146ff43eb845e145411443e9892a2bcc11943e79bbe2d321f1c60f1479))))) (q (q (q (ReplayFast.packedGroup 6 0x64c0fb829b0a8229ba14dcca30a820a6c2f283fb144e27cc1808271037e1134199848d015a05d423e8a0f01da0a5415886851a1e093214dc3fb144e12ac14d8300871f30942468a67071a283a0fbc1f7056a0e3c14081f50cae0efa1c7c31b14de23243a186ab13ea0ce41c783bf830a265a1c7c48d00da28420fbc1f709560fec513830106363094199848d015a299c50781750b9a03b431685f0860306144ca429b984a0ccc24680ad14ce121450741f79946186413e831b09560b845478c9a83272a7c0c98a6f056a12ac4e4827b0215064e6f58193138e27cc0f6826d0632003c1fd854b037e1a0c14a8cac832737ac0c941b780f6008a0c9c561153e1864095417385c2003a095c29304fa35ea075c1f7079102564d7809512f50216097856119bd018609788ae801f021423080f9001e021403082df08d20b940a080eb124e249447889010b9a04bc4e740eb852216fc2b382df08d20b9423884cb183a399c14d8481080602ec0758e550aaa0c041f440eb81d619fc0c940eb918a240c475853b115d018607c800f010a0a4458c8c1d1bba24b449d88bf126a11c417282df09be15d447d81190282242407d812f18c100b60bf8cd6801f003c2308084801f03e4042800f051630fc195847105be0b9423483611cce050408c8301060611fc0758061005a032409582b882e30c8419388ac801f05c40428471006e30747338ddd0ac205cc05d80cb001e24ac46588b50b4e237a007c1b70f1a24e446988bd11ce24cc1a481ed04d60dd400741b78a82103c3068da88327233c45c892f0a7623d20b8c0f9010a05c467b828b125a250449d847105be199c01b8141121223a4207812f04e632e20b8c0f9010a11c42658c1d1cce37740b980bb019605c4495892d119622d446f847705ca0e3c191827903da159c4788a1b120105c64a58941117e1e4c49d88d5126a23a426f8279068a07b400740f9810a11840db808502e21cb448b80f9051e155448884711cce11fc14d82b91cb202ec2b381930cfe23f415085c4853704ac130c3ff0b7d04ae310820701b503e64888469121e3074458890d118e0d24238890b06ea1db473381730176032c46d81ed04d6003e29d8549012a10842638327095a2cb410780570b8e19c433a86590d3e1b741868181078210d4095812d01f20a6c007424f8baa0f3432941b7810a06dc0c28c1d116906de0428171036e0a3c61f847108d215d412786110e5a0f82127cc3f08d20984238803706ea1184127828f0aaa1cb41f08d950b7e175c0c983e905420efa130c185116d06de04281b702e1093e0c288b8836f132c23884691cce30742308481093634441e981730192093c1df8141036e0f843088261006d0a9e57c8d2884c3061413088a911720adc2a482a6836f06dc2be839587363962127c49707c2184412742618c22061426488a9117222dc2a48d2908420dd439b873f1b161a7c33b83cd13d1093e0c28353115105ce31082b919d2006403380d682e302141278c3f02e630fc1ca890d116212ac2a083270802245c2af84c905de066424e85670e82236c31982810196036406d8227090e1014130808f0152027c18080670a5e0ee40b880231c5a03b40754401872a24342a08469121e125c47e890d1cce11842388911028200dc097840f06ea335c35b8cc8872b30fc2008619063630fc255854111921cdc6dc84250c32061445f839512420f4a212c31b0c3223243a186ab187e328c1e982751c6910060c288b487c3061445f43d3830a22aa1dfc185115d093e042824f12562434465831b0a8618640c288b5096a0efc46f8619099637ac065846908c224b449289270992129c21082ef08c61aea1dfc54308d23a64492892d094e0d762b682ee849f02141278c1d02e5093e042835d0a82093c46388db183a22c404a83250956132c6f580cb08d2245c2af890f05de34a42b3873f080e1b3423883bf09fd093e042835d049e12ac2a0818511560e5630c831b099637ac0658469117e22dc26482ef0ace101c23083bf07a622e2127c08506ba093c25586190636150426482ef0ace0e5446080cb0996101c2348461077e233446783d388421aea1cac4ab084a186413d873f0c6211c401b840f086d093e30c831b0a821584127435d86ba15741ca891506a6234a1cac4ab0a8215b41ca8401118d0e562b6854109560c6c177435d834e15841ae894119fa05ca1aec4ab0a820d744638917064a07b467e88b1012a355459686790c661a8c0b88469121e11c42188037081e0f821aec5410c3214346d4424f896a11c474c8469006e137c20783d31b12023c12742a7825e337a141c2a70d4d069e0d384991229069e13a826f118d05ce48a8185117902160b980850522069c1958255127e0b7c14682e51caa199c48288bb11ee0c0c47282950d1624c4141835908b624da1acc29518be08fc300428392620b7c48288e5037e0a4422d8ad3113a050465841a7925205cc04288d105ca23dc16f89050682069c13584b111c9069e14a81ab064a152433e81eb03da0e544724173810a069c49484ab12261bc419980ad184a11340ba893101da0a0c1ac8479120a346447b827111ca05cc063835c88f3244c14181a70de202140a1827111c90a0e0d386f112260cec0568333063624a4255808508f20a0c166853d127e184464d4479834e) (q (ReplayFast.packedGroup 6 0xa24147800b0e5e01942dc82051c21002e1348083051e0a44144807900d61bcc0688b53169206ac01a8447063a0b8407c82bf01a6058c0c48845147227741a281ed0a9219f46248d2319da308c0278299052e022c05f85210015058e035828f0de6020c1488b53169206ac068803504d20a2403c82e101a616dc0b1862113ca3a6c0bb86f082c71bcc0d5871b006901ae1448291051e09a40b1806b058e04e40b6c2e1031203e209cc9af035606a2035c289027201ac62185b882c70a3c1448139037a01ac148808304d201e40b9808305220a24147826916a616e42b38189135e28e44ee831d03560d140f6896d0a9226d209cc06b051e04e40b681bb0aca058a0d4c9af059228e20b1c09d0b72058c01b416d804a04e60358291010609a4147828900f20b8407c816d16a604e40d483fd031226bc51c89dd145e0c741a281ed0a9201dc33e8c0b05522eb20b6c083051e16e409c81bb0aca058e21283bc82730a441478131027226bc2a48a38827304c41478b450a92298203ccb5300f20c6c0b64079935e0c7403c406b85120a3c2db820502722ba4708806b080904e609c828f12b616dc1488083004a0b8407c8b5302c611940e489af149a28bc0d5807717a217d45ea41c9968a07dc0d5807700062f341d58bc708b60ada0b1c08305220a3c4ad802516a604e417080f9040a072411181631c320af439589af04ae28ba0e4c08305220a3c4ad802516a604e417080f903920af44d78a2f148a06ac03b812717650af61028b4503ee0af40d580770736000c5e6801107561cac5e342bd968a07dc0d5807700062f341d28bc883ef184452c41c9852204e417080f902c714f42358162832f0be46834163832e06245fe8a44828f004c008814682730a4417584670522020c147828912b608140e4802505d616dc134847502c611bc09c82bd03ee36d418a807902db2d143088a1113ea28a40b68db280f326bc4ee8a4d1402285c1a281ed00f10af606b8177053703241ca4139888a089c0e58139053607b41e181ab00f20af40c28a168787184450041d383a607540f08bde83a7353c0e98c068107020c1dfc2910e990e3e0a486f086a702b437842e385621504169c18914710ac60c48a4a823b15045074083810637ac08e413f80e204fa08ec29305620472164c9dd03da1c32163c9a3141227441a98a00857b25744b7898f03da0a542e6891a85630ac4041c28f008a05241fd82ea80fb020c03e802285631cb42b0429f853e09f413889f2853f27741398a4a853727740c2895c844f0efc526421d87860b8a106c4c50a0507ce0dd8d8e82070a7c0818c5a835b1bcc2364197831228020cac5650de603520c9c349025e175c1648c4482bf057c6c3416f852603620b6c9f5037e28a20b5c37f07e1057e0dd895b07ed055e1ad8e35067a27d209dc4c914d903be26980cb01dd012e26780af02ce0f14014804a8217124c0ca40ef8b123a1a053c40f0a5901e614a8a1b0d3217d434982c6808b003c0228078812f0a040fa865680f301e405381f50502195c04b40a7814e28242468096814f28e419d809714be27b413a86191be20e3452d407994be28e404b833b153e26f403c8a0904f6186418d8dc30936326a03cc27b0c320c6c09b838d06b6262c52d86a7143a19cc0478252808b01142f982b500f2292c00780ef11921cdc6dc854109561324177849d0ace277406580a7044e0d4408540a780f2011452584c9001e03bc24e89dd0be60ad42a084ab05de032c46485670e7e19dc4d7856118ba05fc66f82791af6029c04a8c37041a034c607840503a63a946ab40a78956150407788c90e7e132424e82ef0ad615a439b8db90b2a26bc4ee80cb18ba05fc66f816d032e1994053810b942e141c1e940a78a82211409d80a7148a287448c822b0ba228fc5008a2f05a617340d5853106ea1442077c321064e0c94500897b091a26ba03cc045067a17cc15a800f00f203bc08581f50502195c180410b89560c6c54f89c704ee326a077c5f3056a12ac2a0827d021501e602285f3056a003c03c89f301de0c0419e8333005604240568175020203ac01180c901aa09a41c740ef86a6271a03cc4c90be60ad40778157030a01e20abc33d089a126c13e831b193d04ae064802281df17cc15a8561153e04aa03cc95d0636127202bcc6505da0cf465340458326292c2a0800f00ae293465189dd05c2285c0df827300f20ac45258ca313ba09cc1708a17037e134c0778d3b05360112077c98715d207240b58a2c808b292c65189dd04e603bc0228b0a81df328c17083cc80f3003c0c98a4d00ae292c2a08ca305c2277450b81bf08022b4c03c815f0056034c63b897b02de30aa03ccca313ba09cc0df82e714020c8414a85410d0607cc4228bdd07c202b4067821d12f6314c6a48ced017e05fc20781ad196601e40ab863918ee03bc15e442587fe035a200cca313ba0b8450b81bf149608841e6808714fa28bc1f4c40f0a62351a1e6ca1705ce280414a83cd13b90f8614a83cd879a0f4e2338a44879b06fc1a2812f058a1a54330830d0176035a158cad31a790a6e2988087145d07de067862080af29346f58a4b13ba0b8450b833f135e07b413783250a8a07dc04a8057052a0a6a0fbc1f705370b9c50041f7864a151414a80570d42023c3a18a1d1646173451f4193801e) (ReplayFast.packedGroup 6 0xf1406480c5015605ac01142338bbe134c20442278c36185c48a42258316061c45c421f8c1e24ea102c34f013507de09c840683e7185c291407b81b6036403d80aa83930b940e44039811e07b4137835f007107260e4818d05ce07020f4c18b124d079e0f6826b1bc505ce25d8385015e3042006c0b1051e00340b941e5831a061c4bc41d38a860c941ae41c983920b9c00341c989aa0b9c0d441c1831624420ddc1c1031a273417481ba83830b9c0ddc1bb0316235a025c04b02f906ee172818b031a236a0d6c53d162506a605286f08337250c13d895e8333062c47c41778c1e23ea091c12308b208ca0b9c0b10aae3824189416d84da13ea0b1c5d70a0e13a44b2415f8162155c346831282af241449f85d7126d05366bc806b0ac233ea059c1ff1af6256c697408b899204bc2eb898880eb0a5419f8b8a80d70cb4552400b9652082a004c3bf00d628040058075011619544bd84af001214f43828b1306e628fc16885cd01f6010e21d873c801301ac005808b008603440048a4b00ea0a044ee865512f6066439b8db91242293421580b30e0a0fcc09840b3843e0092021c06b0116002c0588a010012292c0a6853d078a03ac58980d70e0a12242018a3f0436010c03383b70b9a022451780b30a62336c0bf8c58829b01ac045800b0caa25ec14089dd016201d40048a4b04d2066439b873f1b7218c44908a4d09a63a1c2b385b10a621bc41158a2e81ff2c4c17e83b2811703fc065800b00d600245258a0100ea26bc0458543011e02bc0a68252811701d40358a01135e06ac005808b01ae1bcc626817f195e0f142678455080505364bd86770e7e372209cc3c5096e38146ec8df480eb01ac09c800b0caa25ec14089dd00120ad450082690de201d405d83fb142e053414a81bf148a108c2b3824d0d0a18ec22d8a3e829b0d145008a17052a06fc0a2c12f167a0c3203ac00900d60a044ee800b016228041908a4b04d2035c1158075145e14c41708a1714fa0a540df868303d219ac126859b0486314209cc00902720ad208ec321123d022e0d680d681070c8439c822480d701ac0058083134619540358056810709a4035833b01160c6c0048a0f0a86326c25380831415042e1e4812b01ad03fe004829280d70c5c0458009001609a4085833b00d60a040ab86a51b7203fc32a8227030a24844ae406d86e637d2035c06d0676022c0058269071a01aa036c26900160024045833b01fe0a4c18b81cb00da150c09b81ab071a1a9c64d898f0c8219cc24d83c501960ca4129808f02bd042e19d800b028a02c40a6808b04d20e3432a8185131e12dc5b1810a80d7047403589c2823b002c25d826901160c5c1ad86a70d0e19cc00480ff0a86047207fc38d01fd053618b808b001609a419d835b071a1a943478145050219540c2895d12de263c0df8295058a04bc5784145801204e600580ef0525047605782ad02ed03fe53382b1030a24f421f899481f312ec025408b811600240058619138e061453c408b80120ad40ff80799bd60a4a004c00914021cb4508833d051e05145a9800b04d201e429e808b1416129c64d408b8012002c500872d14222d4c147814500f214f419e8083801609a464d84af12ce10fc0c488f680f30e1402bc18512cd0026005872d00ae0a3c4d781ab00f20f2c422828913ba293404181f304d20e1437880030b1a022c170853f0a8e285c0d581bf04321d24336859503ce07941d88008811729340f68347063a19f414a808b142d020e0f6831d0b1a09a429e85b712b6082c69986770ade15c439f80f880f309a4396828f051201e4005808301170b841c286f0810709a4396828f051201e402b8a4d135e27740f6831d0356002c29e820b0ce219d417086590d12244c0418a3f0b9a03fa041c3c5122612dc22d8a45024e1bc432780af0176057a02bc72d04d20a24147831b0116055c35387390676002c1c680571386047429e8199010504761c281ca81f314f44ad85eb000617242e5811c80af1cb419d808b04d20a24147831b02ae1aa433786a70ce61a9433d800b0b1a0f2c0d5805703da082411c808f0a7a14fc2a3837d01f2066c5fc8299023b106c36a82d881f30704124851b03cd015e02b828903120b8447240578e5a0cec0458269071a0a3c07c89c9134e06244e1805711a211744e240f98e5a0cec0458269071a0a2418d81570d4e19cc352800b01f204740d5867b03da08240478489027206fc0608ab3048d04e637e8a20823b27d44eb89ef00ae116c4f840f984d20e3439682890636055c3538739001614f411c819903da2574175843f13dd022e14782690e5a0a2403c861103120b8449f408392a601ae0c4843f11a101960e98bd31a4e076c677404584721a9a005c00b01060194022828b050a268c4de899d138e2724027c32107d50116027800b010609a40228a091402284418d84ab023a2f92022c00b00ca013c0418269008a0a0454f89bd139226bc190806a808b002c022804f010609a4171804505a60c8425585ef0e6e1d0c6dc86ab02ae2774525892114990196027800b010609a43a681ff153e1584022814905d6019469881ab14122804508814500d712ac5f2406587fa1bcc64c8daf181e05340ed8cdf05aa355a027c00b01061d3415a400b80d60a24148828f04d2002c163813902da0594175400b80d6))) (q (q (ReplayFast.packedGroup 6 0x24c096816b128104b6261818b001a0d24190812d0286127448388d30336138a0a1c8c1054e2362096c2df00a102f60a688d28127043404180510316003416f8c25015a024c72d80ed017a0fd449a40bd831607c426180bd15be10441bb410d8106061c006818b00a2016445f88b5021a0b94456410d973a1cdc6dc850705be22ba041c18700a2062c006829105ca0b7c096828d00d6013404188fb037623ac46185d7021904b645f88ad01ff170c45740bf87f622ba05ec90702c624ca049c8e911b2058c47040838106170c46c82c31189020e47482c311a901460498deb001a062c0c6890d017a2454208849f038213543788093003a236c476834500a2069c463831d03da151426988c90916020c39b85670e322e3c0d688fc817b024c166800d031a07040c584d50de2024c00e88db11da0d1402888c7063a07b462087370d2e0a5456e88fc8127062c00684d5031a1bc44868917017a024c48a84110a82145400681c10316309427e80be812702f4006818b031a243424f891709aa1bc4003828901fe02ac46388ed063a152417785670b76256c0d5809281ff00340e0818b0286309405fc8fd02c6243a05ec00d0316063448b84d50de200340c5801d11da236c1a4890d093e07043b684c3064201444638c4103da152439b873f05de19646dc86970cee15c42b7859505320a5c05e8181025a11244fb869f049e0f040d78210817b07b405e80bf047e06bc3864051801a02b41998c2502ea243c07683f480630144006c1870019008e26980b1096e07dc24980c51d0e16140d080ff06160dc2006c03100460a3c006812b80563472006c0230e5a0032080c2950289003623a82e9020213040c6802305d200c4006897512e6103417389610d9611bc4bb4101831a25fa06ac28f04050036237800c81170a2c6f383030cad017604f812a807315b414a8b6b0116090433f402385d200c402e816f00560424056848d066605d46f880ed0202063401c80231482068c1054023806200ac08480ad091a37c41998175020200e40768217082200c404f8023019203541158269006e15042298b9c842f28d41fa8467146d00e601889fd140627fc20884c30a82027c01180c901aa08ac134803700720d9a105c2e10c8906b632c8345052a0c3434b8237048616ca0b7c18d00ba37b44be84c30822127c173824909ca136203dc2950c010176018865500ba06344be816f0062195403d897709861b2c209847512e505be0188655031a087203dc0b1096e2c4c0fb8df5018a01ec1bf821702dd01760188655094202c4105818d12b225f44bf805d0ada1d2439c825306420b4417781ad12ed094e0188655043b0b9c4b0420b85020de2021c4a70085031e2eb80c683a718340e94145868205120e0c007038104a62628128823f089c08f41e5862e07920f4c00703d1079e19f81e68413057c6d641fb894e13b20fbc4b703f504ce19d81328277130c09d403b850200ea0f8c4a1001d03ae0dd89d0803b0a9400e409f813e03aa0f7c60d19b901ee062807a832b0f1425b81fb018a07da0a6c1ed091d04361358d7e81fb06ac13c814c80630ba4018405b8a8210446d4403188ea00c40c684c3032a26ac055899f006e1034365846f135900c60188475006e103426189f6806302ac0c681950062016c22e89fd146a0da42e6873d0d1203c618e81ab055d00c60c681950062016e1708a14806306340ca8a37006202ac4fe831d052a016c0868bcb011e319451e845114760b344d289da80b728dc09789fd052a0d04250831d098620d451a836907ea108439b874101fa03c434e86590dc21a5c0c0851703de07c402d821c83cb0cdc1ad41b784ee0d6a0cac07f0061010e2e6804305a105be58781b701ad01fe17882fb07b2040460b80af087e0f24085807f02e504ce1a4834513c100c60c3818d015625844a4831d0062032c4ac81ed04d6258c12941038266040a018c46f006100e620c86f88063063401c84a309aa072c6f6816f0986061c0ca89590156092426a81cb063a37b40d581e50cf21b3c26c84750061079613581ed0412082c04783d701ae1bcc00141958156092426a81cb0512143c01881ab032a000a0b7c4c3030e25f420884d90df218c42a282790b6a14c4655403983ca1b6c0c384d5039606340f2897d01de256401c816e83cb06340c3897f12ee061c23381e502c6094e170896a849b09dc1c64249831a061c4b042478a8226aa11cc5670a51066e14a862a82db05b40cd40c786ca141a055c2a50986061c0c5818d01560b94173801d118e22c41aa80a5121a099455f8914815706340c582e50156029429382e7122e243c00381c102c60b6c47e40ab85ca38aa046c2e70de10206046807b018e02ac040802283f705a4213823282c704bc0b140c388ae2702050c61b094902360fd80c3078e028404641d78c3612a20e4c60f0a0101f657f81d7189635d200ec1c903760b940c584bf09aa01440d4852709420634486890f084201f400e860f0e5a245a00ec4bf0316014426a81a9094206344868527121e108403e872d122e11ec46381ed064a34a44fb85490e6e1cfc1278db90cee083c28382db003901f60c68527121e0cc411389150822099426c88c70dee02b4221817501da041421a80eb06ea005c2f480c900fa035a0b5c4bf125a099446a40c5896e) (ReplayFast.packedGroup 6 0x15040038a45142e04bc26989dd00120a7c30181bf196234f40a38159183e2c2a032c007004625ec5008a4513ba293418f82e1142e0a5462f81bf00f60d6402bc2430d0500c610c803106861a4405f4043825e196434780428047001c2398057000e01b403284731bd60cec041818512ba09d4003861906360d6c1c686a7131e1ce401185591315020e003833b0c321634041895d12a605b42a181ed03ba0a0c26e4083867604dc0e5406d800e11cc02b847300ca163415a82e1030a001c4c989970b8625ba032c00708e60c04396806480d709b44594065830a001c23989970c22264c4b385c305c225ba02dc0b10ddd01660038b4480a3001c4d1838d138501361998491014608a2025c0071402285c190829507cd009603281310bca0092021c30d00732dfc162403186420a5417a830c801b001c0064021894e173422187390a9a10e41e78286803b150c123400d8356269a005c74d000f06340c3800d0016008400e803100d6001c01c8085015500c60c5801d006212c402c4031809622fc1908007007200742508031044a010c4548543060a0bba021c667003900c602588bf05be02da00ec18b003a22ac0418007007205c401880590522057c4548209058500c60038039009622fc26083470942284c2b681d30e920bbc08b853d01620a2c195822f05be07ac35f88ae804300c4005c00b0316001c01c82f105f60bdc0218c39000e003401c8655009a029447683d901da0bc417f82fb062a0bdc25d80af017a010c25089150a860bbc2b380cb01f20f146fa80d704ce016c710837f0041010e005800d003a024c003800d00721954062805107b203b425d80af02ce010c0c580a08087001c01c806d0085031600680bd0942062c46d88c703a6245205ec04b0316245a006c007001902de003818b01fd02864888123121d005609181690622031400a404b8096261400384d5001a06a401c404b831a001c006804b130a024e0c588ec812312ec0be81670162177c26983c50122388405b404b80962614018c0070061012e0c6809308b61cb404984d1000e00e400682a5009612ec0578167070a02446fa83f91bb2182a025c093000e00e425d85df0095024e0038039015e024c26980230e5a0652049c007007200344c283d901da062c02dc00700b60fd448840919bea039c119406b83161382005c0071af200e2003c06b012602440038d7901f9001e005806b05d2001a048c06b00160ba40038d790126135c172815f012208240c8800302ee06ac05e400b8016024c03582e90316087a049c06b0c6a002c04980a10316185c49c40a1963201aa049c2e900d701ac005823108ce024a035c72d00d6119c005872d0399018617886f080170284030800b0c2e016207ec18703e5028617480a0817f091416740a180c2002c0c681870a9d018603082e5014102f630788d48143018400581870123135c17480910316183c45f409185220b7c174834f1d2a095418a82cd15ca024410481e28123062c45a88ad115e22a419a88aa80eb15cc015849480c31cb40058187088100ae07980f712ed002e048802b001635e4049400b812200ac005818b0361002e01580910126018400e834f1bce372c13486170016066425c83211bf203b40c588d311ce0b7c0f681ab00ea241a005c4a1003a185c0cc800b031624aa005c3210316234c473893303da15240d585cd0015024e0c58226812300ac04882e907b9024603f82e905ce11bc23a861b0056154424f80610126024421083fb09a602fc1ba80bd014202b4199810902ea0e0c07684350db2180c1ba8421093e12fc30b811d0d3e277c12e83d1037e30a205fc617146102f62a880910842127c1ba80bc8143185c4d8406b83160722015c72d031600ac0e4829105be0a34030801d00d62b4c26b81e28057186c03f847505ce11bc050802b051e3472050c2e90e5a0f8c0eb80a106ea10841ef84a1060e02f62e682dc80c337ac03040938c2e280a048c6171481018629c81c507b901460c58039001a01440308d7905ca1382042c0b104fd020e00e84e080c300e400684d503520634476405180a20b7c15280390412057c6bc8447001a045c0a081ab195e061c0304051807200c417882fb07b203b41528447001a0fd402d8111020e0144104800d0072195402682f105f602bc0d580c9006a042a02dc18d121d014605783c9012101360c688c680730034003818b00b607a402689390a82014401c834f044a0b9447a8dcb00d615842f388ce80b7014402d8539009a016c0068187031622d402c854100a20a1433385610596045a02dc18700a200e41a7800d000e062c00e804d00b623c447c88ad0a820b7c6e58141010a23aa02dc04d00a200e41a7818b001a020c02d88df06420b7c6e58de71202232c13481ed12c5016e028800d00720134041834f0316372c6f3856104d2016c05e88e68107061c0c58059115622d42088541173a0c8439b873f0c6206b405f404d80722c64028403980a2130c0068007031600e40f482251276013449c854101060a1417283ed11ea03f44674083803a238c27788f4809b0a44146804d05ca01ac46788e3058623d201cc051021a14e4041800d031607c4261801d007223c447d88f9037610441bb89208073020c006818b00a2024c46f892d12560c8401c82df1201024e041818b001a)) (q (ReplayFast.packedGroup 6 0xc840a281ed04da258a04bc5cd012e03c40a780e7018e0a940048341012e0c8414a821f0202246c15a81eb06aa14d454940f18b9a129c190814f01ce0a541528d79043e08641f340c7818e053c07382e905ce06540518009066e0c6c0bf82b506120d540d0812b012e051410f80f10b9a11bc07c40f1852a246c07881eb00861a120bfc14f01ce0b9c0518295018e162405f410185ce028c1748195029e039c04b814504ee09d46e281e4817f053c07380bf08ce068414c8b66818f015c0a780e70212031c1738009052e0ba41138a80818f159c2698109029e039c303834f032a0c6c17380a3044e286c0f680938462051202bc05708ce068202bc2e9032a0c6c0498227029e310c4c38a99021206f407382e70146002414a810100ae05fa049c46703420a64063814f05d20b9c29a8195001203f40498647028a06d410f82771939031e0de814f01ce02fc23381a105320a5c0634299829e04bc07341b78e861aac0db42759a520b4413a843f01f10a5e17482b482d309940b440fd832a03f4011818302d1053e0a782df03120652149c18902d1053e17081688207053c5d6408182060202147c163042205ac1b68dc8850f35bc2c88d70836706cc2b2804101b90a060c18122833f12cc1e2819e84ff0044149425d82a2053c63340759762052c5e0402b80ea00ac4b040f3814603cc12e4221861e07c2109c203048a06ea0fec553072e02e20cec0f5030d06062a1860d058217ba04ec09d018105ce1cc83da80b301640a3409d8bea07f2039c5550aed011619c81ed008a344a02ec4c91bb5016e109817280230a1c265846108e2016c0088025040e136a012c03703020dec0ce807280230a3c143805b04fe11c423080111cce014c103800f038600dc03b809d004a17945ff8bf307563012012cbf5180e0eac600401185022ba4143805d08e2118414b839b0022032403381b901ae0884012405d80ba0a1c24b847108c20a3c14084e71cbe399c14d862080b70174143849708e211a423084cb051e0a0414c8e5f0a26016c15d8e5909b50a66238846900a60e0214bc2db00b90a2e5d28ba907562eaa143c27f0516002400b86f080bb09fc14582870de20a1c004801795fa0cbc0568175020a017400b4287850e09fc1338296840f034415c82070c410a5e145828104fe0a1c61f8ad3052e0a3c007847105320aa40c189588553003c0df803707d2060c4be429f806e103c050c18301410a1e0298655050d0a660c1896a813f062404f429784fe099c13f800f0516066461f809e802f005c06b409f830625d200bc32f013e11340ba801700ce0ae2143c27f05161bc2141c2e7014509fe23980d483030dec0c083ad073e2fea0c0cbf1074e360a099c133030109960c4818305ca25f460e819481ff099473380fe84cb099400780ff096a060c4c6427584ca099e0c4800e84cb11cc07f425d814603dc4c8425984fa09e40a341438286051c13a820a828709bc13d81068253050c0948473115104a60a1846104ba255c0c4894904b225544a88265129e108416f89470c1a04a2132c469028509760c4894904b218d412e895084b3050c6ee825884bb050c266895503122524285846905ca25344a78751128909664a7825d04b222a40a184711cce132c240846112a2049c132864f01760a44203840301b615e404142658cba18bc10682df128d0976239814284b32c644ab4257814609640c3425586463644107425385ca002a127c2e50011030e06185430a92298a124c5431299091e4aa8549131905fe62a817f197d09160f9830f01d5090601f803d1cb508fe2fa8dcc81270d540fa8655015a0ccc0498a928257008c17540d585d20354118828f0256119c17380648467041c0df81d681ab0354118c46704560b9c17482e1025601940118ca303ae069c0bb80c5056a170a117c40b082e16742d78daa84570b9c00440ab826e184409840a3815625a40c180a282af0c0c5ad8084800f001c0ab4229800e2efa113c007053d00260038008801f001c0074095800e0252112c0070a31087e0038c3a843b001c44e4219800e2a7a10bc0071445084600388d08417001c4ce4203800e23920fbc00714c907ce00389d683e3001c4b741e9800e27e20eec007143d075e0038a1683a7001c51441cd800e296a0e5c007126107260038a208383001c51f41bb800e27ba0d8c00714d106be00389c4835b001c4c941a7800e29120d0c00714d5066e00389128333001c51c4195800e292a0c8c007134506360038a088317001c47b4187800e282a0bec007141905de0038a0082e3001c508416f800e24da0b6c007120905ae003893e82d3001c49e4163800e22ea0b0c007134d053600389bc828f001c4d74145800e271a0a1c00712a504de003897a8263001c4cb412d800e262a091c00712cd0476003898e822f001c20a4111800e27b2086c00712b9042e00389f08213001c4f94107800e277207fc00714bd03f6003899481f3001c53340e7800e289a062c007149902fe0038a6e817b001c4fa40b7800e2722051c0a311f102ae0038c1d141d028e0038473141d02860c4897c812707d45fb8dd2804f17842f18026810b0bdc0b0408380ce0e6a036c4b514ad0196003802314022774032806d135e0b8427a8a1680db001c004806d147202c40b280dc80db001c170872d1496) (ReplayFast.packedGroup 6 0x17e6fa84931c76037202ac0f902d500d60d58000800725dc07d89748003018c2388063000233d41dc8cf91616036c00180990c8616fc02b400180aa33cc001838b004a019401a8001019a3062000ccf907aa017c04c86430001017e67c841d0d5e38c428f806319c6017c0b4406588ca018a02ac06500c60eec5e283b519ea015467c851f000611946808cff1a0614242d5817f0e1238c40bc844b193a3ad4585406588ea018e67c806300ca33cc00182a3022633d420f8bc480cb018c67c815902ca2f12031ccf900c62f14089800280c733e400182ab054633cc7008cf480330044103801880a30144148800908d211cc60e8053001e018c13280f280c7018c004805108e2118460e80531cce081c148846908e60a1403283811296397a032c00f00de099408c406385220144004846908c230740298473001e399c23882071cb20aec13280788033009429583ff0736006406b40518012014c0318051001211c46ee8c1d1cce1184239820705ca003c08c82df0282183403a406392960022028c29100221584061800908e2399c2308473040e003c01b80771809013619281ab01ee173462381fa807f00fc071806302aa013408a40458b0e07ba004c00905b606a402281ed046a093c0468051001200441348325034206640eb85491a521cdc39f867b0cee079c0608093041e02ec2b38331011e18840bd40458352093c046806500a209a40228289020e0cec08884a71a1501160288065049e004404682190ac2011425381a9064a17bc39f86310e6e1b846dc81d7033209fc02b82690456003c09281af006e06f4002842d018906f60a08cde835f16d42d885870ace032c2148405034e0e2c21084c7089d01161278011011a0194028842f008906a6008824f011a00240a381a185ce099a0a9c7490dc617fc11c844e814b150c1b5408d849e023405280088127041c04989ea81eb0c9c192812880cb0024173824f01ea0192046c08d0011019603281ca81eb002429386f080cb06240e0405180a20194308822b0379019600482e70012045c14881a9022e0a241488107002206bc11981a1001209a4115814703321524253806b03da075c062819b00ca069c07a8331024a02743288671041e023c0ba80ed08ca01dc0a940f5828e02ac04980f504a9068608b8291001206840e0852705ce0e3c0cd409d8cf61a3c04e41a1822e0a4400486110362149c17381a1015506fe30881bd831205aa0d7c2db001106860c7816a812b0c0c17b8094833b085c0d7817d09ea042a0cacd631a8a074468a41919a8235740e88d0882ff0e742994179873a0e4a0b4c39d072100de298803682b30ebc01b414f875200da0a2c3a7006d04be1d1803682570e8401b4113876200da000c3a5000101d612e8074816b2c6400540b3899e07f202dc11300b5008e1ab8022814f0a94059400588c20012051c17703ae07041b18136808b01ac02b833b016a04aa002cdeb008a03540024091894e12bc08e400581460114002863504ce024437840a3808a001431a81770e5a015c08b80d50336116c0e085cd05a21cf439f86dd0d9a060c09b8091033215040538465006d01463968116808b119c0028635025e10cc56d856700ae045c113806b008a041c0a38177068a150c4d4845b05a20702022cadb0146045c19d863500d60d6c353873900ae0014022819108b6095a022c005008a116c028412f800a18d417540058e5a001208fc27704e2082a002c2e708c218d4002811f06620184133412b80ae156408b82190696073208fc63508c20232002ce1f08c218d408b82db06aa09fc1138233000a34fa08bc02f00ad04061178417050e105c2cb85a11aed03c613080248037018c74e40138026006c044402b81e609f40154079823203cc037c0f1006d012e1198cb0805f012c2c6802f028a0404173811f0c3201bc47f812b024a01e408b85ab197101e6017858d056a004403c406f805e163415a8309087a08cc13f806e8097040401782eb0096186423381a680df34ec2d58d38809704040a2814f0c3200bc09581c1025e00bc25381770b9a163401782eb00120ad42cf8d731982012c0ea815900de07845ec414f820200bc23782ea828b163401782b5044e09f413c8ca3028d04ae017861903ad045e0a0821d1975042606a86f08203163401783fb056903f62c68205001500be2c682528003045c11286d3000200ba015c149005502e625e8388804f154c05c8027181101de03b8036804b0ef401240fb86ea00da022c543008903e6029800e81e30a2c0788c7f07623202078c3af075a3232073c0c702c6062c07d81ca818f08a40ce8122817f060c4bc406f80de2cdc30288ee814706241708202812f09cc5bd4095986a0212049c0950331022e0f881bf021901ae18d8325028d003600681e880cb08346f08ac880af015c03282a50015015e0ca805705250196051816900af031c04582970846015c173806b0016019202bc0c705ce0024045829700d6015c0e3835501fa097c17d86b88117053c07382e701460a540458deb017d022e0848093029e039c19f82e701460a545fc86a71a260ba40ca406b8506031c02b814f01ce0a9414a83210012022c07c863d184a05e421f8a1d032a051417b82fb0432023c19b825f00d60422045c097011603c204bc097021208c40ca814f01ce)))) (q (q (ReplayFast.packedGroup 6 0x134150804b0006024c02880ad012a0b5c01f823c80a300d40068108809b00343968016809700340254035801a00d4025c72d05b6005a01ac72d001a005c170800d038a01d40018035009600040c4806c8097000c0254035801a07140018107028e05dc01a804b92b61702006cb19000616fc174804b000e00341468058801b159c02582df05ca071462182e90282087400185c112b637a40ce800d00a2064c2eb867f1986024411d8cb480970b7c02582e500b5012e17282e9001e013429b804b0ac60164289846500fa0094120806480fb000c1cc83ff01b60904044406588ca39cc04480c902e5012e174800f051a00bc0e28c430006116c0638119009607642e6828080b735e417481c5000608240af80590406062c01a821080b3060c017404d80061702025c01705d2060c0e5403d831200a60cd808b034d009e0018378802f01f4378802902ba2b4c00b809700fa000c01e8027043a05040df804a804f059c0148003009a0e1425d808d09e6009a026c03d08b601f4007801700b20134014815d15a6025c0358003031203141198107033204946588d39013a1524735867113d60f5405c8d36807b00a40ae8ad3002e025c03e8003013234fc175823300ca099a014c01700fa000c08b803d00322d6404c86f10052016c175401780fa1bc403e801705d5009e1e284cf004d0266001821d08bd01ce0018072812f057403a407d82ca025c08b80d5000601f400c8e9317d635b46b28475028901f604b8117000601f204bc16501aa000c0ae807515a62c2c06a800305ce06ca049cc1f0b8100f608b8019007902460f9829501d5023e08880fb0375022e0e081cf02ed01b60c581ab0421014605b81ab02e101360eb861103a5011600180dc805b16ec08080568033096402b4009832226fc0ca4003801230740488003003201440c480be803b2eac1518ba680331184004401199aa098c6654003814e002460e80910306000c02880110e5a25fa008c05100060244049809f03060a244ac8345002204a404b8079024e131c13485f3003202ec099865b0cbe197439c86810c5e34a411f824a8033111c00484710996136c1038093012e035c12d82150031000e04880930116000c004847108d2004402680930ac200740488127098e111c0a4805104ca0624016806d0e2a043c08280cf008a161c51a8a3d1356108425383490c1a0c945568152808b36245ff8cd7025e04fc6cc402d809a014404881890306024c132800908e211a400e8127098e0044134809f00f225fc10080f51192011421083490e722564065815280070024238846900220134049856101220144069836f0e2a00b413281890306027c00185871b1100b6049808e803b0024266850b0132111c04881490012125c0a08097024e01440088561014e00742388183005a000c35e8ccc814f0624048409999fa0022026c009183a00440288091012e062404c812912c201344bb40998306024204bc4690011024600480530121024e029800881230024239800e811f004400e818500f500b6028801100121584045808101a2034c383809f00a202840478587005a315a047c4710011022e0c4801c80f7091c0948545049100760288011003a01ec4d84081810205440a58bbc8103040c631407b8a86152407f4079830606244bb4043822e010c02b4075823e041c135814680cb0e1402d80b30bc200a2021c2190ac2050c6bd403985c217cc02a802f031e060c0cd402f805e04a406a8038807b158410c8d7a807300e4378402f807a07c401782db024500be0178057007a07c456e82a5008601e40864043807202ac09b8131067a0c640db80390de202ac004803d03e20b44694811d010204b2017c039026e09ec01780090a86029a01ec039026e06240b182e7007a048c021845b0239010e01c8137007a00140558337049900f601c81370312058c01c813705ce008a01cc051007a2c6401e805700720fbc094403985ca048c16f81f1052a00e4086833f012d00f616f81f1007a0a54047403d85d20b94091813105be07c401c810d067e058c03a83210116147434886950c4e198432780bb048608dc03d8ad301b603640d68cb1007a1194738403985be07c41a6824f0122019439b87430cb21a3c1728123052a0d0435081eb008604c4174816300ea00e4327404381220b7c0f882e502460a54032874306821a840f58737049e0d34002804303590246190808f85ca048a032c0650cce04a2032c4b100ae045c2a188c90bde04b404882e505be07c409182e900ca058a046c0b30b8101e6091800903fe06cc01a407784de060203ac12503e1019602b86f10012060c03280fd0261019608b8b95002a06b2019c11700660a0403281830239019608b8183044100ce073816d0396068c0c5403189f203940fc4007801e03e40b780070062045c2ab8b19052216b42de816b0406159c16f82e502da01ec0c54031800e03e40b7800f00ca0b7c0b685070e9e198418680bb00a200ca003c2df006203e403285f3001e35e40288211043a0504003828f00ae12c4101826b198900c607c803105ca062a018c0f90422045c258820303da01941a485f302de003c6bc816306460b7c0b6821d000e0a54018406383ea0d4414e825080ab0154031806580aa003c3a282f7069e0182031c00f09663a6201ac26b0069) (q (ReplayFast.packedGroup 5 0x5c4092803e802f001c00081490de219541338017000e00040a4800d00ae1bc432a8005004603140bb8199009e041a00bc007000205243788333015a05d4226848302ce30940028017007601240314021800206240118007000205240068117030600bc0b38333015a30941788175005203b416f8033005a0084122834d006300c40d2403380460004006811702fa085c18781f68043001409d80230002003408b8057005a10840198921166a1d240f4802103b900ce00280230002003408b81cf02e100b600280230002003408b81b1030e2e540e440058046001c0008149001a045c01682df007200141998061184a00f2016c00700060fbc000814905d6008e16d82e5001a008c1138017000a00040a4800d022e0fec04c402783060002011c2e5006a001a005c14b191d001e0008149001a015c003853d04320e1405240078002002c00380af00b1001e013800680330b7c019400b800e00b400c834d001a000c04d800a803300342b08019022e015c0018199018a01ac2558d7b004636ba016c007001a000c2c480ef0ac200b2003c037001a015c0a180010292000c00340378002016401b800d000635e410c856105be010c02580e10179012e0068117022234a439b8659000207cc09284ab064a052402b800305de0a9c3278567021602ec38d845b011e084c0878d5f0b323632021c003001a35e42b08219006e045c02b826f1af500de000814904160dac0008019028e0b7c0b081251af205340068057006e02dc01fc3eb00ba0bb43a5869305e500de17280b4800f1bc40038042803306240004007815e12ec001800d022e35d402b83851bea35b46ec85971af90006006811700ae000c01f800103360064003821104f635f46ba85971ad9001e000800f0caa001a00cc001001e001c32a8567000200fc0cd831b000e003c057800d022e015c108854300aa0bbc253813903950006003807f01aa00fc0068057000608642b080191ade00dc04382e717d207840ed80011a7a0b840da403f800e35e4174800e800f001c170800705be1bc2011c59905dd001e01f802300aa001c2f980168047003408b82e905ce008c23780a2807f001400b82e9005e01540b6804b007e0842025c4af064e003c006811700ae150c03b82ef060a080a01fc4af064e01540068005002e045c02b803f0a7a0bbc2b3856d07ca080a01fc00f0162001400b832b000602141b0403585b6328c00b400d8006003401a803f00960d4c06e404b81aa00d201fc035007e01ca01ec03d001d00fe02682a1026a00d406a81c509e6367402682a10096000c01f80a90446065c0ab82d6807f00d40e284f31b3a) (ReplayFast.packedGroup 4 0xf44df82ab1ac501360ef8008804733a42df40218042008a005c00f0232002c040804d18c603cc66c85af000632f2026c00f029632440258c83000a0aaa025c3bb06dd002e0058cd68033019c00c404980920a8c1558c7c809332244df8c80803b00745d44037800600dc6b34043829e0a8c5d4403f830601ea01ecd5b1aba0a8c6ac40338066323201dc2a3199500e65dc8bb505562eea01bcd610256356a01ac079006a027c07d8c7f0296332201ac29f013d00ce643812b18fd00060cf800080633074000402f8c7e0002016c469000100a62308000804f132c000402389b60002010c4b50001007e23980008033000400680191bee007c0668ce90e75007e00084b31bea033437d4019800212cc00184cb00321bec06680df0566017a00cc0010996019c10d813d0565005e007801580a60002006c01f0001001e6648cd102563352002c471000300340038023002e0cac002834d05be00040b380ad1af200c472d400180b20002002c023002e001400380010292003408b818305be00bc6128212800b005c0118001029200340028d790032008400681170029001600b8005000e0004006811700ae009c01782df184a00a4190802d07d6074c18781b0805b0004006811703ba0c3c0e64029802e001400682df0002008c02b81e9031a))) (q (q (ReplayFast.packedGroup 3 0x3a6a003c00700420074663401b80362eda013c03d19a6044c6684021855626fc669401d8076001a00dcbbb05462ee2006c01d001a32240a28c8c801b00740218113190d0006004864d005a0114023838709d603a410a800301b60034034861d0001002601680030012009422a8e1900e217ec01384e70036007c730822300de23fc16f81b90042048400b802b1615006e004802508aa00e2004c15b0006006c22a803700262bd4738804100122adc0f1400985aa013400482ab05463412019c049006500e600f8140802300e400881590226332201ec145029e335201bc003007a00da027c00301b6036403384f6807b) (ReplayFast.packedGroup 2 0x4c0018241023600ba001c0090232001c00c8002800f001c0a580328007000c01180670106013c0e18525019a08b401f800a801f0014014801f004a000c06d80150062032407883ff0002003c1cd81c30022040405082df0041008e00180670045000600280008037009c00d4021824e0494512401d96a2)) (q (ReplayFast.packedGroup 1 0x4006814b0035001e001802d002a012a001c01f002e00c40008003001e0014014801f005a00740038023003200d2001c00f000a00a400f802d05ca) (ReplayFast.packedGroup 0 0x1f002e000c0028029005a001c00a82bb0d7a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24260 : (runProg 6 (evenMask 217) (s24260,get4 s24260 0) p24260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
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
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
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
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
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
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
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
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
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
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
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
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s24260 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4423,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1107,Z5603,Z1107,Z1107⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z6860 u104 104) u122 122),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R Z3237 u61 61)⟩,⟨⟨(R u72 Z178 72),Z4650,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u72 Z1230 72),Z5982,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u109 Z2315 109),(R Z7251 u116 116),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3540⟩,⟨⟨Z486,Z4993,Z486,Z486⟩,⟨(R u93 Z1489 93),(R Z6286 u123 123),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2519 113),(R Z7510 u123 123),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3767⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z5150,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1759,(R Z6612 u104 104),Z1759,Z1759⟩,⟨(R u103 Z2823 103),(R Z7733 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4478,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1137,Z5688,Z1137,Z1137⟩,⟨(R u45 Z2084 45),(R Z6953 u116 116),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3319⟩,⟨⟨(R u72 Z277 72),Z4707,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1293 93),(R Z6028 u128 128),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7311,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3596⟩,⟨⟨Z512,Z5017,Z512,Z512⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6404,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2579 49),(R (R Z7545 u104 104) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3843⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5436,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1821,Z6751,Z1821,Z1821⟩,⟨Z2852,(R (R Z7804 u104 104) u116 116),Z2852,Z2852⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4528,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1160,Z5734,Z1160,Z1160⟩,⟨(R u108 Z2177 108),Z7085,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3375⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4952,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1375,Z6084,Z1375,Z1375⟩,⟨(R u45 Z2385 45),(R Z7340 u122 122),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3651⟩,⟨⟨(R Z561 u79 79),Z5053,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6458,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u62 Z2748 62),(R Z7591 u116 116),(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3878⟩,⟨⟨(R u20 Z943 20),Z5480,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u45 Z1880 45),(R Z6778 u128 128),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R (R (R Z2892 u104 104) u116 116) u128 128),Z4171⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4571,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1197,Z5810,Z1197,Z1197⟩,⟨(R u124 (R u108 Z2274 108) 124),Z7178,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3465⟩,⟨⟨(R u1 Z408 1),Z4972,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 (R u92 Z1449 92) 124),(R Z6202 u104 104),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u49 Z2502 49),(R (R Z7395 u122 122) u123 123),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3716⟩,⟨⟨(R u108 Z606 108),Z5116,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6540 u104 104),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2784 u126 126),(R Z7652 u104 104),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z4070⟩,⟨⟨(R u20 Z1005 20),Z5541,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1947,(R Z6817 u128 128),Z1947,Z1947⟩,(R u109 (R u93 Z3150 93) 109),Z4347⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4430,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1116,Z5620,Z1116,Z1116⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z6873 u116 116) u128 128),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z191 u84 84),Z4656,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u72 Z1237 72),Z5996,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u109 Z2319 109),(R Z7259 u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3566⟩,⟨⟨Z496,Z5001,Z496,Z496⟩,⟨(R u93 Z1493 93),Z6356,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2524 49),(R Z7525 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3793⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z5158,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨Z1763,(R (R Z6628 u104 104) u128 128),Z1763,Z1763⟩,⟨(R u103 Z2833 103),(R Z7743 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z4103⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4496,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1142,Z5701,Z1142,Z1142⟩,⟨(R u109 Z2121 109),Z6961,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3325⟩,⟨⟨(R u72 Z285 72),Z4906,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1317,Z6050,Z1317,Z1317⟩,⟨(R u45 Z2336 45),Z7316,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3617⟩,⟨⟨Z522,Z5024,Z522,Z522⟩,⟨(R u93 Z1527 93),(R Z6418 u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2591 49),(R (R Z7555 u116 116) u123 123),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3854⟩,⟨⟨Z883,Z5454,Z883,Z883⟩,⟨Z1828,(R Z6756 u104 104),Z1828,Z1828⟩,⟨Z2856,(R (R Z7811 u104 104) u128 128),Z2856,Z2856⟩,Z4147⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4535,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1170,Z5742,Z1170,Z1170⟩,⟨Z2205,Z7090,Z2205,Z2205⟩,Z3390⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4956,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R Z1383 u28 28),Z6130,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z7354 u104 104),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3672⟩,⟨⟨Z565,Z5091,Z565,Z565⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z6470 u116 116),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u62 Z2754 62),(R Z7607 u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3882⟩,⟨⟨(R Z984 u84 84),Z5502,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6797,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u62 Z2953 62),Z4176⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4588,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1201,Z5846,Z1201,Z1201⟩,⟨(R u124 (R u108 Z2280 108) 124),Z7202,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3506⟩,⟨⟨(R u65 Z447 65),Z4978,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 (R u92 Z1458 92) 124),Z6214,(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u113 Z2507 113),(R Z7493 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3733⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5123,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6552,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2789,(R Z7662 u104 104),Z2789,Z2789⟩,Z4075⟩,⟨⟨(R (R u20 Z1014 20) u28 28),Z5547,(R (R u20 Z1014 20) u28 28),(R (R u20 Z1014 20) u28 28)⟩,⟨Z1967,Z6824,Z1967,Z1967⟩,(R u62 (R Z3179 u61 61) 62),Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4442,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1120,Z5646,Z1120,Z1120⟩,⟨Z2044,Z6887,Z2044,Z2044⟩,(R u62 Z3268 62)⟩,⟨⟨Z255,Z4675,Z255,Z255⟩,⟨(R u72 Z1247 72),(R Z6008 u116 116),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u109 Z2323 109),(R Z7278 u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3574⟩,⟨⟨Z503,Z5006,Z503,Z503⟩,⟨(R u93 Z1498 93),(R Z6370 u104 104),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2548,(R Z7530 u128 128),Z2548,Z2548⟩,Z3811⟩,⟨⟨(R u16 Z790 16),Z5174,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1788 u39 39),(R Z6660 u116 116),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2843,(R Z7761 u123 123),Z2843,Z2843⟩,Z4108⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4514,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1146,Z5713,Z1146,Z1146⟩,⟨Z2156,(R Z7011 u104 104),Z2156,Z2156⟩,Z3335⟩,⟨⟨(R u72 Z289 72),Z4910,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1330 u28 28),Z6062,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2356 109),Z7320,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3633⟩,⟨⟨Z536,Z5037,Z536,Z536⟩,⟨(R u93 Z1532 93),Z6430,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u20 Z2647 20),(R Z7560 u128 128),(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3861⟩,⟨⟨Z901,Z5460,Z901,Z901⟩,⟨Z1837,(R Z6763 u128 128),Z1837,Z1837⟩,⟨Z2862,(R Z7844 u123 123),Z2862,Z2862⟩,Z4152⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4540,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1179,Z5756,Z1179,Z1179⟩,⟨(R Z2212 u44 44),(R Z7099 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3432⟩,⟨⟨(R u72 Z385 72),Z4961,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u92 Z1388 92),(R Z6140 u104 104),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2420 109),(R Z7362 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3689⟩,⟨⟨(R u16 Z576 16),Z5096,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1590 93),(R Z6482 u122 122),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2770,(R (R Z7622 u116 116) u128 128),Z2770,Z2770⟩,Z3886⟩,⟨⟨(R u20 Z990 20),Z5516,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1934,Z6802,Z1934,Z1934⟩,Z3011,Z4318⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4599,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1206 20),Z5954,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z7209 u116 116),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,Z3527⟩,⟨⟨Z469,Z4982,Z469,Z469⟩,⟨(R u29 Z1473 29),Z6242,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2511 113),(R Z7500 u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3739⟩,⟨⟨(R Z696 u13 13),Z5134,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6572 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2805,(R Z7674 u116 116),Z2805,Z2805⟩,Z4079⟩,⟨⟨(R u29 Z1051 29),Z5572,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1972 u104 104),(R Z6842 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u62 (R Z3183 u61 61) 62),Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4451,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1128,Z5659,Z1128,Z1128⟩,⟨(R (R Z2053 u8 8) u39 39),Z6947,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R u62 Z3279 62)⟩,⟨⟨(R Z269 u8 8),Z4694,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u29 Z1261 29),(R Z6018 u122 122),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2328 109),(R Z7286 u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3591⟩,⟨⟨Z508,Z5012,Z508,Z508⟩,⟨(R u29 Z1502 29),Z6386,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2575,(R Z7541 u104 104),Z2575,Z2575⟩,Z3827⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5189,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1809 103),Z6676,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2847,(R Z7771 u104 104),Z2847,Z2847⟩,Z4120⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4519,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1152,Z5720,Z1152,Z1152⟩,⟨Z2161,Z7039,Z2161,Z2161⟩,Z3352⟩,⟨⟨Z298,Z4915,Z298,Z298⟩,⟨(R u92 Z1345 92),(R Z6072 u104 104),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u109 Z2362 109),(R Z7335 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3644⟩,⟨⟨Z547,Z5043,Z547,Z547⟩,⟨(R u29 Z1555 29),(R Z6444 u123 123),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2713 113),(R Z7570 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3874⟩,⟨⟨(R Z933 u84 84),Z5472,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u108 Z1853 108),(R Z6771 u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R (R (R Z2887 u104 104) u116 116) u128 128),Z4163⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4554,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1192,Z5782,Z1192,Z1192⟩,⟨(R u108 Z2270 108),(R (R Z7160 u116 116) u122 122),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3460⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z4967,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u92 Z1440 92),Z6178,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R Z2456 u44 44),(R Z7383 u116 116),(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3707⟩,⟨⟨(R u92 Z599 92),Z5104,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u16 Z1626 16),(R Z6492 u128 128),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2779,Z7643,Z2779,Z2779⟩,Z4062⟩,⟨⟨(R u20 Z996 20),Z5532,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1941,Z6806,Z1941,Z1941⟩,(R Z3020 u60 60),Z4328⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4606,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u20 Z1214 20),Z5962,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u45 Z2306 45),(R Z7224 u122 122),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3533⟩,⟨⟨Z477,Z4987,Z477,Z477⟩,⟨(R u93 Z1485 93),Z6258,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2515 113),(R Z7506 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3761⟩,⟨⟨(R Z720 u80 80),Z5142,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1736,(R Z6600 u128 128),Z1736,Z1736⟩,⟨(R u103 Z2819 103),(R Z7680 u123 123),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z4087⟩,⟨⟨(R u93 Z1077 93),Z5593,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1976 u104 104),(R Z6848 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3229,Z4404⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4426,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1108,Z5604,Z1108,Z1108⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z6862 u104 104) u128 128),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u72 Z180 72),Z4651,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1231,Z5984,Z1231,Z1231⟩,⟨(R u109 Z2316 109),Z7252,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3559⟩,⟨⟨Z489,Z4995,Z489,Z489⟩,⟨(R u93 Z1490 93),Z6350,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2521 113),(R Z7511 u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3769⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z5152,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨Z1760,(R Z6616 u104 104),Z1760,Z1760⟩,⟨(R u103 Z2827 103),(R Z7735 u116 116),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4486,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1138,Z5693,Z1138,Z1138⟩,⟨(R u109 Z2110 109),Z6954,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3320⟩,⟨⟨Z281,Z4708,Z281,Z281⟩,⟨Z1304,Z6032,Z1304,Z1304⟩,⟨(R u45 Z2333 45),(R Z7312 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3613⟩,⟨⟨(R u15 Z517 15),Z5020,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u29 Z1508 29),Z6410,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2586 49),(R Z7552 u116 116),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3845⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5438,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1822,Z6752,Z1822,Z1822⟩,⟨Z2853,(R (R (R Z7807 u104 104) u116 116) u128 128),Z2853,Z2853⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4531,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1164,Z5737,Z1164,Z1164⟩,⟨Z2180,Z7086,Z2180,Z2180⟩,Z3382⟩,⟨⟨(R u72 Z329 72),Z4953,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1380,Z6086,Z1380,Z1380⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z7341 u123 123),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,Z3653⟩,⟨⟨Z562,Z5088,Z562,Z562⟩,⟨(R u29 Z1566 29),Z6460,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u62 Z2749 62),(R Z7594 u122 122),(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z3879⟩,⟨⟨Z962,Z5489,Z962,Z962⟩,⟨(R Z1894 u39 39),Z6793,(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u49 Z2895 49),Z4172⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4572,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1198,Z5813,Z1198,Z1198⟩,⟨(R u108 Z2275 108),Z7183,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3470⟩,⟨⟨(R u65 Z434 65),Z4973,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1451 92),(R Z6204 u104 104),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u49 Z2503 49),Z7489,(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3718⟩,⟨⟨(R u108 (R u92 Z607 92) 108),Z5117,(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6546 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2785 u126 126),(R Z7654 u116 116),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z4071⟩,⟨⟨(R u20 Z1008 20),Z5542,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1949,Z6819,Z1949,Z1949⟩,(R u109 (R u93 Z3151 93) 109),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4434,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1117,Z5633,Z1117,Z1117⟩,⟨(R u103 Z2029 103),(R Z6875 u122 122),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R Z3263 u123 123)⟩,⟨⟨(R u1 Z195 1),Z4658,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u72 Z1241 72),(R Z5998 u104 104),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u109 Z2320 109),(R Z7262 u122 122),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3569⟩,⟨⟨Z497,Z5002,Z497,Z497⟩,⟨(R u93 Z1494 93),Z6362,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2525 49),Z7527,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3794⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z5160,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨Z1765,(R Z6654 u116 116),Z1765,Z1765⟩,⟨Z2835,(R (R Z7747 u104 104) u128 128),Z2835,Z2835⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4498,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1143,Z5708,Z1143,Z1143⟩,⟨(R u109 Z2122 109),Z6966,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3326⟩,⟨⟨(R u72 Z286 72),Z4907,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1327,Z6052,Z1327,Z1327⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7317 u122 122),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3619⟩,⟨⟨(R u15 Z525 15),Z5025,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u93 Z1528 93),(R Z6420 u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2613 113),(R (R Z7556 u116 116) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3855⟩,⟨⟨(R u20 Z894 20),Z5455,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1830,(R Z6758 u116 116),Z1830,Z1830⟩,⟨Z2857,(R Z7833 u116 116),Z2857,Z2857⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4536,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1172,Z5743,Z1172,Z1172⟩,⟨Z2209,(R Z7093 u123 123),Z2209,Z2209⟩,Z3413⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4957,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R Z1384 u28 28),Z6132,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7356 u116 116),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3674⟩,⟨⟨(R u16 Z566 16),Z5092,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1580 93),(R Z6472 u116 116),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2757,(R (R Z7611 u104 104) u128 128),Z2757,Z2757⟩,Z3883⟩,⟨⟨(R Z985 u84 84),Z5505,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1924,(R Z6798 u104 104),Z1924,Z1924⟩,(R u62 Z2964 62),Z4187⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4594,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1202 20),Z5853,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z7203,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3508⟩,⟨⟨Z455,Z4979,Z455,Z455⟩,⟨(R u92 (R Z1460 u84 84) 92),Z6216,(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R u113 Z2508 113),(R Z7495 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3735⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5127,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6554,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2792,(R Z7663 u104 104),Z2792,Z2792⟩,Z4076⟩,⟨⟨Z1042,Z5550,Z1042,Z1042⟩,⟨Z1968,(R Z6828 u128 128),Z1968,Z1968⟩,(R u62 (R Z3180 u61 61) 62),Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1121,Z5653,Z1121,Z1121⟩,⟨Z2047,Z6903,Z2047,Z2047⟩,Z3272⟩,⟨⟨Z266,Z4676,Z266,Z266⟩,⟨(R Z1249 u84 84),Z6010,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u109 Z2324 109),(R (R Z7280 u116 116) u122 122),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3575⟩,⟨⟨Z504,Z5007,Z504,Z504⟩,⟨(R u93 Z1499 93),(R Z6378 u116 116),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2554 113),(R Z7531 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3813⟩,⟨⟨(R u16 Z793 16),Z5178,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1789,(R (R Z6664 u116 116) u122 122),Z1789,Z1789⟩,⟨Z2844,(R (R Z7766 u122 122) u123 123),Z2844,Z2844⟩,Z4117⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4516,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1147,Z5716,Z1147,Z1147⟩,⟨(R Z2157 u44 44),(R (R Z7026 u116 116) u128 128),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3337⟩,⟨⟨Z290,Z4911,Z290,Z290⟩,⟨(R Z1333 u28 28),Z6066,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2357 109),Z7327,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3635⟩,⟨⟨Z541,Z5038,Z541,Z541⟩,⟨(R u93 Z1534 93),Z6432,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2649 u60 60),(R Z7563 u128 128),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3866⟩,⟨⟨(R Z930 u84 84),Z5463,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1839 u44 44),Z6765,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2864,(R (R Z7846 u122 122) u123 123),Z2864,Z2864⟩,Z4155⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4550,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1180,Z5757,Z1180,Z1180⟩,⟨(R u108 Z2219 108),Z7102,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3437⟩,⟨⟨(R u72 Z391 72),Z4962,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u92 Z1391 92),(R Z6146 u116 116),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7364 u116 116),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3690⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z5097,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u93 Z1592 93),(R Z6486 u123 123),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2772,(R Z7624 u122 122),Z2772,Z2772⟩,Z4050⟩,⟨⟨(R u20 Z992 20),Z5521,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1936,(R Z6803 u122 122),Z1936,Z1936⟩,Z3012,Z4322⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4602,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1208 20),Z5956,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z7212 u122 122),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,Z3528⟩,⟨⟨Z471,Z4984,Z471,Z471⟩,⟨(R u29 Z1477 29),Z6246,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2512 113),Z7502,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3756⟩,⟨⟨Z715,Z5138,Z715,Z715⟩,⟨Z1712,(R Z6580 u116 116),Z1712,Z1712⟩,⟨(R u103 Z2816 103),(R (R Z7675 u116 116) u122 122),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z4080⟩,⟨⟨(R u29 Z1056 29),Z5577,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1973 u104 104),Z6843,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3211,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4452,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1132,Z5666,Z1132,Z1132⟩,⟨(R (R Z2054 u8 8) u39 39),Z6949,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,(R u62 Z3280 62)⟩,⟨⟨(R Z270 u8 8),Z4695,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1278,(R Z6020 u122 122),Z1278,Z1278⟩,⟨Z2329,Z7307,Z2329,Z2329⟩,Z3593⟩,⟨⟨Z509,Z5014,Z509,Z509⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6398 u128 128),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2576 49),(R Z7542 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3829⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5421,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1815,(R Z6682 u123 123),Z1815,Z1815⟩,⟨Z2848,(R (R Z7775 u104 104) u128 128),Z2848,Z2848⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4520,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1154,Z5721,Z1154,Z1154⟩,⟨(R Z2162 u44 44),Z7054,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3359⟩,⟨⟨Z300,Z4916,Z300,Z300⟩,⟨(R u92 Z1347 92),(R Z6078 u116 116),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 Z2364 109),(R Z7337 u116 116),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3645⟩,⟨⟨Z548,Z5046,Z548,Z548⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z6448 u128 128),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2720 113),(R Z7572 u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3875⟩,⟨⟨Z934,Z5474,Z934,Z934⟩,⟨(R u108 Z1859 108),(R Z6773 u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R Z2889 u104 104) u116 116),Z4164⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4556,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1193,Z5797,Z1193,Z1193⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z7165 u123 123),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3462⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),Z4968,(R (R (R u72 Z404 72) u80 80) u104 104),(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨(R u124 (R u92 Z1443 92) 124),Z6182,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R Z7385 u116 116) u122 122),(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩,Z3708⟩,⟨⟨(R u108 Z600 108),Z5105,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1628 u28 28),Z6534,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R Z2781 u126 126),(R Z7644 u104 104),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z4063⟩,⟨⟨(R u20 Z999 20),Z5533,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1943,(R Z6812 u116 116),Z1943,Z1943⟩,(R Z3021 u60 60),Z4331⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4608,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1216,Z5974,Z1216,Z1216⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z7235 u122 122),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3536⟩,⟨⟨Z478,Z4990,Z478,Z478⟩,⟨(R u93 Z1486 93),(R Z6264 u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2516 113),Z7507,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3762⟩,⟨⟨(R Z721 u80 80),Z5143,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1749,(R (R Z6606 u104 104) u116 116),Z1749,Z1749⟩,⟨Z2820,(R Z7681 u128 128),Z2820,Z2820⟩,Z4088⟩,⟨⟨(R u93 Z1082 93),Z5598,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2016 103),(R Z6850 u116 116),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R Z3233 u61 61),Z4406⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4427,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1111,Z5607,Z1111,Z1111⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6869 u116 116),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z182,Z4654,Z182,Z182⟩,⟨(R u72 Z1235 72),Z5990,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u109 Z2317 109),(R Z7254 u122 122),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3563⟩,⟨⟨Z491,Z4997,Z491,Z491⟩,⟨(R u93 Z1491 93),Z6352,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2522,Z7522,Z2522,Z2522⟩,Z3773⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z5153,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨Z1761,(R (R Z6620 u104 104) u122 122),Z1761,Z1761⟩,⟨(R u103 Z2830 103),(R Z7738 u122 122),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4487,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1139,Z5694,Z1139,Z1139⟩,⟨(R u109 Z2115 109),(R Z6956 u122 122),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3321⟩,⟨⟨Z282,Z4718,Z282,Z282⟩,⟨Z1307,Z6038,Z1307,Z1307⟩,⟨(R u45 Z2334 45),(R Z7314 u116 116),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3614⟩,⟨⟨(R u15 Z518 15),Z5022,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6412,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2587 49),(R Z7553 u116 116),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3848⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5444,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1824,Z6754,Z1824,Z1824⟩,⟨Z2854,(R Z7808 u104 104),Z2854,Z2854⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4533,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,Z5738,Z1167,Z1167⟩,⟨(R Z2187 u122 122),(R Z7087 u104 104),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3384⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4954,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R Z1381 u28 28),Z6106,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2394 45),(R Z7342 u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3665⟩,⟨⟨(R Z563 u79 79),Z5089,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z6462 u104 104),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2750,(R Z7599 u116 116),Z2750,Z2750⟩,Z3880⟩,⟨⟨Z980,Z5494,Z980,Z980⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6794,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R (R Z2942 u122 122) u123 123),Z4174⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4576,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1199,Z5838,Z1199,Z1199⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z7185 u122 122),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3473⟩,⟨⟨(R u65 Z440 65),Z4974,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 (R u92 Z1452 92) 124),(R Z6210 u116 116),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u49 Z2505 49),Z7491,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3719⟩,⟨⟨(R u108 (R u92 Z611 92) 108),Z5120,(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6548 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2786 u126 126),(R Z7659 u128 128),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z4072⟩,⟨⟨(R (R u20 Z1010 20) u28 28),Z5545,(R (R u20 Z1010 20) u28 28),(R (R u20 Z1010 20) u28 28)⟩,⟨Z1950,Z6820,Z1950,Z1950⟩,(R u62 Z3169 62),Z4351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4435,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1118,Z5638,Z1118,Z1118⟩,⟨Z2041,(R Z6876 u123 123),Z2041,Z2041⟩,(R u62 Z3266 62)⟩,⟨⟨Z244,Z4670,Z244,Z244⟩,⟨Z1242,(R Z6000 u104 104),Z1242,Z1242⟩,⟨(R u109 Z2321 109),(R (R Z7266 u104 104) u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3570⟩,⟨⟨Z498,Z5003,Z498,Z498⟩,⟨(R u93 Z1496 93),Z6366,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2528 49),(R Z7528 u122 122),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3795⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z5161,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R Z1786 u39 39),(R Z6656 u116 116),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2840,(R Z7754 u116 116),Z2840,Z2840⟩,Z4105⟩⟩,⟨⟨⟨Z35,Z4510,Z35,Z35⟩,⟨Z1144,Z5710,Z1144,Z1144⟩,⟨Z2133,(R Z6970 u128 128),Z2133,Z2133⟩,Z3327⟩,⟨⟨(R u72 Z287 72),Z4908,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1328 u28 28),Z6054,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2338 45),(R Z7318 u123 123),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3620⟩,⟨⟨(R u15 Z530 15),Z5028,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u93 Z1529 93),(R Z6426 u116 116),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2614 113),(R Z7558 u122 122),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3856⟩,⟨⟨(R u20 Z897 20),Z5457,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1831,Z6759,Z1831,Z1831⟩,⟨Z2858,(R (R Z7835 u116 116) u123 123),Z2858,Z2858⟩,Z4150⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4538,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1173,Z5746,Z1173,Z1173⟩,⟨(R Z2210 u44 44),(R Z7094 u128 128),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3427⟩,⟨⟨(R u72 Z380 72),Z4959,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1385 u28 28),Z6136,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2411 109),Z7357,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3675⟩,⟨⟨Z567,Z5093,Z567,Z567⟩,⟨(R u93 Z1581 93),Z6474,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2763,(R Z7618 u116 116),Z2763,Z2763⟩,Z3884⟩,⟨⟨(R Z986 u84 84),Z5510,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1928,(R Z6800 u116 116),Z1928,Z1928⟩,(R u62 Z2965 62),Z4188⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4595,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1203,Z5856,Z1203,Z1203⟩,⟨(R u108 Z2283 108),Z7205,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3509⟩,⟨⟨Z459,Z4980,Z459,Z459⟩,⟨(R u29 Z1469 29),Z6218,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2509 113),Z7496,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3737⟩,⟨⟨Z671,Z5128,Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6560 u122 122),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2796,(R (R Z7666 u104 104) u128 128),Z2796,Z2796⟩,Z4077⟩,⟨⟨(R u29 Z1044 29),Z5554,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1970,Z6839,Z1970,Z1970⟩,(R u62 (R Z3181 u61 61) 62),Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4447,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1122,Z5654,Z1122,Z1122⟩,⟨(R Z2051 u39 39),Z6918,(R Z2051 u39 39),(R Z2051 u39 39)⟩,Z3273⟩,⟨⟨Z267,Z4679,Z267,Z267⟩,⟨(R u29 Z1255 29),Z6012,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2325 109),(R Z7284 u122 122),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3578⟩,⟨⟨Z506,Z5008,Z506,Z506⟩,⟨Z1500,(R Z6380 u116 116),Z1500,Z1500⟩,⟨(R u113 Z2555 113),(R Z7533 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3823⟩,⟨⟨(R u16 Z796 16),Z5183,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u103 Z1796 103),(R (R Z6670 u116 116) u128 128),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2845,(R (R Z7768 u123 123) u128 128),Z2845,Z2845⟩,Z4118⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4517,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1148,Z5718,Z1148,Z1148⟩,⟨(R Z2158 u44 44),(R Z7029 u123 123),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3339⟩,⟨⟨Z291,Z4912,Z291,Z291⟩,⟨(R u92 Z1335 92),Z6068,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2359 109),(R Z7330 u123 123),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3639⟩,⟨⟨Z542,Z5041,Z542,Z542⟩,⟨Z1553,Z6434,Z1553,Z1553⟩,⟨(R u49 Z2682 49),(R (R Z7565 u122 122) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3868⟩,⟨⟨(R Z931 u84 84),Z5467,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u108 Z1846 108),Z6769,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2866,Z4156⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4551,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1181,Z5769,Z1181,Z1181⟩,⟨(R u108 Z2224 108),Z7114,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3456⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4965,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u92 Z1394 92),Z6150,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2435,(R (R Z7371 u104 104) u116 116),Z2435,Z2435⟩,Z3691⟩,⟨⟨Z593,Z5098,Z593,Z593⟩,⟨(R u93 Z1594 93),(R Z6488 u123 123),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2773,(R Z7625 u123 123),Z2773,Z2773⟩,Z4051⟩,⟨⟨(R u20 Z993 20),Z5522,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1937,(R Z6804 u123 123),Z1937,Z1937⟩,Z3017,Z4326⟩⟩,⟨⟨⟨Z141,Z4603,Z141,Z141⟩,⟨Z1210,Z5958,Z1210,Z1210⟩,⟨(R u124 (R u108 Z2288 108) 124),(R Z7221 u116 116),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,Z3530⟩,⟨⟨Z472,Z4985,Z472,Z472⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6254,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2513 113),Z7503,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3758⟩,⟨⟨(R Z718 u80 80),Z5139,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1723,Z6584,Z1723,Z1723⟩,⟨Z2817,(R (R Z7677 u116 116) u128 128),Z2817,Z2817⟩,Z4082⟩,⟨⟨(R u93 Z1070 93),Z5580,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1974 u104 104),(R Z6845 u122 122),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3216,Z4378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4454,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1133,Z5667,Z1133,Z1133⟩,⟨(R (R Z2055 u8 8) u39 39),Z6950,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z3317⟩,⟨⟨(R u72 Z275 72),Z4696,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1281 93),(R Z6024 u123 123),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2330 45),Z7308,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3594⟩,⟨⟨Z510,Z5015,Z510,Z510⟩,⟨(R u29 Z1505 29),(R Z6400 u128 128),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2577 49),(R (R Z7543 u104 104) u122 122),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5426,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1818,(R Z6684 u123 123),Z1818,Z1818⟩,⟨Z2850,(R Z7789 u123 123),Z2850,Z2850⟩,Z4131⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4526,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1155,Z5724,Z1155,Z1155⟩,⟨(R u108 Z2164 108),Z7082,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3372⟩,⟨⟨(R u15 Z314 15),Z4917,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1358 u122 122),(R Z6080 u116 116),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨Z2382,Z7338,Z2382,Z2382⟩,Z3647⟩,⟨⟨(R Z559 u79 79),Z5047,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1557 29),Z6454,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2734,Z7573,Z2734,Z2734⟩,Z3876⟩,⟨⟨Z936,Z5476,Z936,Z936⟩,⟨(R (R Z1867 u104 104) u116 116),Z6774,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R (R Z2890 u104 104) u128 128),Z4167⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4562,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1195,Z5801,Z1195,Z1195⟩,⟨(R u108 Z2272 108),(R Z7166 u128 128),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3463⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),Z4969,(R (R (R u72 Z405 72) u80 80) u104 104),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨(R u92 Z1445 92),Z6186,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u49 Z2490 49),(R Z7390 u123 123),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3710⟩,⟨⟨(R u108 (R u92 Z601 92) 108),Z5110,(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,⟨(R u92 Z1637 92),Z6536,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R Z2782 u126 126),(R Z7646 u116 116),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z4064⟩,⟨⟨(R u20 Z1001 20),Z5537,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1945,Z6813,Z1945,Z1945⟩,(R Z3023 u60 60),Z4334⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4619,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u20 Z1219 20),Z5978,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u109 Z2313 109),Z7248,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3538⟩,⟨⟨Z479,Z4991,Z479,Z479⟩,⟨(R u93 Z1487 93),(R Z6270 u116 116),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2517 113),Z7508,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3763⟩,⟨⟨Z722,Z5144,Z722,Z722⟩,⟨Z1751,(R (R Z6608 u104 104) u116 116),Z1751,Z1751⟩,⟨(R u103 Z2821 103),(R Z7684 u128 128),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z4094⟩,⟨⟨Z1091,Z5599,Z1091,Z1091⟩,⟨(R u103 Z2021 103),(R (R Z6857 u104 104) u116 116),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z3234 u61 61),Z4418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4428,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1114,Z5612,Z1114,Z1114⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z6871 u116 116) u122 122),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u72 Z185 72),Z4655,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1236,Z5992,Z1236,Z1236⟩,⟨(R u109 Z2318 109),(R Z7257 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3564⟩,⟨⟨Z492,Z4998,Z492,Z492⟩,⟨(R u93 Z1492 93),Z6354,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2523 49),(R Z7523 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3780⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z5156,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨Z1762,(R (R Z6624 u104 104) u123 123),Z1762,Z1762⟩,⟨Z2831,(R (R Z7742 u104 104) u116 116),Z2831,Z2831⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4494,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1140,Z5698,Z1140,Z1140⟩,⟨(R u109 Z2116 109),(R Z6958 u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3323⟩,⟨⟨(R u72 Z284 72),Z4720,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1316,Z6046,Z1316,Z1316⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7315,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3615⟩,⟨⟨(R u15 Z519 15),Z5023,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6416,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2589 49),(R (R Z7554 u116 116) u122 122),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3850⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5449,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1825,Z6755,Z1825,Z1825⟩,⟨Z2855,(R (R Z7810 u104 104) u123 123),Z2855,Z2855⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4534,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1169,Z5739,Z1169,Z1169⟩,⟨Z2189,(R Z7089 u116 116),Z2189,Z2189⟩,Z3385⟩,⟨⟨(R u72 Z332 72),Z4955,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1382 u28 28),Z6120,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z7353,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3671⟩,⟨⟨(R Z564 u79 79),Z5090,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1568 29),(R Z6464 u104 104),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u62 Z2752 62),(R (R Z7606 u104 104) u116 116),(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z3881⟩,⟨⟨(R Z983 u84 84),Z5499,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u109 Z1906 109),Z6796,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u62 Z2952 62),Z4175⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4587,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,Z5843,Z1200,Z1200⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z7187 u128 128),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3501⟩,⟨⟨(R u65 Z441 65),Z4975,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z6212 u116 116),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u113 Z2506 113),Z7492,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3722⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5122,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6550,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2787,(R (R Z7661 u104 104) u116 116),Z2787,Z2787⟩,Z4074⟩,⟨⟨(R (R u20 Z1011 20) u28 28),Z5546,(R (R u20 Z1011 20) u28 28),(R (R u20 Z1011 20) u28 28)⟩,⟨Z1957,(R Z6823 u116 116),Z1957,Z1957⟩,(R u62 Z3176 62),Z4352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4436,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1119,Z5643,Z1119,Z1119⟩,⟨Z2042,(R Z6877 u128 128),Z2042,Z2042⟩,(R u62 Z3267 62)⟩,⟨⟨Z247,Z4671,Z247,Z247⟩,⟨(R u72 Z1243 72),(R Z6006 u116 116),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u109 Z2322 109),(R Z7267 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3572⟩,⟨⟨Z502,Z5005,Z502,Z502⟩,⟨(R u93 Z1497 93),Z6368,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2530 49),(R Z7529 u123 123),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3799⟩,⟨⟨(R u16 Z789 16),Z5173,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1787 u39 39),(R Z6658 u116 116),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2841,(R (R Z7758 u116 116) u128 128),Z2841,Z2841⟩,Z4106⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4511,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1145,Z5712,Z1145,Z1145⟩,⟨Z2136,Z6996,Z2136,Z2136⟩,Z3333⟩,⟨⟨(R u72 Z288 72),Z4909,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1329 u28 28),Z6056,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7319 u128 128),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3632⟩,⟨⟨(R u15 Z531 15),Z5036,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1531 93),(R Z6428 u116 116),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2617 113),(R Z7559 u123 123),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3857⟩,⟨⟨Z900,Z5459,Z900,Z900⟩,⟨Z1834,(R Z6761 u122 122),Z1834,Z1834⟩,⟨Z2859,(R (R Z7836 u116 116) u128 128),Z2859,Z2859⟩,Z4151⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4539,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1175,Z5749,Z1175,Z1175⟩,⟨(R Z2211 u44 44),Z7095,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3430⟩,⟨⟨(R u72 Z382 72),Z4960,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1386,(R Z6138 u104 104),Z1386,Z1386⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7359 u122 122),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3677⟩,⟨⟨(R u16 Z570 16),Z5095,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1583 93),Z6476,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2764,(R (R Z7620 u116 116) u122 122),Z2764,Z2764⟩,Z3885⟩,⟨⟨Z988,Z5511,Z988,Z988⟩,⟨Z1930,Z6801,Z1930,Z1930⟩,(R Z2970 u60 60),Z4314⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4596,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1205,Z5865,Z1205,Z1205⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z7207 u104 104),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3512⟩,⟨⟨Z465,Z4981,Z465,Z465⟩,⟨(R u29 Z1470 29),Z6238,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2510 113),(R Z7498 u122 122),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3738⟩,⟨⟨(R u16 Z682 16),Z5133,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6564 u123 123),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2802,(R Z7673 u116 116),Z2802,Z2802⟩,Z4078⟩,⟨⟨(R u29 Z1050 29),Z5567,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1971 u104 104),(R Z6840 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u62 (R Z3182 u61 61) 62),Z4367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4450,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1125,Z5658,Z1125,Z1125⟩,⟨(R (R Z2052 u8 8) u39 39),Z6946,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u62 Z3278 62)⟩,⟨⟨(R Z268 u8 8),Z4691,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u29 Z1260 29),Z6016,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2326 109),(R Z7285 u123 123),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3589⟩,⟨⟨Z507,Z5011,Z507,Z507⟩,⟨(R u29 Z1501 29),Z6382,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2558 113),(R (R Z7540 u104 104) u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3826⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5186,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u103 Z1808 103),(R (R Z6672 u116 116) u128 128),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2846,(R (R Z7770 u104 104) u116 116),Z2846,Z2846⟩,Z4119⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4518,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1151,Z5719,Z1151,Z1151⟩,⟨(R Z2159 u44 44),(R Z7030 u128 128),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3351⟩,⟨⟨Z293,Z4914,Z293,Z293⟩,⟨(R u92 Z1344 92),(R Z6070 u104 104),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2360 109),(R Z7331 u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3642⟩,⟨⟨Z546,Z5042,Z546,Z546⟩,⟨(R u29 Z1554 29),(R Z6438 u122 122),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2708 113),Z7568,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3873⟩,⟨⟨(R Z932 u84 84),Z5468,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1848,Z6770,Z1848,Z1848⟩,Z2870,Z4162⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4552,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1187,Z5779,Z1187,Z1187⟩,⟨(R Z2241 u123 123),(R Z7147 u104 104),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3458⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z4966,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R Z1412 u123 123),Z6152,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u16 Z2455 16),(R Z7372 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3696⟩,⟨⟨(R u92 Z594 92),Z5101,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1606,(R Z6490 u128 128),Z1606,Z1606⟩,⟨Z2776,(R Z7626 u128 128),Z2776,Z2776⟩,Z4052⟩,⟨⟨(R u20 Z995 20),Z5527,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1940,(R Z6805 u128 128),Z1940,Z1940⟩,Z3018,Z4327⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4604,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1212 20),Z5960,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u45 Z2299 45),Z7222,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3531⟩,⟨⟨Z475,Z4986,Z475,Z475⟩,⟨(R u93 Z1484 93),Z6256,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2514 113),(R Z7504 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3759⟩,⟨⟨(R Z719 u80 80),Z5141,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1735,Z6588,Z1735,Z1735⟩,⟨Z2818,Z7678,Z2818,Z2818⟩,Z4086⟩,⟨⟨(R u93 Z1076 93),Z5588,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1975,(R Z6847 u128 128),Z1975,Z1975⟩,Z3228,Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4466,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1134,Z5675,Z1134,Z1134⟩,⟨(R Z2056 u8 8),(R Z6951 u104 104),(R Z2056 u8 8),(R Z2056 u8 8)⟩,Z3318⟩,⟨⟨(R u72 Z276 72),Z4706,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1292 93),(R Z6026 u128 128),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2331 45),Z7310,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3595⟩,⟨⟨Z511,Z5016,Z511,Z511⟩,⟨(R u29 Z1506 29),Z6402,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2578 49),(R (R Z7544 u104 104) u123 123),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3842⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5432,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1819,Z6750,Z1819,Z1819⟩,⟨Z2851,(R (R Z7803 u104 104) u116 116),Z2851,Z2851⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4527,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1158,Z5733,Z1158,Z1158⟩,⟨Z2171,Z7083,Z2171,Z2171⟩,Z3373⟩,⟨⟨(R u15 Z317 15),Z4920,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1360,Z6082,Z1360,Z1360⟩,⟨(R u45 Z2383 45),Z7339,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3649⟩,⟨⟨(R Z560 u79 79),Z5050,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1564 29),Z6456,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u62 Z2743 62),(R Z7577 u128 128),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3877⟩,⟨⟨(R u20 Z941 20),Z5477,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1871,(R Z6777 u123 123),Z1871,Z1871⟩,(R (R (R Z2891 u104 104) u116 116) u128 128),Z4170⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4567,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1196,Z5807,Z1196,Z1196⟩,⟨(R u108 Z2273 108),Z7174,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3464⟩,⟨⟨Z406,Z4970,Z406,Z406⟩,⟨(R u124 (R u92 Z1446 92) 124),Z6198,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u49 Z2500 49),(R Z7391 u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3715⟩,⟨⟨(R u92 Z605 92),Z5111,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1643 92),(R Z6538 u104 104),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2783,Z7647,Z2783,Z2783⟩,Z4066⟩,⟨⟨(R u20 Z1002 20),Z5538,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1946,(R Z6815 u122 122),Z1946,Z1946⟩,(R u109 (R u93 Z3147 93) 109),Z4336⟩⟩,⟨⟨⟨Z176,Z4620,Z176,Z176⟩,⟨Z1229,Z5980,Z1229,Z1229⟩,⟨(R u109 Z2314 109),(R Z7249 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3539⟩,⟨⟨Z480,Z4992,Z480,Z480⟩,⟨(R u93 Z1488 93),Z6278,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2518 113),(R Z7509 u122 122),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3765⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z5147,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1756,(R Z6610 u104 104),Z1756,Z1756⟩,⟨Z2822,(R (R Z7687 u123 123) u128 128),Z2822,Z2822⟩,Z4095⟩,⟨⟨Z1095,Z5601,Z1095,Z1095⟩,⟨(R u103 Z2022 103),(R Z6858 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z3235 u61 61),Z4422⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24260 ok24260)
