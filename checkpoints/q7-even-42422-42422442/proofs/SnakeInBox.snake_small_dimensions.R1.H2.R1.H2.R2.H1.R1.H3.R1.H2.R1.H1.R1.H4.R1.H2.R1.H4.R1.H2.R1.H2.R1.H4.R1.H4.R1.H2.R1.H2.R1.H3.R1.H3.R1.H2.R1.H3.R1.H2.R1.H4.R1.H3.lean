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
private def s25644 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440973) (lf 57349) (lf 57349)) (node (lf 26941055131685) (lf 1080950779503951888) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399365) (lf 7527172407557188288576) (lf 14027399365) (lf 14027399365)) (node (lf 16712081609) (lf 9076689875064563744782) (lf 16712081609) (lf 16712081609))) (node (node (lf 9740205138888510980100) (lf 116553870237712) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953460909) (lf 8855220868584682405918) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192777) (lf 8855446073854818779212) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194321) (lf 8781587017975575740452) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161436819) (lf 1080971124630487086) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 8265042159511796252716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 712777) (lf 1130533261996294212) (lf 712777) (lf 712777)) (lf 8121147509)) (node (node (lf 122606218043535) (lf 1117002669690388552) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575599) (lf 9150593962542034059310) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 8781587002582412951560) (lf 843877) (lf 843877)) (lf 3408145))) (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 900819985864507408) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 963875879145553984) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792429613) (lf 7674674278363839266836) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9887797105876965343236) (lf 810737553727979550) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1482805) (lf 9150449838557864919070) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1135039055815114830) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 8707691961886615994416) (lf 2007157) (lf 2007157))) (node (node (lf 3691241495) (lf 1116991674574110772) (lf 3691241495) (lf 3691241495)) (node (lf 12953526453) (lf 9298122878036193493036) (lf 12953526453) (lf 12953526453)) (node (lf 680011) (lf 6789041405042750504968) (lf 680011) (lf 680011)) (lf 1139548161054703804)) (node (node (lf 10773132750418740527108) (lf 116553870327875) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1614019) (lf 8265060178308352278580) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 6494001588452941152268) (lf 1925315) (lf 1925315)) (lf 3162407))) (node (node (node (lf 13221568645) (lf 3277175) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943849737030778894) (lf 1080973869248479248) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130305886822541) (lf 9298167925027583557696) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 9002803823975835500566) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 81605370723237347941498886) (lf 1080953531370700830) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9002857885867424759972) (lf 9298113863140357341214) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 9150666047623862812768) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461525) (lf 9076861030542101807152) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7896026205551422750854) (lf 900827140743299136) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056383) (lf 7379562416274619760686) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 8707538817509052563464) (lf 6241820749) (lf 6241820749)) (lf 8389599345)) (node (node (lf 15503581351) (lf 1080980466318344259) (lf 15503581351) (lf 15503581351)) (node (lf 8412634141899923931268) (lf 7379562420672666271798) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 7674512145478718750734) (lf 15906676933) (lf 15906676933)) (lf 3375413))) (node (node (node (lf 4765048839) (lf 86865915133968) (lf 4765048839) (lf 4765048839)) (node (lf 35737416622097) (lf 1008923970718318608) (lf 35737416622097) (lf 35737416622097)) (node (lf 100949364644900102929432590) (lf 9150593976835685220424) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192090799) (lf 6789194542823244169252) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 26939175837705) (lf 1008913530458210348) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407757334) (lf 8855220876281263800364) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038389123694614) (lf 828743699054944276) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986667575) (lf 9076734941847163109446) (lf 7986667575) (lf 7986667575))) (node (node (lf 1548437) (lf 1116998271643877440) (lf 1548437) (lf 1548437)) (node (lf 16980091061) (lf 9150503890549486485550) (lf 16980091061) (lf 16980091061)) (node (lf 6510338079) (lf 7674674271766769500168) (lf 6510338079) (lf 6510338079)) (lf 3449251)) (node (node (lf 1515685) (lf 1117015860944044099) (lf 1515685) (lf 1515685)) (node (lf 1035945575395639430) (lf 1080963973643878454) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 6494001589552452780046) (lf 16040911047) (lf 16040911047)) (lf 3440961)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 954857684640038928) (lf 59926672416805) (lf 59926672416805)) (node (lf 936859236700815496) (lf 8265042170506912530496) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1117024664420122824) (lf 9076861011850404134926) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1006739467) (lf 123158389325840) (lf 1006739467) (lf 1006739467)) (node (lf 1080969475564880044) (lf 7379517371482252951582) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 101553310987325458780586000) (lf 9298239989218691383372) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175177905) (lf 6789194543922755797030) (lf 16175177905) (lf 16175177905))) (node (node (lf 3556941829) (lf 819754099167117364) (lf 3556941829) (lf 3556941829)) (node (lf 66524279136309) (lf 7822338316140471222316) (lf 66524279136309) (lf 66524279136309)) (node (lf 794709) (lf 5460866824533992112136) (lf 794709) (lf 794709)) (lf 991289)) (node (node (lf 15101075615) (lf 1135017070347386952) (lf 15101075615) (lf 15101075615)) (node (lf 12819226783) (lf 9298276001523035996206) (lf 12819226783) (lf 12819226783)) (node (lf 843843) (lf 6124958620587021942796) (lf 843843) (lf 843843)) (lf 3424537))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486540) (lf 1116992771199516688) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114897932) (lf 1135012667535769664) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873069) (lf 8781587009179482718228) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112711552835723) (lf 864777994370547742) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987412517) (lf 9150485867354883948574) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295916691) (lf 9150548947436481200212) (lf 14295916691) (lf 14295916691)) (node (lf 68727329169461) (lf 7305793455477668479024) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447049751) (lf 100066497511478) (lf 47832447049751) (lf 47832447049751)) (node (lf 1116998273120780468) (lf 9150666019036560490540) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1810643) (lf 8707502788712033533960) (lf 1810643) (lf 1810643)) (lf 974959)) (node (node (lf 11611185285) (lf 131948912164931) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 8855392017465150701620) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 7674638245168773726220) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326247))) (node (node (node (lf 11074183301) (lf 3375485) (lf 11074183301) (lf 11074183301)) (node (lf 105015105872015) (lf 1080976068271767568) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132620) (lf 8265060189303468556360) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855504637150434525356) (lf 8707691947592964833302) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 783713206178758790) (lf 1116979577060089886) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424645268) (lf 9298122870339612098590) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 1130494775062216712) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513076) (lf 8781587028970692018232) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3825393673) (lf 105558351306816) (lf 3825393673) (lf 3825393673)) (node (lf 1126004373065187498) (lf 7896071250339426730030) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15101305037) (lf 8707601867903835865096) (lf 15101305037) (lf 15101305037)) (lf 8389533761)) (node (node (lf 127005875364007) (lf 1135023662652096579) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834058006599) (lf 8855301946572114755638) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369543845) (lf 6789077437138304417806) (lf 15369543845) (lf 15369543845)) (lf 3359031))) (node (node (node (lf 11208302727) (lf 100066497314832) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446957) (lf 1080987063388209168) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750412365) (lf 9298276015816687157320) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080995317913796782) (lf 8707655926492527198244) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10035244958226898321416) (lf 1116999921515298860) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 105015777091735) (lf 7379517379178834346028) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068439) (lf 1130504672680280102) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775440087) (lf 9076861048134287851600) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 120958896734348) (lf 1135012667535679552) (lf 120958896734348) (lf 120958896734348)) (node (lf 1564735) (lf 1080959575597367342) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 7305793433487435923464) (lf 778319) (lf 778319)) (lf 3424519)) (node (node (lf 1515657) (lf 1135030264486920288) (lf 1515657) (lf 1515657)) (node (lf 40136939708425) (lf 8855392018564662329398) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 7674638246268285353998) (lf 15503777959) (lf 15503777959)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 864786790262095888) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302214667) (lf 918839882334961728) (lf 5302214667) (lf 5302214667)) (node (lf 15906726091) (lf 8707538824106122330132) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 136350381572112) (lf 11476787339) (lf 11476787339)) (node (lf 7717953587) (lf 9297978755151535980574) (lf 7717953587) (lf 7717953587)) (node (lf 132506252353741) (lf 1008923970718318670) (lf 132506252353741) (lf 132506252353741)) (node (lf 1990771) (lf 7305793449980110340134) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283283) (lf 98961281540148) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543157) (lf 1008900880974069804) (lf 4362543157) (lf 4362543157)) (node (lf 991329) (lf 6789032397843495747592) (lf 991329) (lf 991329)) (lf 16712114361)) (node (node (lf 319523) (lf 954875276826345539) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 9150404814656219037748) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 7674485122781442850828) (lf 1990885) (lf 1990885)) (lf 3473695))) (node (node (node (lf 4630585349) (lf 3342691) (lf 4630585349) (lf 4630585349)) (node (lf 26941189349415) (lf 954868679756480528) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886871749) (lf 9150539929242110165056) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091621) (lf 7305649325995941199894) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13758734477) (lf 86866653634590) (lf 13758734477) (lf 13758734477)) (node (lf 93091568025198314593337380) (lf 963857187447881758) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8929188018558074372242) (lf 9298239993616737894484) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641320661) (lf 9076680886557006659632) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 118208171532423) (lf 1080971125167358006) (lf 118208171532423) (lf 118208171532423)) (node (lf 417835) (lf 8264952088618760306734) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 6789068426640514777096) (lf 2056415) (lf 2056415)) (lf 1024097)) (node (node (lf 8412526040113556504708) (lf 136352529055822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 9150548929844295155764) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 9076626823570268815372) (lf 7852564549) (lf 7852564549)) (lf 3506477))) (node (node (node (lf 1006706695) (lf 3359103) (lf 1006706695) (lf 1006706695)) (node (lf 8781442908838841073806) (lf 131948912164880) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523106831) (lf 1117002666804363336) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 9076689879462610255894) (lf 1957999) (lf 1957999))) (node (node (lf 95668115988614) (lf 783720904101576748) (lf 95668115988614) (lf 95668115988614)) (node (lf 31339772698647) (lf 9150666011339979096094) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 1130512367248523272) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298276040562678857908) (lf 8707755023276515573828) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 172041) (lf 963875884313002048) (lf 172041) (lf 172041)) (node (lf 8389107765) (lf 9298023799943902789678) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 7231916385199915925512) (lf 16980353237) (lf 16980353237)) (lf 8120967233)) (node (node (lf 11208532105) (lf 1117010363385823299) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821732469624815622) (lf 7822320307239519846454) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 9076473702282449567758) (lf 7986798663) (lf 7986798663)) (lf 3391803))) (node (node (node (lf 13355835527) (lf 109964249595920) (lf 13355835527) (lf 13355835527)) (node (lf 11216124826914795126800) (lf 1135039055815114768) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843434569) (lf 1117004865827618892) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 7305739405685070168100) (lf 1974385) (lf 1974385))) (node (node (lf 10035389090457605734408) (lf 864786796906020910) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 135802102669463) (lf 7527136367765052981292) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951382) (lf 1130534360165761072) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 135805189939383)) (node (node (lf 10551960982613777399830) (lf 109956397858883) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 532543) (lf 8855392014166615818286) (lf 532543) (lf 532543)) (node (lf 15101321375) (lf 9002893888271801679880) (lf 15101321375) (lf 15101321375)) (lf 3293449)) (node (node (lf 3020251147) (lf 1135039058432458864) (lf 3020251147) (lf 3020251147)) (node (lf 4899512329) (lf 9150548930943806783542) (lf 4899512329) (lf 4899512329)) (node (lf 16711999689) (lf 7674674275065304383502) (lf 16711999689) (lf 16711999689)) (lf 3342661)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 130303739125925) (lf 1116988373152940048) (lf 130303739125925) (lf 130303739125925)) (node (lf 1053954476615417994) (lf 8855355995265201438784) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1941613) (lf 7674584206371291693076) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 138546787147792) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 7822284265248361283614) (lf 12282388627) (lf 12282388627)) (node (lf 131956429430988) (lf 1080987063388209230) (lf 131956429430988) (lf 131956429430988)) (node (lf 16443662515) (lf 9076861025044543668262) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087049461892) (lf 1008905279020490804) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416639157) (lf 9150539918246993887276) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 8707493781512778776584) (lf 761931) (lf 761931)) (lf 2072701)) (node (node (lf 1466531) (lf 1080976068271767619) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 9150449850652492824628) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 6125057699778824273932) (lf 1990887) (lf 1990887)) (lf 3195173))) (node (node (node (lf 4630814725) (lf 3195253) (lf 4630814725) (lf 4630814725)) (node (lf 61026049777679) (lf 1116998268757737488) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 9150548936441364922432) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091565) (lf 7231916392896497319958) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 43432789811215) (lf 1008893184392323102) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702859493557) (lf 1134993975838097438) (lf 134702859493557) (lf 134702859493557)) (node (lf 5704818709) (lf 9298167937122211463254) (lf 5704818709) (lf 5704818709)) (node (lf 139104933028053) (lf 9002902917461288992816) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 963857191810515078) (lf 1135014320695902262) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548459) (lf 7896026214343152943150) (lf 1548459) (lf 1548459)) (node (lf 1126021967398977738) (lf 6493929528659879837704) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 991297)) (node (node (lf 10847144907794593103878) (lf 963886874261880899) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377215173) (lf 9298167918430513791028) (lf 125908377215173) (lf 125908377215173)) (node (lf 2007269) (lf 8781587004781436207116) (lf 2007269) (lf 2007269)) (lf 3506479))) (node (node (node (lf 2617368583) (lf 3473791) (lf 2617368583) (lf 2617368583)) (node (lf 1450033) (lf 1008922871206674448) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465414) (lf 9298113886230101524552) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960495) (lf 6789149506826970382372) (lf 7449960495) (lf 7449960495))) (node (node (lf 44531361898509) (lf 900827139401121836) (lf 44531361898509) (lf 44531361898509)) (node (lf 93694038668630720082395158) (lf 7527055302971760164908) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7986667591) (lf 738667307118845964) (lf 7986667591) (lf 7986667591)) (node (lf 66528440148023) (lf 8781713136357328388164) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 253979) (lf 1008913531800387648) (lf 253979) (lf 253979)) (node (lf 1581245) (lf 8855337970971087274030) (lf 1581245) (lf 1581245)) (node (lf 2072797) (lf 8781442887394336833544) (lf 2072797) (lf 2072797)) (lf 3219847)) (node (node (lf 1515687) (lf 1080987066810892384) (lf 1515687) (lf 1515687)) (node (lf 1035945575462789314) (lf 9150485880549023481910) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2023655) (lf 7231862345302922264590) (lf 2023655) (lf 2023655)) (lf 3522875))) (node (node (node (lf 7305658333200028598407) (lf 10939383824) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 132503030849709) (lf 9150359766565317345310) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750395977) (lf 9150539935839179931724) (lf 53331750395977) (lf 53331750395977)) (node (lf 7583965233) (lf 8707745998485074772004) (lf 7583965233) (lf 7583965233))) (node (node (lf 12013707411) (lf 1008901984982138926) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 8265006130714777223212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510272597) (lf 1071957873766367259) (lf 6510272597) (lf 6510272597)) (lf 9150697582724241866934)) (node (node (lf 12819095703) (lf 963880277192015939) (lf 12819095703) (lf 12819095703)) (node (lf 4228243487) (lf 8855401021365870575662) (lf 4228243487) (lf 4228243487)) (node (lf 794705) (lf 8781541966586139164680) (lf 794705) (lf 794705)) (lf 3244301)) (node (node (lf 11745452171) (lf 1135043458626453624) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 9298167919530025418806) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974501) (lf 8707745986390446866446) (lf 1974501) (lf 1974501)) (lf 3293511))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 90117) (lf 90117)) (node (lf 26941055131661) (lf 1116979577059786768) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455598217) (lf 900825483825446976) (lf 114912455598217) (lf 114912455598217)) (node (lf 2040049) (lf 8707800029585975410702) (lf 2040049) (lf 2040049))) (node (node (lf 13490004103) (lf 117653516083216) (lf 13490004103) (lf 13490004103)) (node (lf 16174686381) (lf 9150368773764572102686) (lf 16174686381) (lf 16174686381)) (node (lf 53331750363153) (lf 9150593979034708475980) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194289) (lf 9002947946860493013028) (lf 16175194289) (lf 16175194289))) (node (node (lf 945853788350218387) (lf 1116988376039227438) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1515577) (lf 8855337969871575646252) (lf 1515577) (lf 1515577)) (node (lf 991319) (lf 1108015258624950299) (lf 991319) (lf 991319)) (lf 991351)) (node (node (lf 999903581552427150) (lf 1117002666804314179) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575583) (lf 9298167915131978907694) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 8781713103371979554824) (lf 942181) (lf 942181)) (lf 3457297))) (node (node (node (lf 1335443) (lf 3473755) (lf 1335443) (lf 1335443)) (node (lf 6936768500368374268044) (lf 954863182198259728) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827885064449117683724) (lf 1008911876090347584) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792233005) (lf 8707691946493453205524) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81000834017446539126980612) (lf 810734798842003486) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638579237) (lf 9298023791147809767454) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839151123) (lf 1135043453861691470) (lf 5839151123) (lf 5839151123)) (node (lf 68727597867093) (lf 8781478938181588418608) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838725143) (lf 1116999922052169780) (lf 5838725143) (lf 5838725143)) (node (lf 136902151184565) (lf 8855446056262632734764) (lf 136902151184565) (lf 136902151184565)) (node (lf 614427) (lf 7231763262812585050120) (lf 614427) (lf 614427)) (lf 1139548161054572732)) (node (node (lf 10773348923200854310916) (lf 117653516173379) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630403) (lf 1008905279020580916) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 6789194529629104635916) (lf 1925283) (lf 1925283)) (lf 3211559))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 97318524510375) (lf 1117002666804314128) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132676) (lf 9150666030031676768320) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 9076590800270807924758) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 81605370723245044590043142) (lf 1080950779504255006) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 9002857885867424759956) (lf 8265105202209998159902) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319253) (lf 9298240000213807661152) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461493) (lf 7305793459875714990136) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1543675913) (lf 918839888039215168) (lf 1543675913) (lf 1543675913)) (node (lf 1466539) (lf 7527136368864564609070) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 8781325793804024987656) (lf 8389369941) (lf 8389369941)) (lf 8389599329)) (node (node (lf 12282290311) (lf 1117009266760155220) (lf 12282290311) (lf 12282290311)) (node (lf 8412670170696942895236) (lf 864791189248278582) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 8781316789903305113614) (lf 15906676901) (lf 15906676901)) (lf 3391797))) (node (node (node (lf 79187223900077411688054791) (lf 94568939094032) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 62126769446959) (lf 1080981565829988368) (lf 62126769446959) (lf 62126769446959)) (node (lf 100949364644899552838074382) (lf 9298167929425630068808) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192058031) (lf 7231916400593078714404) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 44531361882121) (lf 1080958479508570156) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957927) (lf 9150368781461153497132) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 1130500274499485732) (lf 135804116164807) (lf 135804116164807)) (node (lf 113038991888536552793096246) (lf 8781713137456840015942) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1548429) (lf 1116998268757762112) (lf 1548429) (lf 1548429)) (node (lf 1548461) (lf 9298077843139431333934) (lf 1548461) (lf 1548461)) (node (lf 6376054863) (lf 8707691939896383438856) (lf 6376054863) (lf 6376054863)) (lf 3482023)) (node (node (lf 1351817) (lf 1117015865977405536) (lf 1351817) (lf 1351817)) (node (lf 1646665) (lf 1116992771199713334) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 7674593210272011567118) (lf 16040911015) (lf 16040911015)) (lf 3473729)))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 1106053) (lf 1106053)) (node (lf 59926672416781) (lf 1008900880973791248) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 8855337980866691924032) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 6493929535256949604372) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 131952334995472) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 8264961087021922041886) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461164236816) (lf 9298276018015710412876) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057660081) (lf 7231916401692590342182) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5704687637) (lf 864790095440904244) (lf 5704687637) (lf 5704687637)) (node (lf 4362543159) (lf 8265060173910305767468) (lf 4362543159) (lf 4362543159)) (node (lf 696393) (lf 5534653800828964536328) (lf 696393) (lf 696393)) (lf 16712130805)) (node (node (lf 1843393) (lf 112161125417036) (lf 1843393) (lf 1843393)) (node (lf 864796144030826654) (lf 7084369478396991160372) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 106994141370981130044981282) (lf 6493893502061884063756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007))) (node (node (node (lf 872488965) (lf 3162467) (lf 872488965) (lf 872488965)) (node (lf 8707709974640019669132) (lf 900825483422728208) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 7896161332227578953792) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639757) (lf 9076861015148939018260) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11610988677) (lf 900806791725080606) (lf 11610988677) (lf 11610988677)) (node (lf 31339638464533) (lf 8265060166213724373022) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 8855446078252865290324) (lf 16309215443) (lf 16309215443)) (node (lf 112434676557187077582389332) (lf 7674728336952530599984) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 100615985488019) (lf 1008906383028650038) (lf 100615985488019) (lf 100615985488019)) (node (lf 499763) (lf 9298239971626505338924) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 8781289765007005958152) (lf 1810635) (lf 1810635)) (lf 1720439936224313406)) (node (node (lf 15369347237) (lf 131954482479182) (lf 15369347237) (lf 15369347237)) (node (lf 46734412161093) (lf 9150539922645040398388) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 9076590794773249785868) (lf 7852630117) (lf 7852630117)) (lf 3375405))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 1117004865827602448) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 9150503904843137646664) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368015970476) (lf 9076626829067826954262) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 86871016292486) (lf 1116999920575774750) (lf 86871016292486) (lf 86871016292486)) (node (lf 1499191) (lf 8855446048566051340318) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 1130500272620437512) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618382004) (lf 9076734934150581715000) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 188425) (lf 107215269249088) (lf 188425) (lf 188425)) (node (lf 4362575925) (lf 8265006131814288850990) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 6494001586253917896712) (lf 16980386013) (lf 16980386013)) (lf 8389402689)) (node (node (lf 8486322024707295297670) (lf 1080981565829988419) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768226848834) (lf 9150449851752004452406) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892455) (lf 7305586271203111387150) (lf 1892455) (lf 1892455)) (lf 3408183))) (node (node (node (lf 13355786375) (lf 105564055535632) (lf 13355786375) (lf 13355786375)) (node (lf 62125695672337) (lf 1117015860944044048) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434573) (lf 963882476215320652) (lf 62127843434573) (lf 62127843434573)) (node (lf 131957436268718) (lf 8781442902787499622436) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 10035389073414974177288) (lf 1135001675037114412) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135802505339063) (lf 8264961094718503436332) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 828759092217905179) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775440055) (lf 9076870055333542608976) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1302559) (lf 1135014321366990912) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 1116988373153202222) (lf 4362592311) (lf 4362592311)) (node (lf 6375989279) (lf 7674728314962298044424) (lf 6375989279) (lf 6375989279)) (lf 3178761)) (node (node (lf 828759099600830600) (lf 1117024659922944112) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436416071) (lf 9150539923744552026166) (lf 5436416071) (lf 5436416071)) (node (lf 16712081639) (lf 8707655914397899292686) (lf 16712081639) (lf 16712081639)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (node (lf 90673421184014633310388236) (lf 954858784151683088) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15772262603) (lf 7822338327135587500096) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 6125057704176870785044) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 136347495456784) (lf 13624270987) (lf 13624270987)) (node (lf 12282405043) (lf 7379562407478526738462) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353737) (lf 1080981565829988430) (lf 132506252353737) (lf 132506252353737)) (node (lf 7986913395) (lf 8707745999584586399782) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147925125) (lf 954862087988478004) (lf 12147925125) (lf 12147925125)) (node (lf 66524816023605) (lf 1116987273641574444) (lf 66524816023605) (lf 66524816023605)) (node (lf 991305) (lf 7231754255613330292744) (lf 991305) (lf 991305)) (lf 2072827)) (node (node (lf 1351843) (lf 963882476215304259) (lf 1351843) (lf 1351843)) (node (lf 12953575609) (lf 7379562419573154644020) (lf 12953575609) (lf 12953575609)) (node (lf 1876163) (lf 8781289767206029213708) (lf 1876163) (lf 1876163)) (lf 3490079))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 26941189316623) (lf 963875879145439248) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 9298113881832055013440) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823949) (lf 7674584207470803320854) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918828891447050372) (lf 954852741804097566) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 1008893184392675358) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 9298276022413756923988) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 7674737344151785357360) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782210711) (lf 1116992774085738550) (lf 118209782210711) (lf 118209782210711)) (node (lf 11584834534455200006170) (lf 8855247898978539700270) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1728715) (lf 7231790284410349322248) (lf 1728715) (lf 1728715)) (lf 1024065)) (node (node (lf 1368103) (lf 138549404860494) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 9298122882434240004148) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 8707745985290935238668) (lf 7852564517) (lf 7852564517)) (lf 3359023))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715651726) (lf 136347495546896) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028197556295) (lf 8265096218100487585864) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211023) (lf 9076734915458884042774) (lf 7584211023) (lf 7584211023))) (node (node (lf 783713206178758790) (lf 810742501865848876) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508519) (lf 9298239963929923944478) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 1130533257969762312) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 8781541999571487998020) (lf 2023543) (lf 2023543))) (node (node (lf 466965) (lf 963875879145463872) (lf 466965) (lf 466965)) (node (lf 8389107757) (lf 900815588220796974) (lf 8389107757) (lf 8389107757)) (node (lf 1810645) (lf 7305703361494888349704) (lf 1810645) (lf 1810645)) (lf 7584096321)) (node (node (lf 1368229) (lf 1135024764781297750) (lf 1368229) (lf 1368229)) (node (lf 98531217821735768159698950) (lf 7896107283534492270646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798631) (lf 6125057700878335901710) (lf 7986798631) (lf 7986798631)) (lf 3440955))) (node (node (node (lf 11208417415) (lf 112161125400592) (lf 11208417415) (lf 11208417415)) (node (lf 11216124835161333678096) (lf 1135043453861691408) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 44535523123217) (lf 1135019264605536332) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856946225) (lf 7674674287159932289060) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1204243) (lf 900827139535339566) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 864785691690139692) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108003719927611542) (lf 1130538758212337712) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1117028513516142806)) (node (node (lf 10551960982613777399822) (lf 109964249645128) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 9150539919346505515054) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 9076680864566774104072) (lf 14967038111) (lf 14967038111)) (lf 3326217)) (node (node (lf 11745468587) (lf 1135039060579942512) (lf 11745468587) (lf 11745468587)) (node (lf 5436416009) (lf 9298122883533751631926) (lf 5436416009) (lf 5436416009)) (node (lf 2040039) (lf 8707691943194918322190) (lf 2040039) (lf 2040039)) (lf 3162439)))) (node (node (node (node (lf 1597575) (lf 3211609) (lf 1597575) (lf 1597575)) (node (lf 130303739125901) (lf 1135002771930857488) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 9150503900445091135552) (lf 1679437) (lf 1679437)) (node (lf 68726792478797) (lf 6789194534027151147028) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 24740152582155) (lf 774708756708950046) (lf 24740152582155) (lf 24740152582155)) (node (lf 16308953267) (lf 7896071241543333707806) (lf 16308953267) (lf 16308953267)) (node (lf 131956429430984) (lf 1117015860944044110) (lf 131956429430984) (lf 131956429430984)) (node (lf 16577880243) (lf 7231952435987167510576) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 1008913530995081268) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 8265105209906579554348) (lf 12953526455) (lf 12953526455)) (node (lf 761883) (lf 5460875831733246869512) (lf 761883) (lf 761883)) (lf 8389566573)) (node (node (lf 1351717) (lf 1117004868713644108) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 9298023803242437673012) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 6493992581253686394892) (lf 1892547) (lf 1892547)) (lf 3260709))) (node (node (node (lf 9463472261) (lf 3277173) (lf 9463472261) (lf 9463472261)) (node (lf 91276186993368266130636814) (lf 1135012667535654928) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306155323533) (lf 9298122889031309770816) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057627309) (lf 7305703369191469744150) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 43433863553039) (lf 1008895937332641822) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702591025301) (lf 8265096195010743402526) (lf 134702591025301) (lf 134702591025301)) (node (lf 7852433429) (lf 9150666042126304673878) (lf 7852433429) (lf 7852433429)) (node (lf 139104933028021) (lf 9076689893756261417008) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 963870386419851410) (lf 900825483422728227) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056381) (lf 8264961095818015064110) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 6789077433839769534472) (lf 1810525) (lf 1810525)) (lf 925793)) (node (node (lf 10847144912192639614982) (lf 1008922875703066708) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125908377247941) (lf 9150666023434607001652) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876165) (lf 9076861010750892507148) (lf 1876165) (lf 1876165)) (lf 3522863))) (node (node (node (lf 4764852231) (lf 3506559) (lf 4764852231) (lf 4764852231)) (node (lf 35737416622125) (lf 1080980466318344208) (lf 35737416622125) (lf 35737416622125)) (node (lf 100948774286038799349235726) (lf 8855401035659521736776) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 61030076637231) (lf 7231871364596804927524) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 26939175854089) (lf 963864889196724268) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730989123407855654) (lf 783720898397323308) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839052823) (lf 1130500272888872972) (lf 5839052823) (lf 5839052823)) (node (lf 7986896983) (lf 9076861041537218084932) (lf 7986896983) (lf 7986896983))) (node (node (lf 221203) (lf 1080969474624847936) (lf 221203) (lf 221203)) (node (lf 16980123837) (lf 9150485876150976970798) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 9002803816279254106120) (lf 1826911) (lf 1826911)) (lf 3293443)) (node (node (lf 1368201) (lf 1080987063388209219) (lf 1368201) (lf 1368201)) (node (lf 963880284776317062) (lf 9298059833138968330294) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892551) (lf 7305649321597894688782) (lf 1892551) (lf 1892551)) (lf 3350935))) (node (node (node (lf 1122313) (lf 5235040272) (lf 1122313) (lf 1122313)) (node (lf 12953460911) (lf 7084333437505344225310) (lf 12953460911) (lf 12953460911)) (node (lf 44535388905489) (lf 8265105227498765598796) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577312605488510795824) (lf 7674737337554715590692) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161191059) (lf 1008901980485607470) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 8855301941074556616748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 712789) (lf 1130534360702631992) (lf 712789) (lf 712789)) (lf 1117028512710705334)) (node (node (lf 14966579351) (lf 1008916280780783688) (lf 14966579351) (lf 14966579351)) (node (lf 516143) (lf 9150548926545760272430) (lf 516143) (lf 516143)) (node (lf 15101321425) (lf 9002902895471056437256) (lf 15101321425) (lf 15101321425)) (lf 3211535)) (node (node (lf 15772016811) (lf 819741997224149008) (lf 15772016811) (lf 15772016811)) (node (lf 14027399367) (lf 9150666024534118629430) (lf 14027399367) (lf 14027399367)) (node (lf 16711983305) (lf 8781532962685419290638) (lf 16711983305) (lf 16711983305)) (lf 3342663))))) (node (node (node (node (node (lf 286725) (lf 3490125) (lf 286725) (lf 286725)) (node (lf 24741897609229) (lf 783720896249823248) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490495625) (lf 7822320312737077985344) (lf 13490495625) (lf 13490495625)) (node (lf 1974473) (lf 8781587005880947834894) (lf 1974473) (lf 1974473))) (node (node (lf 13490004101) (lf 123156241842192) (lf 13490004101) (lf 13490004101)) (node (lf 132504104607917) (lf 8264952079822667284510) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843385361) (lf 9298167931624653324364) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507191877809) (lf 9076734923155465437220) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220629) (lf 1116999921649516590) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 9150485875051465343020) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510256201) (lf 1130538762238869612) (lf 6510256201) (lf 6510256201)) (lf 8121147449)) (node (node (lf 1581215) (lf 1117002671837872200) (lf 1581215) (lf 1581215)) (node (lf 12819292335) (lf 9150666020136072118318) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 9003074032256896827400) (lf 827459) (lf 827459)) (lf 3490065))) (node (node (node (lf 1597587) (lf 3539291) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486564) (lf 1008906378532012048) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947084) (lf 1080969471202017344) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091627) (lf 7674728321559367811092) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11610988683) (lf 819744752982736926) (lf 11610988683) (lf 11610988683)) (node (lf 64325255864371) (lf 8265042151815214858270) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430150867) (lf 8265105231896812109908) (lf 14430150867) (lf 14430150867)) (node (lf 68727597867061) (lf 9002839867066505691184) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3691175943) (lf 1135006073083625524) (lf 3691175943) (lf 3691175943)) (node (lf 16711622837) (lf 9150593961442522431532) (lf 16711622837) (lf 16711622837)) (node (lf 12765570287955020955674) (lf 7305550239107557474312) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 1139548160517701820)) (node (node (lf 10773348927598900822020) (lf 123151745400899) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663171) (lf 1116991671688085556) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 7231916387398939181068) (lf 1990851) (lf 1990851)) (lf 3227943))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 131403519221903) (lf 1135017065582231568) (lf 131403519221903) (lf 131403519221903)) (node (lf 8117504253868195217548) (lf 9298239982621621616704) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167116) (lf 7305739397988488773654) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96217938911371) (lf 1080971123556745246) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002839869819446395028) (lf 8855401012569777553438) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206597) (lf 9298276029010826690656) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 8707746009480191049784) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3825393685) (lf 918839882200670272) (lf 3825393685) (lf 3825393685)) (node (lf 2056371) (lf 864786791201767470) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 6493992579054663139336) (lf 8389369933) (lf 8389369933)) (lf 8389599297)) (node (node (lf 15503646887) (lf 1117009268907638868) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172895966150788) (lf 7896071254737473241142) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 6051207674188580175886) (lf 16443547845) (lf 16443547845)) (lf 3424565))) (node (node (node (lf 9597689991) (lf 95668450738192) (lf 9597689991) (lf 9597689991)) (node (lf 62125695688721) (lf 1117010363385823248) (lf 62125695688721) (lf 62125695688721)) (node (lf 1712209) (lf 9150666034429723279432) (lf 1712209) (lf 1712209)) (node (lf 131957436268774) (lf 7305703376888051138596) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 44533509398541) (lf 1080971124496269356) (lf 44533509398541) (lf 44533509398541)) (node (lf 101717107957911) (lf 9297942734051098345516) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068487) (lf 1130517866685792292) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775538391) (lf 9076861042636729712710) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1810573) (lf 1116999922857476160) (lf 1810573) (lf 1810573)) (node (lf 16980091053) (lf 963865983540903982) (lf 16980091053) (lf 16980091053)) (node (lf 778327) (lf 8781478916191355863048) (lf 778327) (lf 778327)) (lf 3514795)) (node (node (lf 1515697) (lf 1135030262339436640) (lf 1515697) (lf 1515697)) (node (lf 44535120453701) (lf 1135007169977630774) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 6789194530728616263694) (lf 16577781959) (lf 16577781959)) (lf 3506497)))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 1080958476085461008) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 9150485886046581620800) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 6789077440436839301140) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476770955) (lf 131948912074768) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 8855256897381701435422) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556937) (lf 1080980466318344270) (lf 123709085556937) (lf 123709085556937)) (node (lf 16174948529) (lf 7305703377987562766374) (lf 16174948529) (lf 16174948529))) (node (node (lf 12147925139) (lf 918833290969448500) (lf 12147925139) (lf 12147925139)) (node (lf 66524816023607) (lf 8855355984270085161004) (lf 66524816023607) (lf 66524816023607)) (node (lf 991317) (lf 6051162634893771505672) (lf 991317) (lf 991317)) (lf 136905775554745)) (node (node (lf 15033958558) (lf 112155421147203) (lf 15033958558) (lf 15033958558)) (node (lf 1581121) (lf 8264961099116549947444) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 6789041407241773760524) (lf 1892581) (lf 1892581)) (lf 3408159))) (node (node (node (lf 1409359877) (lf 3195235) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488437388) (lf 918839882200645648) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323595) (lf 8265096213702441074752) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639725) (lf 6125057705276382412822) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13758472325) (lf 900827138461597726) (lf 13758472325) (lf 13758472325)) (node (lf 64324987297813) (lf 8855355976573503766558) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 9150593983432754987092) (lf 14430134419) (lf 14430134419)) (node (lf 112434528969722038816768052) (lf 8707746005082144538672) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 118208171532435) (lf 1008913531129298998) (lf 118208171532435) (lf 118208171532435)) (node (lf 499755) (lf 9298276000423524368428) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 5534689829625983565832) (lf 1827027) (lf 1827027)) (lf 1024121)) (node (node (lf 99517413499013) (lf 136350381572174) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926090784102505085681668) (lf 8265105214304626065460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 7674674273965792755724) (lf 7315693637) (lf 7315693637)) (lf 3391789))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 7010555477762724118670) (lf 116553870327824) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898083468) (lf 1008916274136858696) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298226494919463764140) (lf 8707745990788493377558) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95667109314694) (lf 1134996726899245086) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339772796967) (lf 9150593953745941037086) (lf 31339772796967) (lf 31339772796967)) (node (lf 990909030104334484) (lf 1130504670667014152) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9150688575524852891828) (lf 9076861034940148318264) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 466967) (lf 954868685058244672) (lf 466967) (lf 466967)) (node (lf 4362575917) (lf 8855301942174068244526) (lf 4362575917) (lf 4362575917)) (node (lf 1843421) (lf 8707610875103090622472) (lf 1843421) (lf 1843421)) (lf 8121098337)) (node (node (lf 11879637157) (lf 1080981571400237142) (lf 11879637157) (lf 11879637157)) (node (lf 98530627489893313900199942) (lf 7527172402059630149686) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927751) (lf 7674521152677973508110) (lf 7449927751) (lf 7449927751)) (lf 3424567))) (node (node (node (lf 10134610055) (lf 105557613084688) (lf 10134610055) (lf 10134610055)) (node (lf 62126769446929) (lf 1135030259721961488) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535523155985) (lf 1008918473160114252) (lf 44535523155985) (lf 44535523155985)) (node (lf 131957436235950) (lf 9002803831672416895012) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10035389090457605750796) (lf 810743601377476654) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101717107859607) (lf 8855256905078282829868) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951430) (lf 1130504673351368752) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775308983) (lf 9076870070726705397868) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10551816850382935736334) (lf 918844280247222339) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 1135002771931119662) (lf 4362592303) (lf 4362592303)) (node (lf 778271) (lf 8707745983091911983112) (lf 778271) (lf 778271)) (lf 3211529)) (node (node (lf 1400875) (lf 1117024657037197379) (lf 1400875) (lf 1400875)) (node (lf 4899528713) (lf 8265105215404137693238) (lf 4899528713) (lf 4899528713)) (node (lf 16175128777) (lf 8781442890692871716878) (lf 16175128777) (lf 16175128777)) (lf 3260741)))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651596) (lf 1008901980485435408) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 7896125303430559924288) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 6493992585651732906004) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 136352529055760) (lf 13624500363) (lf 13624500363)) (node (lf 12148170899) (lf 7527136360068471586846) (lf 12148170899) (lf 12148170899)) (node (lf 123159329734856) (lf 1117010363385823310) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577896691) (lf 8707800042780114944038) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408773) (lf 963869287243235380) (lf 14295408773) (lf 14295408773)) (node (lf 8120639541) (lf 8265096202707324796972) (lf 8120639541) (lf 8120639541)) (node (lf 12691900407449786155080) (lf 7305541231908302716936) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 2056435)) (node (node (lf 1368227) (lf 1008918473160097859) (lf 1368227) (lf 1368227)) (node (lf 12953575601) (lf 8265006135112823734324) (lf 12953575601) (lf 12953575601)) (node (lf 1876131) (lf 7674512144379207122956) (lf 1876131) (lf 1876131)) (lf 3522847))) (node (node (node (lf 2483134469) (lf 3457393) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060967) (lf 1008911876090232848) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871693) (lf 8265105220901695832128) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823917) (lf 9076545764274534137878) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 954849988058832926) (lf 1171471) (lf 1171471)) (node (lf 134702591025331) (lf 1080950779504345118) (lf 134702591025331) (lf 134702591025331)) (node (lf 5704933445) (lf 8855446079352376918102) (lf 5704933445) (lf 5704933445)) (node (lf 139104664576181) (lf 8707755012281399296048) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782145159) (lf 1116999922186387510) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564861) (lf 9150395804158429397038) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 7674512142180183867400) (lf 2056403) (lf 2056403)) (lf 991345)) (node (node (lf 10846928735012479320070) (lf 138546787237955) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747322053) (lf 8855446060660679245876) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 8707754992490189996044) (lf 6778560549) (lf 6778560549)) (lf 3408175))) (node (node (node (lf 4764803079) (lf 3408255) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959783715618958) (lf 138546787237904) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61029271330887) (lf 8855392028460266979400) (lf 61029271330887) (lf 61029271330887)) (node (lf 7584210991) (lf 9076861016248450646038) (lf 7584210991) (lf 7584210991))) (node (node (lf 9346855575561) (lf 819749701120606252) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258023) (lf 9298275992726942973982) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269653250196) (lf 1130534357481406472) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147479) (lf 8707800059272789360708) (lf 8121147479) (lf 8121147479))) (node (node (lf 466953) (lf 1008911880586788928) (lf 466953) (lf 466953)) (node (lf 12953559221) (lf 7822320302841473335342) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 7674638242969750470664) (lf 16980353229) (lf 16980353229)) (lf 3187075)) (node (node (lf 11879637129) (lf 1135024762163740739) (lf 11879637129) (lf 11879637129)) (node (lf 127008023060679) (lf 8265042165009354391606) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 6493992582353198022670) (lf 6912794663) (lf 6912794663)) (lf 3473723))) (node (node (node (lf 13355901063) (lf 112155286855696) (lf 13355901063) (lf 13355901063)) (node (lf 11879702701) (lf 7084324430306089467934) (lf 11879702701) (lf 11879702701)) (node (lf 53331750412305) (lf 8265096220299510841420) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584210993) (lf 7305793448880598712356) (lf 7584210993) (lf 7584210993))) (node (node (lf 82814444134824463330082835) (lf 95668451000366) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968418967) (lf 7822284272944942678060) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553853078) (lf 1130511270958104632) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1117028513516142774)) (node (node (lf 86441664369572064459407374) (lf 954873077803057219) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 9298113871936450363438) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 7674737322161552801800) (lf 1843297) (lf 1843297)) (lf 3178765)) (node (node (lf 11611234443) (lf 1135043456478969976) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614661) (lf 8855446061760190873654) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892553) (lf 8781478919489890746382) (lf 1892553) (lf 1892553)) (lf 3211591)))) (node (node (node (node (lf 1204363) (lf 3277145) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 1008905279020367888) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 9298077853035035983936) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 7305703368091958116372) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 24740152582149) (lf 774706001822973982) (lf 24740152582149) (lf 24740152582149)) (node (lf 16308920467) (lf 8265006123018195828766) (lf 16308920467) (lf 16308920467)) (node (lf 1080987069898653896) (lf 1135030259721961550) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16309182643) (lf 7305739412282139934768) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691175955) (lf 1080962877555081268) (lf 3691175955) (lf 3691175955)) (node (lf 136902151184567) (lf 8855401020266358947884) (lf 136902151184567) (lf 136902151184567)) (node (lf 778315) (lf 6124958618387998687240) (lf 778315) (lf 778315)) (lf 14020088509751603462204)) (node (node (lf 29140078338053) (lf 1117004865827602499) (lf 29140078338053) (lf 29140078338053)) (node (lf 614467) (lf 8265042163909842763828) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 7305649320498383061004) (lf 1892515) (lf 1892515)) (lf 3309861))) (node (node (node (lf 10000343173) (lf 3211639) (lf 10000343173) (lf 10000343173)) (node (lf 91277957943850287122169870) (lf 109956397858832) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960629957) (lf 8855446067257749012544) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 7674638250666331865110) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43433863667727) (lf 1008893184392585246) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322458773) (lf 8855392005370522796062) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726246480931749908) (lf 9298239994716249522262) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641205973) (lf 8707800048277673082928) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 963870385950048390) (lf 900825489529700416) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564851) (lf 8855256906177794457646) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 7231799291609604079624) (lf 6510321749) (lf 6510321749)) (lf 925761)) (node (node (lf 12282355879) (lf 1008922871206674499) (lf 12282355879) (lf 12282355879)) (node (lf 8412670172896167502018) (lf 9298239976024551850036) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876133) (lf 6051198666989325418510) (lf 1876133) (lf 1876133)) (lf 3178801))) (node (node (node (lf 2617434119) (lf 3539327) (lf 2617434119) (lf 2617434119)) (node (lf 26941189365777) (lf 1117009263874179088) (lf 26941189365777) (lf 26941189365777)) (node (lf 100949364581849158054887438) (lf 9150548940839411433544) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449927727) (lf 7305658340891777351716) (lf 7449927727) (lf 7449927727))) (node (node (lf 44531361898505) (lf 1008900885470511148) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855638) (lf 7822203208151649861676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986667543) (lf 1130500273023090702) (lf 7986667543) (lf 7986667543)) (node (lf 65428660084791) (lf 8707800060372300988486) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 221195) (lf 1080969471201927232) (lf 221195) (lf 221195)) (node (lf 12685058221) (lf 9298059828740921819182) (lf 12685058221) (lf 12685058221)) (node (lf 6510338127) (lf 9076590792574226530312) (lf 6510338127) (lf 6510338127)) (lf 3326211)) (node (node (lf 12416589989) (lf 1080987068958376032) (lf 12416589989) (lf 12416589989)) (node (lf 1035937878814244998) (lf 8265060179407863906358) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892519) (lf 7674584203072756809742) (lf 1892519) (lf 1892519)) (lf 3375425))) (node (node (node (lf 1140924423) (lf 13086867472) (lf 1140924423) (lf 1140924423)) (node (lf 16174686383) (lf 7895990176750040891422) (lf 16174686383) (lf 16174686383)) (node (lf 53331750395921) (lf 8855401037858544992332) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194349) (lf 8707755005684329529380) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013723795) (lf 1008913530592428078) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 9150449846254446313516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967255) (lf 1130538758749208632) (lf 8120967255) (lf 8120967255)) (lf 1112522164304265398)) (node (node (lf 12819095695) (lf 1080973869248479299) (lf 12819095695) (lf 12819095695)) (node (lf 516127) (lf 9298122879135705120814) (lf 516127) (lf 516127)) (node (lf 15101305041) (lf 9076689871766028861448) (lf 15101305041) (lf 15101305041)) (lf 3244303)) (node (node (lf 8633859947400709554314) (lf 864777994168942608) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 9298239977124063477814) (lf 114912455614601) (lf 114912455614601)) (node (lf 2040037) (lf 7674737325460087685134) (lf 2040037) (lf 2040037)) (lf 3375437))))) (node (node (node (node (node (lf 548869) (lf 3539277) (lf 548869) (lf 548869)) (node (lf 26941055082509) (lf 864785690750451728) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399305) (lf 7896107289032050409536) (lf 14027399305) (lf 14027399305)) (node (lf 2040009) (lf 9076734911060837531662) (lf 2040009) (lf 2040009))) (node (node (lf 109960357789828) (lf 123151745310736) (lf 109960357789828) (lf 109960357789828)) (node (lf 16174817457) (lf 7084369466302363254814) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192721) (lf 9150666036628746534988) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177937) (lf 9076861023945032040484) (lf 16175177937) (lf 16175177937))) (node (node (lf 3556941843) (lf 1135002774548742190) (lf 3556941843) (lf 3556941843)) (node (lf 3825655861) (lf 9298059827641410191404) (lf 3825655861) (lf 3825655861)) (node (lf 8120967253) (lf 5239505895649074839560) (lf 8120967253) (lf 8120967253)) (lf 991349)) (node (node (lf 1843359) (lf 1135017068199903304) (lf 1843359) (lf 1843359)) (node (lf 12819292319) (lf 9298239972726016966702) (lf 12819292319) (lf 12819292319)) (node (lf 827427) (lf 9076861008551869251592) (lf 827427) (lf 827427)) (lf 3391763))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 1080963973643681808) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939107644646129676) (lf 1116998268757852224) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057873101) (lf 8707754996888236507156) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13758472331) (lf 864780749256523806) (lf 13758472331) (lf 13758472331)) (node (lf 29140480991253) (lf 8855337962174994251806) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309199059) (lf 8855401042256591503444) (lf 16309199059) (lf 16309199059)) (node (lf 66528305913909) (lf 9076626843361478115376) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5838921751) (lf 864791194952532022) (lf 5838921751) (lf 5838921751)) (node (lf 16711688377) (lf 9298167914032467279916) (lf 16711688377) (lf 16711688377)) (node (lf 1827037) (lf 7674485120582419595272) (lf 1827037) (lf 1827037)) (lf 9335178535360133824700)) (node (node (lf 12148121765) (lf 131952334995534) (lf 12148121765) (lf 12148121765)) (node (lf 1728707) (lf 8265096207105371308084) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 7305703363693911605260) (lf 1990819) (lf 1990819)) (lf 3309863))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 96218744414351) (lf 954875276826345488) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707800064226900869260) (lf 9298276011418640646208) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368016167084) (lf 7674674279463350894614) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 96217938911367) (lf 1116982328389730334) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857884217955877012) (lf 9150548917749667250206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 9298276037806919712880) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618513108) (lf 9076689898154307928120) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 188437) (lf 105564055650368) (lf 188437) (lf 188437)) (node (lf 2056363) (lf 7822284274044454305838) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 7674584199774221926408) (lf 15101305045) (lf 15101305045)) (lf 8389533793)) (node (node (lf 100617059360903) (lf 1135023665269669972) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 8265006136212335362102) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 6493929531958414721038) (lf 16443547813) (lf 16443547813)) (lf 3473717))) (node (node (node (lf 10134560903) (lf 98966985670672) (lf 10134560903) (lf 10134560903)) (node (lf 35737416605713) (lf 1135024762163740688) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523156041) (lf 9298239987019668127816) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080995317913796782) (lf 7674638258362913259556) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 44533509398537) (lf 1116987276527599660) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015777091751) (lf 8264952087519248678956) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976533143) (lf 1130500274633703462) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775538359) (lf 8781713142954398154832) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14832279693) (lf 1135012670153392192) (lf 14832279693) (lf 14832279693)) (node (lf 2072765) (lf 1008901980485697582) (lf 2072765) (lf 2072765)) (node (lf 6376054815) (lf 9076626821371245559816) (lf 6376054815) (lf 6376054815)) (lf 3547567)) (node (node (lf 1450121) (lf 1135030259721961539) (lf 1450121) (lf 1450121)) (node (lf 4899528773) (lf 8265096208204882935862) (lf 4899528773) (lf 4899528773)) (node (lf 16577781927) (lf 7231916388498450808846) (lf 16577781927) (lf 16577781927)) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 1204357) (lf 1204357)) (node (lf 90671650296583557193433100) (lf 1116987273641295888) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7181295691) (lf 9298059838636526469184) (lf 7181295691) (lf 7181295691)) (node (lf 16040960235) (lf 7674521155976508391444) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 131954482479120) (lf 13624254603) (lf 13624254603)) (node (lf 3557187603) (lf 9150404802561591132190) (lf 3557187603) (lf 3557187603)) (node (lf 132505178579145) (lf 1117009263874179150) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919390896) (lf 7674638259462424887334) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14295408787) (lf 98966985883700) (lf 14295408787) (lf 14295408787)) (node (lf 8120639543) (lf 9150503889449974857772) (lf 8120639543) (lf 8120639543)) (node (lf 794697) (lf 6493884492663606050824) (lf 794697) (lf 794697)) (lf 16712130745)) (node (node (lf 303139) (lf 112163272900684) (lf 303139) (lf 303139)) (node (lf 4362543153) (lf 8855256909476329340980) (lf 4362543153) (lf 4362543153)) (node (lf 1925349) (lf 7305550241306580729868) (lf 1925349) (lf 1925349)) (lf 3440927))) (node (node (node (lf 2483101701) (lf 3309923) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 105558351282192) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 8855392024062220468288) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307900154029) (lf 6493992586751244533782) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552835717) (lf 918821190502998046) (lf 112711552835717) (lf 112711552835717)) (node (lf 93089501971846011145191444) (lf 9150503881753393463326) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309182611) (lf 9150666041026793046100) (lf 16309182611) (lf 16309182611)) (node (lf 139104933028083) (lf 8781532981377116962864) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 100615985488007) (lf 1080963977066709046) (lf 100615985488007) (lf 100615985488007)) (node (lf 516147) (lf 7084360467899201519662) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 6493920521460625080328) (lf 1827019) (lf 1827019)) (lf 1024113)) (node (node (lf 125906229502117) (lf 136347495546947) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 8855401024664405458996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 8707691942095406694412) (lf 7315693605) (lf 7315693605)) (lf 3457325))) (node (node (node (lf 1105927) (lf 3473789) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715651750) (lf 123151745400848) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028331806791) (lf 1080973869248528456) (lf 61028331806791) (lf 61028331806791)) (node (lf 9298240007367613317292) (lf 7674737329858134196246) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 95668115988618) (lf 1134993975838007326) (lf 95668115988618) (lf 95668115988618)) (node (lf 34638441930791) (lf 9298167906335885885470) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098999269653364884) (lf 1130511267736879112) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298262528114529304756) (lf 7674737355146901635140) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3825377289) (lf 954868679756505152) (lf 3825377289) (lf 3825377289)) (node (lf 4094074925) (lf 9150449847353957941294) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 6789194527430081380360) (lf 14832804045) (lf 14832804045)) (lf 8121098305)) (node (node (lf 12416508069) (lf 1117010366271782998) (lf 12416508069) (lf 12416508069)) (node (lf 98531217785703672605851654) (lf 900819986267308086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927719) (lf 8781325797102559870990) (lf 7449927719) (lf 7449927719)) (lf 3359035))) (node (node (node (lf 11208351879) (lf 109955995164688) (lf 11208351879) (lf 11208351879)) (node (lf 11216124835161333678124) (lf 1117024657037197328) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53331750412361) (lf 1080976068271784012) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407344877742) (lf 9076590807967389319204) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10035389090457605750792) (lf 819750800632234030) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 135802102669479) (lf 7379562415175108132908) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917328870719638) (lf 1130512369932877872) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 135805995245751) (lf 9076897092324469669996) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10551960965571011592206) (lf 918844288233209928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 8265096203806836424750) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 8781532959386884407304) (lf 15101321431) (lf 15101321431)) (lf 3227913)) (node (node (lf 3154485291) (lf 1117024662070427760) (lf 3154485291) (lf 3154485291)) (node (lf 5436416069) (lf 8855401025763917086774) (lf 5436416069) (lf 5436416069)) (node (lf 1974503) (lf 9076590795872761413646) (lf 1974503) (lf 1974503)) (lf 3293509)))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307602444) (lf 1080959575597105168) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15772246155) (lf 8265060184905422045248) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 7305649324896429572116) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 909820592747806859) (lf 138549404860432) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 16308936883) (lf 864777995108745246) (lf 16308936883) (lf 16308936883)) (node (lf 131955422757064) (lf 1135024762163740750) (lf 131955422757064) (lf 131955422757064)) (node (lf 16443662547) (lf 8781587019075087368230) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295670933) (lf 1008905283517022260) (lf 14295670933) (lf 14295670933)) (node (lf 8120705081) (lf 8855392013067104190508) (lf 8120705081) (lf 8120705081)) (node (lf 778333) (lf 7674476113383164837896) (lf 778333) (lf 778333)) (lf 2056427)) (node (node (lf 1400995) (lf 1080976071694614604) (lf 1400995) (lf 1400995)) (node (lf 869299194305118384) (lf 8855301945472603127860) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925351) (lf 6493929530858903093260) (lf 1925351) (lf 1925351)) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060943) (lf 1080969471201902608) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323589) (lf 8855401031261475225664) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091597) (lf 6789194535126662774806) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 25840603766799) (lf 963857187447791646) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322573461) (lf 1116979577060179998) (lf 134702322573461) (lf 134702322573461)) (node (lf 7852433477) (lf 9150593984532266614870) (lf 7852433477) (lf 7852433477)) (node (lf 139104933028069) (lf 8781541988576371720240) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 819742003734659206) (lf 1135007172595253302) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548467) (lf 9297969756748374245422) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 8707529810309797806088) (lf 2056395) (lf 2056395)) (lf 991329)) (node (node (lf 10847144912193109418018) (lf 963886879429279828) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 112713432342661) (lf 9150593965840568942644) (lf 112713432342661) (lf 112713432342661)) (node (lf 1941733) (lf 8707800028486463782924) (lf 1941733) (lf 1941733)) (lf 3457327))) (node (node (node (lf 1543626759) (lf 3441023) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959233624260750) (lf 963886874261880848) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197523471) (lf 9150539933640156676168) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 6494001601647080685604) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 26939175854093) (lf 864785697394393132) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424633159703) (lf 7084333445201925619756) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 1130538755527983112) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 8781587035567761784900) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261038683465875464) (lf 1008911876090257472) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12953559213) (lf 8265042160611307880494) (lf 12953559213) (lf 12953559213)) (node (lf 1810637) (lf 8707655911099364409352) (lf 1810637) (lf 1810637)) (lf 3195139)) (node (node (lf 1450151) (lf 1080987063388209187) (lf 1450151) (lf 1450151)) (node (lf 118210990497927) (lf 8855337975369133785142) (lf 118210990497927) (lf 118210990497927)) (node (lf 1958119) (lf 6789140487533087719438) (lf 1958119) (lf 1958119)) (lf 3506491))) (node (node (node (lf 13356032135) (lf 112163272884240) (lf 13356032135) (lf 13356032135)) (node (lf 106114751783085) (lf 8264916051025648255006) (lf 106114751783085) (lf 106114751783085)) (node (lf 62127843434513) (lf 8855392030659290234956) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194609) (lf 7674728330355460833316) (lf 7584194609) (lf 7584194609))) (node (node (lf 10134659219) (lf 107214061289518) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 7896071249239915102252) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 1130512370469748792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1117028513516011702)) (node (node (lf 10671546511) (lf 963880282359513160) (lf 10671546511) (lf 10671546511)) (node (lf 516151) (lf 8265105211006091182126) (lf 516151) (lf 516151)) (node (lf 6510321745) (lf 8707754990291166740488) (lf 6510321745) (lf 6510321745)) (lf 3195149)) (node (node (lf 15772000427) (lf 1135043453861691459) (lf 15772000427) (lf 15772000427)) (node (lf 13490512069) (lf 9150593966940080570422) (lf 13490512069) (lf 13490512069)) (node (lf 16712081637) (lf 9002839848374808018958) (lf 16712081637) (lf 16712081637)) (lf 3260743)))) (node (node (node (node (lf 1335435) (lf 3359067) (lf 1335435) (lf 1335435)) (node (lf 130304812884133) (lf 864791188308672528) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 954868679756595264) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 7305739396888977145876) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42334217707533) (lf 783715955963707422) (lf 42334217707533) (lf 42334217707533)) (node (lf 8929043885775664726162) (lf 8855301933377975222302) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728595) (lf 1117024657037197390) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 7674674293757002055728) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838659603) (lf 1080971125033140276) (lf 5838659603) (lf 5838659603)) (node (lf 16711622839) (lf 9150548925446248644652) (lf 16711622839) (lf 16711622839)) (node (lf 778267) (lf 6493893499862860808200) (lf 778267) (lf 778267)) (lf 1139548161054703836)) (node (node (lf 55528894341157) (lf 116559171977294) (lf 55528894341157) (lf 55528894341157)) (node (lf 680003) (lf 8855337974269622157364) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 7674584201973245181964) (lf 1990891) (lf 1990891)) (lf 3326245))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 91277957943850287122137102) (lf 1008916274136809488) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121509793800333) (lf 9150593972437638709312) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590573) (lf 8707655918795945803798) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 81604190059559036492267526) (lf 1008913529518686238) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 6936804533563976614036) (lf 9150539910550412492830) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470319301) (lf 9298276023513268551766) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641074869) (lf 8781587024572645507120) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 963870386419851398) (lf 900825483422752832) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564843) (lf 9150404811357684154414) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 7674521149379438624776) (lf 6510321741) (lf 6510321741)) (lf 794689)) (node (node (lf 11745419399) (lf 1080980469741125716) (lf 11745419399) (lf 11745419399)) (node (lf 7822338331541218279556) (lf 9298276004821570879540) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 6789068429939049660430) (lf 16443613413) (lf 16443613413)) (lf 3244337))) (node (node (node (lf 4764917767) (lf 89620801110032) (lf 4764917767) (lf 4764917767)) (node (lf 62125695688749) (lf 1135023662652096528) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364644900102929465358) (lf 9298122893429356281928) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 7674593222366639472676) (lf 7449731119) (lf 7449731119))) (node (node (lf 44533509398543) (lf 1008900880973979692) (lf 44533509398543) (lf 44533509398543)) (node (lf 93696104703966975552176150) (lf 8264925065921484406828) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426780905495) (lf 1130504671069667342) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986798679) (lf 8781587036667273412678) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220749) (lf 1080971125838446656) (lf 1220749) (lf 1220749)) (node (lf 1548469) (lf 918829986730311726) (lf 1548469) (lf 1548469)) (node (lf 794719) (lf 7305739390291907379208) (lf 794719) (lf 794719)) (lf 3350935)) (node (node (lf 1450149) (lf 1117015863829921888) (lf 1450149) (lf 1450149)) (node (lf 8486466154191170060422) (lf 1008906378532208694) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 8781388847497343172622) (lf 16577847527) (lf 16577847527)) (lf 3408193))) (node (node (node (lf 4899086345) (lf 116559171977232) (lf 4899086345) (lf 4899086345)) (node (lf 132504104607919) (lf 8264925058224903012382) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843418129) (lf 9150548943038434689100) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192107217) (lf 8707800041680603316260) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161207443) (lf 1080959579020197934) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 9298023798844391161900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794711) (lf 1130512371275055172) (lf 794711) (lf 794711)) (lf 2039929)) (node (node (lf 14966579343) (lf 1080973874818842696) (lf 14966579343) (lf 14966579343)) (node (lf 12953575607) (lf 8855446057362144362542) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095056) (lf 8707800026287440527368) (lf 123709958095056) (lf 123709958095056)) (lf 3375377)) (node (node (lf 1417261) (lf 1008893184392282128) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 9298276005921082507318) (lf 13490512009) (lf 13490512009)) (node (lf 1876169) (lf 8781541969884674048014) (lf 1876169) (lf 1876169)) (lf 3391821))))))
set_option maxRecDepth 524288 in
private def p25644 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2047c8876d0ee61dc442387db104e20b43fd87a707a23fcc0dc822f10723a1436e858b0c16196c74086698cfa175c33448398baa06440dc822f073620e27f2c4d71fab0b2c09e4f8d8d2a1bd241cc5d91fd2167c348858b0cb63a0433e866885ef1be417b8e32875f39fc7f283a31fc6397c02981551ce6139c3b6884710723f541d7870f0e223a1474186930e361aac25984b7097639dc7c68e18875f1db442387eb075d3f563b688470fd61bfc1d7cfff1e8e0fdc73b839900620ec41d784f509721bec259841f1d0638647428d9f05760b5c0218faf1c65339611a8e668df70e6437d44e78bb60e8c67280810296054401480311faa38cc70c8e7707ee16ec1e183c107be1294263843309ce14e27ffc05303221db43b88847104e1fac3d381bb0b12174c7428f4707ee39dc37dc031076213d425c86fb1d060aec70c4f8d87ee16ec7c64ffd83f60d227fdc5db07460f7c37c83f70d2a39dc7fa8e829ff339dc7fbc3f707b93fd601884f48df700c41d884f509663a0c2dc86fa9fe706442ea81ba9fe30e3c1394fed82ee37727f2cfe50e1239cc7f681d91cbd3fb673d87f31fc21c247398fed1fdf07947334fed8e1239cc17885d5032201541cd81510a0638641e88f2d0ff205dc4138ddd0f4e3fae11981b89fd30e6c0c885d503760f4416584d70df13f9673f8fdf1fca1fce73d80551d0a17443f988450ed63f9e01680809fcb1c3c521860503ca29bc33b8e669fc707647ef4fe1829638ca7efc1551ce517461cd85d109b20f427eec8190fe9001e0a48e32800b209c3d340038b3e19ba000c0731cbe01d473d85d500da37740018001000a001c1198fcd037205ac3d487db0ff60f4426b84d902760bc4742402d805a38640af8fd49fb708d40dc44f5873216c425b83b089e713cc29684f49e6701dc7994fd9894a13c27ebc6950b8a16a23f3c3a10fcd3f56017802b1b3d3f4e2e884df07a13f460bd8fb485ff209c3b842fd85fa0cf417f4fcf80763eaa7e6c191046606e405f8fcb8f4a1df641f877c9f93003c00581368da3002c09c46cb8d2a1c3437c43d987460f62164c07107b90b161648337058904fe20085bb0c1104ee09f80170275193e36885910d95192e327858f0c953f1e42787af906e1eba7e2c1ef04793f0e2e481b09f83130429c4fbf8c1e199a7dec6950d913eee34a85c50d913ee604f8db69f6f0e1417c4fb581ee04e27d9c4770176195c7024fb188ee121c23f8c6c8347063c01a820d03453ebe07b81188587045c1614fad811603227d5c08b01651bee34a86cc8def1bdc2cc86fa839706542f381ca88530e042144fa98742151c2a483c49f4f21743ecc3330fd21f6242bc2dd10ae1f3642187cc8d3f129c34f4fa5908e20e27d1c08b01953e860cb81f5004d3e4602a8f909f3f0b4c0dd4f9d8baa0f3e1cd83ce9f370e6c03083d09f331e6c41dc83310753e5e14983489f2b06542f185a89f2719ac3b5479981021e64423876c8f7f20fc3df47bd908a1ef2408cf8910213e461cd83cf01021fcc422876a9ec7005c7b14f8f83e6093240bc843102d3e3602583c29f170e641d743cb87360f2a7c4c8450fe53e1e0c781a29f0b019c0434f838bae18227c0c7150d2e14e27bfc6c50e453df623e80ec9ef7153c1da84449ef305641ba812102e13dde0ac8379017a05ca28cc6c10d6616a2214c1f304ee094a211c4230a3210a27bac72f0e5a33027b9c72f15953dc67b88c3d0e5e31027b8c73d0e66330a392c5550e493dbe38987230e4a1a542df85a89edb012c1df475980121d643ab4f6b8c2a10627b4c08f085e02ca3c4c8430f1113162dd83bc897f12fc26285389ecf05dc7b2c1391ec700740654f618a9a06327afc29b06913d7614982fa9eb705dc064801d02713d6607b813c9eaf129429c4f5587ee3d1a7a9c3f51e853d462e4804d07813d3e0bb8137003a03227a6c8470f313d2e0bb80ce9e930fec7a3c5db1e85216607c83488f3f05dc42c475f8ebe1e7a40ec83310393d1604980ca87b70e8c1ed4f4387460f72799c3a31e653d0639d873116553cfe0d480269e7b00740a04f3b87020e5a79cc45b1e6f1d8c3c848598196007409b480d90b2203279ac60f0cc93cce2f483dc9e6306540e54f2f81fa04da796c0f7026d3cae08a810f004d3ca60f982529e4f153c26643e187460f82792c3a30bd20f823bcc83f0ef1202642988089e473c8c661863b164d3c8e31b864316453c8638987249033211c3f547638ec620323d6c84d0f591d863b088188fdf09ec1cb479d8fde209c3ce481b8fd6211c40d4f1f8ec21f3416e4f1d83e6093a78dc5d90c113c660f986410356089278bc5990b3e199278ac58d0b1e1992789c5df0de920d63b188349e230cac16e4f0f86020d0c12b4f0d832e06641a44f0b83e608a2784c06d01951e163b1878301d91d963b287849e0f069c1ae82229e0b0acc3ef87c3909a1f0a781c3a5074e14e2780c07507b93bfe1498efd83e60d741a4482b851a0b723f3c5c5078519b63cb866b908a1e82068c66b0b2e19b2067c0cf002a03423b3c7670fcd1eee3b387ba8eab1d54415858a90b320dc42c4efb847a3be642c87b7906e1eda3d9c8530f653bde25284ce909721344254ef58fba1e2e429878a8f2720a43c9485190a62142779c35d044919ce6db8da90ce636e2778c4130885) (q (ReplayFast.packedGroup 6 0x21367f48e151b7a384c423cfed0baa08cc41b48439e2e1bca420cf151f0520fe2eb8f34906f1fec3d481b890670fbc1f58e7490633c0c73d482f8a263a0a414c06d1e9d209e0368f5a8f3f01b43cf48258e2e14e221cc3a10871208e0298f9e90430e847eb477180c21dc22c2c0610b0920163898f7e82db05640b6417382b205ca0d0c18f034106960c781a4875b0e641d643b387320eca0bac15902e905c60ac817082df05640b741b5832206d21e8c39b07a106e60c881b8836f06440db47e984ea3c621e6c39b07990f4e1cd83d28f2b1fa43ca47db905220123aec7db0eb91dce3ed87728013209c00447f9904e1fe2401c83710051e0e41b878280c7210c03147c590861f123e8c84d0fa11d6e426875a81eb213407a47ff909a1ffa3e9c8530fa51f2642987c8903f20cc4204813907e204a3bbc8470eed162e418858a8faf20bc2c54525904a14923eac8230a491f4e40f85248fa3208429243338fae0cca3c3c7d306651da63ea83328eb71f4419940f58f0e03d2031c76900c500263ad80088ebb1d740044fed8baa018422883ce9fd701847f942f787da0bda164c3a305913f0e0c98fc28d3f1c5434f41a38b5e068a7cec0611f393dae1d28f6a8e4b1c4c3924f778ad63dda7b6c3a11ed913161d084c483fb065c0fe4419874a10620d8c19303610efe1d083be878b0e841e246178e2e185a391c7130e451c8638987208e3f1c4c38f43df87460f7a14fc199053d12c61d384b08e4f1c4c39343c187420f021dec3a107793d461d08f509fd3016c0308dd2887310e41e04fe786860cfc17d4fe382663f860de80ce8d971294276422d85e21b2a113c227067208b27efc3f91e853f6e03580869fa701ac7a14fcd8bc23d0a7e0c60f0c893d9e0b5818c8cb7170432d4eff870a3bfa7b2c2a102311ea63ed87a89e4b00f47c242e385c60d22780c065010d3a1600680cc9a8f019c7b3470d8e1a351a740c39b1d0939ee7c0853901fe12c273bc4c71f810ec61cc83b0837706440dd4e7386c20d22733c0d50101397e0c88fda9c3301c41f04d478d2a17147fc47a184360d221eec0771e4900063d085db074600041f18e1907ba351a2d5c4e50b5538ce3d4858b0fb620c270cc7a10bb60e8c00083e302963c04719461b8c361aaa1eec06b07b91e8672f8d4703d2397c6a38e731c321e8272fce7b07da00023d0c7a11cf537761f180868f4300041f183e71cee0fb43d08d469b3f0644740484583f209323e7c17702711e860208086800f214c3e783328003001c000806b1a8e01d47f0460b8bb6182a000c0071b3e07a40038e7b1cce397c2ea8d471b3e3d947f7806d1bba013c06d8f9f0f4221143b5800101013e7e0c88fea9ecb3f846a34f3d8d2a1bca733c1d91b3f367c7398e1980ce05347194d9f9ce605546a3458585a23fca003c0071a8e1fac2c280071a8e07a473d8e731e7a38cc1cd81db03ce397c733819100c2175470c8d9f07a21fe441387a71fe606e416582331fda3cb26cfc4d71f6a399c0bb8ddd01ae057c6cf4e199ce6054c70c4f3d80be0e6c0ed8e5f0baa0b447f987a90fb61fec742c4db07a116160038d470b0a1fae1d185db07fe0f7226ac6ed05f91346268852909a9160e2c186e28ba301842e8475786ae088a2c2c0071a8e07a42c243c387420f0a2c2ce7b1ce6076c0f38e5f1cce01842ea814d02a638cc70c815f1b3e1d5c6ee81770fd63cb42c287f89d071754030839b061e140c7f9800507a11d5e2ea806103220e6c119808903723f343d187a902d6211c3ed87570ff60f4426b8fb502723864079803300113a060dc82730f7b1ef43d045878076021a003c587000d39fe79e80c88cb70e84023865a8ba31744002883983223e7a2c3c8391b3e03842c348399072377406d858690731b747f047f382ee032a3f5c39b07a2135c7b2477187360b5c7e98ff3000b00143fc46dd82ee3e8a32dc4410781182e2dd88388b57138c29c45879cce07947ef4585904e0b2c30544e7845e0332016c17f0195001e01685870b02161473f80071d0a3f8c72f805309ce1fca003c6dd000d161600385ab1d061c447ef42f780aa1742003c5870b020bdc2c280071d0a3f8c72f805309cf139c3b888270f4e06ec0dc82d30cb639ca275c6990691001e2c082f70b0a161c7f18e5f00a6139c3b68771108e209c3f587a7037606e4165865b1ff639cc27580068b0b161473d82f71fc6397c0aa8e7300aa07947338fe70b0e16043b888270f4e06e411782351d0219f47df42f79cfe16b473b83a105ee176c7fb42f79cf60bdc2c2c5d90fe50bde02a8e7f0b563a0c7f387730fb61fec2e88e850d2a16142c087730ee21f6c41387fb0f4e0f447f484d709b60bdc72f482d908e20b42c54ff989921bee15d86cc875f022c066402d875e00b42ed86fb02aa39cc3878e8503b2397c0c880530ba6139c3b888270f4e06ec0dc814b02a20b2c1178e331c323cb40bb8ddd046608e47338e810d123efa37dc6fb1d0a055473981d91cbe064402985d309ce1dc441387a70372196e32d822f0bb6079473382351f7e3a027cfc5d31f3d339630786488df7176c1d18fe31cbe014c273876d108e1fac0aa8e730df63fe241cc3f70c1100b61d78fe31cbe00b43f986dd8e1e3f7a32dc67d0d123394740460b8f4e3fca016ce7b005a17540c880550736) (ReplayFast.packedGroup 6 0x3f462cf858f0d99399e01580511ccd3bb602683c29cb7052c72a4dc59caa1dd601f814b1b0d02fe01f8d871f263b043ba80bf0fe703846dd808b02963954229c06d0fe50bfe2dd8401087102fe01f8d87017e3b941f68eed017e3b942e6803f1b0e01547c98ec108a63b6c2dd8e5b1d3208d46e281b91dd21e9c20082ff087202040158dba9cb7114c76d8eed017e3b942e6803f1b0e01547c981d31d0e396c0178fd11dd1396e2dd8401087236ec760803f1b0e3a1c01780810eda3d34103879d034216cc0ec8eef1d9a0aac71584558096396a21cc0470871114e77680bf1dca173401f8d8700aa3e4c7608d0300623e44040845308aa113c3b6876b10323d343358f8910460f4474c81d31d0e16d43ce83b11f1615042508fff884a200c3ea40bf807e361c05f8ffb80a63d567408e98817f3d943ba8f4f1dd201c401f8d871ff602fc0188f551db53fee01f83f31b0d02fe7c98ec11dda1dd47a78ee900e200fc6c380810eda1dac40c866b10463a6405f8ff782be36ea05fcf4707ee3b6c05f81d31d0d397e2dd8e309047173c72f47759f263b04776803f1b0e38247eb8ecd0eea19ac41181d91d311dd67eb8ecd1fe600fc6c38f931d82036c028876b0eea02047c18dbb01123d947c18dbb07c600fc6c38ff71ff30fc476d4ff79fe616ec02581e107823a1c20d820701453e0e78c8f829fe700fc6c3802f03c23a1a7f7c0771ea9208e2e788229fdb01d47a34fe9807e0fb46c34fe59d9a3f5e01f81551b0d3f562da8f8a9e9f176c7a74f5b8b9e00ac06a8f5a817f16d405f4f4b9e9639527e8c44f1f213f2e20986169f2700fc6c381e51ce13e0e0af8e2a9eff05dc0368fa29ecb3c647154f5b847202047c981b89e9f0fec1644f19807e05446c34e81807e361c0ec8e7182aa3b3272ecf491dd138c61fb83c09c5b3a14043479d806a081c7c3477b80ba0b440dd44e78a4e13c201fc1e71d8200fc77281e31d0e139c0148041007a00ec76d8e2b1b760f9c25c82070f39139e71880671bba38c401f8ee503c63a1c03384e70b6a3972273ce8709ce39c47408edb01ee00e4715877b0fe21d7c0d282ab1c59139e74382a109cd1dee25c83b089cf019c0f38ec1010e076c20384051d323ba476d80610baa1dec01c8e09034a139c3cb4e8180ce3a043d187f503b63a6403085d51fd63f941e84e8180ce20647408e5d9cba3b6a740c039076212cc25c81191c5539c60338e5d880a021a273cf8909ce135c1e8403f9c62019c0f38ec11cba00a4020803f007a00ec76d8e871c5636ec25c82071e8e0f8c3ce4e5d9c620ffc7c24e5989b60fac1e8479d8b6a3e1c3ce83b09c6339540a68e2d83d23b3270bc33f04511fae03587ea9baf007408c4dd387fa021a1d7c245075d113601c83b1034a12cc7b24447888e14ac22644e78cd6139c7f5801d1fa937162ea8061046a113c2c444e78baa018433584e7037136f637e84af0d36040a51ec6af0b5100ce0ed80328437086c426c6131085211e0fd85a8908b137437144c989920f12421c08d03f920de2ef8842906715c42bf41b58a9215fa088c54b0e3d02162f083e0806700cc1f180850106181c1ff81e70c0a07a408881b50e1239620dac1b50e12375a0dac001036a1dec3848e70836b1c247304111800204446e98e571cba037c2288a52822300040da8dd71bb63fa4088814d1b8904462ea8dd50002044416581bb10a61e9c3fc83d10cf229bc23a846d02a613ec6608c871b7a32bc7e8854f0afd06d60da80df04661dec44a8891143239c441b814d1c6203dc7da813d004e0e1c42241b59cca398422881b510a638bc165813d01ee054c426477b80b2211a0dac4511e31044609e80f702a636f2019c1db0065015e0888102806720cc01980571c2e376c6e985d51b8a01740f48dd71d02161202bc833006600040f381e900ae114471681b51cae037c51e41b580b61dec78c8e6080af07a470b8e311cba3994738805701be06d2002c1bb000a0f42740c7a70ff23a0279ec335060106d616881b49bb301046ccc5bb078106d673282330cf20e3c0da483383d2000401988331b3205346ec4833906601047ed4e2d80b638b43bd8e2e9e330b444294f0f8a5a15fa741c5d90e163cf273dcfdd07a120ce70b88329cb713243f34e1780d60f6a6ecc3eb1ce136661f58e30882b105404b43e5870a3c3a0eac3430601030600487a6817f10747c5403380ce3e14007813d059604e40b580c107b600f401d800103ce076c0f48033017e114442681531bad02fe6ed8d9d1cca397406f80be8067076c0f38f8500ce003c09e82cb01820f6c01e803b000200cc42981d51ba500ce6ed8d9d01b200ca060c06707b63e1401d8041001e000409c813d02d60b2c1f2806703ce076c060847308a2367472e8e65017f022402c8233017d0f966ed83e51bb1030606080c381be03646cd40c181820f947318e5b0baa030a0eaca3d01be03646cd81d51b31384e04784331ed5030e02c823303723f2c06148539f3a09ce0028fea836b09cc3de81b48efb16dc30440bf817e3f2c0da40c19bb636740448e5d1cca08cc02c8033018203dc3be813d0f4a0b2c0da483782a6385a3bdc5d50466162641b8f9c81e717041e040339cca376c72e8e171b3a0644119805900660224060877b0efa1e940da81b90596162409e80f30eb1))) (q (q (ReplayFast.packedGroup 6 0x2834503825f146d283612d8263141928165028a1704d228427eec0491fb940462f08664a01f01541e84f958c1e3e52806c5c1200310dc1e04ffb8d721c8a051c681092d022604480d701453fe6595873315f509c611a85cf00a609c43de81b8900b048c0b746338aa20d8440246278c4e18cc2d44ff786ce15647aa8f210d5e3e727f9c7170c2a14e27f8c12d0262009a7f4c48f0c6e155425283b50bda132c77885189fcb12942664fdd857a09527ebc1f904a53e9e1d083a508853e7631886250b511b0e35a86c30b513e4e2cc858d0d993e4620485db07c13e0e0b48455088d085e299852f09e1084e10b832d04253d9613e8f649efb154c35c8f549ecb06f41284f5586ce1c8a7a5d0050a7139762ac8e5c8b8f0d3412d8f4a84ab171c0d8425184aa0cfc1284f4b83de085278cc63708853bee0de82fc9ddf02f4774c65f04790b3e0f682ce9007200c3c84ee58a963c8276dc65f1df61caa766c4ad02053b061ad8f209d33026410742ab847a0aac22f47bf8b7e1efc32447f38d361fca743c23d1d031e4c3dc4e7f837a093a739c5c70b861c9a738c6230a8a1c7272ec3671e41396e3d687c31cb5080619882010561109620684249cb7085419882b29cab1aec3914ce58b7e3392715c6350c5216a2682c3651a09384e29784489c13152c3914dc5881a10826ddc2dd1b0f1f343c74d058a961e62681c5c50781203625284ee8fab1cc43968c608f77103422f47998c723c823bbcf3708bd1136370828d08991dae2f283d88983130422c46dd8dae1b8465d45ff867e089227ac51d08491306406872a889b3e9c39543af851a001a167c1b3049d0aae3dd880e83bb106429c41d79ea2089c0c0c04b01e5034e0de824c817f01d41ed4051813e02dc12e81731efa010e3c18790807f02fc02881dd098e3b9401f85d51ea900fe01f8d871cb61b742ff87d5017e01440ee84c71dca382405a86511a0601b4155876d0ed63d343358f87034a010c1a78ec103ae07941d78e991d9a36ec7f581b9054608141678768808702fc02881dd098e3b94155876b0cd61e643b68f4d10323c6471580f700da1b743bb85ff0faa382401f8d871a0a13d46dd808b0086034c0c0844d008616ec70984c08dbb3c6471585ff03ba16d42d98edb08aa3bba155c7770bfe1f54704803f1b0e02047c98ec10dba038407385b51b760aac77446dd80a201b42ff87d51c1200fc6c384f50dba36ea3bbc0bf00a207742638fe91dc9130673b83c283bb07742008ee907c63824028803f1b0e13043ea80810296038c72a8dbb00da1dda3eac03f1b0e3fcc73844c183ba0fdc772876b0cd61e647c484011dd20f8c70480511fae3b340ec8e990baa3fac72c84c08f33382402880bf045e092c74c877b8baa06e23bac6cd0d8e0a4c73944c187a2130472a42458fa6205425e41dd817e01440ee8ec1048a07947668051007e361c0a48f4a83bb01443ea8dc5007e361c70483e31db600c40ee8e870b6a13d43bb8dba89eb1e74070879883bb3b6c27a8ee5007e361c01883e31c1201440e981e103ba3a64766876b0baa19ac7c4877b037206ec1e88e55045e130616584d7098113d601f8d8700620f8c70487750eda20647a684f50bff3a1c0f08fe489eb00fc6c3803107c613d477786050c0e17fc05f85b5034a0ec415084b31e2e1b32704c03f1ff6361a3bac03f1b0e02043ba80e11b751fce07c829e898305dc0368e7e83bb014401f8d87010207743f98ec083bb014401f8d8703ba07347668e990292053c72a8e2b00da13023eac06d1b891dd602880710eea39543bbc6dd00a11da611e87b70ed1160623b847f1f39131e0388fcc898303dc2ea803f1b0e014c02881770f9e3cb4002c4d705960012050c7630fa901467408e99007e361c70480511f06130476d8031098e02043b5866b0b023e7c76081e5014116060508f83007e361c704805109823b6c01884c701021db47a68f650b02078474381e51d821e747fb40a19f0600fc6c38e0900a2130476d8031098e02043b688191eca3a0474c8fdd014216042ea8f8b1dca01d40af8dbb083a3972050c0a11f0600fc6c38e0900a2130476d8031098e02043b5866b0eda3d347408e99017e3e7c0dc8ec1045e1ddc7c84fdda0023b327c8c6831fb91efe2cf86cc8eef3e0c01f8d871c1201442608edb0062131c040876b0cd63a0474c85810b6a3e7c74381df1d8102867668f83007e361c704805109823b6c01884c701021dbc3df876d0eee3d9405f815f031636ec04480a10836107477484990d0a3fc476044c79c1200fc6c380d5098d3e0e01f8d8709823fe2733c0071c631eac10a44c18982131e7c18dba8983382401f8d8701aa00ac7408e9909823b942ea83ed098e100477484511f21131e7b2803f1b0e130477283ed0b76382406a80890056012c1e0841b1cce1db43bb80a0898316ec7b280bf0bae012c1fb83c30982131c2978f4707b201d427844c79eca16ec02583f70786131c71880bf0bae026468284491cee1a041ec856f093510fe023843f07810aae17f8eda83430aac0d04ff18ce23a0474c8e0904663fc27eec28903be07fc7c38e869f3b3e2c7ee8f9c9ddb1724776413f8d0204fa226cedb0b6a1132805c34920131a6414f50078b9201341e25005811e3daa801c1fd0691400672a803f0292361a07dc0fb0961) (ReplayFast.packedGroup 6 0xad43d08168a1b70e0413b8396a1ab166c2d08664a19f2fd439a8bf6852f1cd45c0423f959606be39a8acc80df01bc0d790e480df43540d790db047e0a5c03741af80de0e4c03781af052f0cfc19e835d034e0a5a0d7c39500df433c86a90ef12aa256403781af219e3dc2877c27500dd06be0f9835d034e06bc11250e797ee1b545f650cf80de09dc1ae8321072d390614982f883871cb45c0406fa1aa070c03790db047f0c9429b41c3864201ba0d6ce410e3638fa086cd5b0e36355a037d0e721aa0d74877895912aa06b40d3806f0526070c15f8113021901be877818d21aa43bc5a58bc706e606b40d990db0bba3cc40378073030615cc6118c350dc208fc1328c3d0c0614da0d6d0d521de433c5e3818d05260be44aa89590359433e86a90ef1696439c0d381eb031a433c86a895512b20434032808300d6019c0c18c090ae6308c61a80bb0792049c6e5410d834e0d7408650efa1ce0d741cb506d824243ba086d06d1e0e0d0c0864d8b9a3e362c0718de881b3347c68780d91aa9430686090f580ce04da850d05f214143ce090830f21e337944148e36a1df0c3c6e450ed9bca05346e350cf834e0d7401e803b219d43ae3978b7ea1d31cbc5fa4ef98cbe326229bc72d187d08fe32f8569047e3be439541ad825e04ac1ae81ad1f42009c1a480a50a6e05dc04b41ad86ba06b408982bea1cf0a04872c2831ee141b6055906ca1c701fc60450e180ce04f286dd0d518820c8486d508b816e418c32a908b0f21437e0e4824ea0db0d740af80a520da0afa86ec65707a5436e0d390d518820a041ae83970c530cf419f8297857e057c78341af835e18a414b41cb80d2072a86ac38d21a9436684785a9207a071417d45818b6a00e42c050d5a1aa3dc20d7c635035d435e0558222a1ab180c86a423f8cbe08fa86ac7332159434e09082dca1a301fc3028c62a19f3c1c1a182bea19b02c48585087a10e3182865c5130a1632b282ac55320a943262b68f78a18f02ec862c47301dd08fe05d823ea18702e42b5902a9f333e64356504997062b3c8248bf8a1830a5407b82bea17f195474350bd94ee418c56f50bb9702418c56650b986c2426285bc7390e7a330285ac6610382093a859c6d30ca21caa858c1a7215f0a0c11350ad8e723312855c6bb1ea942a631d8226a14b11dc85250a788da3262852d059214702e43c244f588fe150427a50a1819e3792558d0311562171a84fc6391cb942767818f6ea1371e2c82c50998c6e1c9284bc1bd05f542561b79058a12714a4299844a9c27149c7095091867a0afa847c71703ee0d22831c56d20c53a661af87ad0eb640b41458e991901423630f81ef0421422e3db823ea0f341e45bf5089816241a274cc2bf0aae066c74c81688f0b1e143c84521a1120f2429084e0a11311cc1e4845aa10f11ec641508586f205ca839c0c720e5420e05b8379209942067d6800b1f55238647085a903de23f2750cea10e363a927a5c16501623d2a83fc4fb195941f618b830b17ed0b0e1af82c2a0a715143119052a0f7183c1125079816e2b2a83bc26104da2dfa162c1a7058941d61a18339108d41ce0628026a0e32fb40918a8a91c3237447085a8a0df27644ee85a89617187c58550479932411c565506d852a009a835cf7706f23a1a834c55702d1419e0df80c704a1211e786884706914196130826715bd418e05b8172a0c304a40b6505fa0be2d9c05c8a7ea0bf02dc05d8ab29deb3bd41c8505d808e0f1282dc3b50885416605c856b02e5415e13682671645415608b8168a0a7027c212c46d0849129e25384caa05b188c8165051813e03b2827c1f71f9541362b38172a0970d8c0588228a09302dc090816ca08f02e40b94daf82ca36ba822c795204d410e094856702e14106330824ea07f1c5c3098348a07b1b9c37585a8a05b027c10a4ff58fb61ec27c1c19b05160b020d7c35d04f206bc0f982248cc3198433185a89eb7155c7c1405186f201422c0c4850b0108061a7820080b301647ad4efd8aa63bf272cc279205928361308a0c900b159c40241a1806e068202fc05f1cb11f3e03687ce9f3f01647cf40f582b603d23bdc0610ef539c61f88ff4856f0d4c73840f9856e03e2264c5c509913b961ad8ee49eab15647aa4dd9880a37627e1c04d1f8540ee7a8865b044540e608a8168a06f06f47db50358dce1bac31350338a9212442bf5031869a099c1c8502f829638f277ec1170d7e133a14bd02d0b521c5414b8efca05b07043318f1ca05705cc02180eea053159c091817081a70e140695027881a15042925025867e0cd4141863b04511e0623f80ec89eb03b43bf87810f161ffc27a8172887b190c39244318aea0632197c6510d1d043615f810d1f410b36166823a85c310c421e853885bf0b8419782dea04715ac79c816e81f303e480444c980961322810c0390b6a0ec2547c123024e2a3a808c60f2021407e0058f428ebf16d43af458980c2162280ec06f1f454036200900c8b1317542c44fd5984a1ce464f4f878e6e327a3f8c6890b6e1922040c3e3010119b63368f868ebf00e47ea87f10ebe3e1a80dc56d02e5406680c8a350e7229aa80cc73f202f1cdc51c4ab18f5e1f8a53eca7d01762ac2800c38f128123de22b88f6880717040208403200119a63078668a02b320c39c8c16a0271abc3914a05940a)) (q (ReplayFast.packedGroup 6 0x31062a78f56956314dc62040d981b2362c06a80dd1b5102562868ca480df3f1c7ee81ef1c820dec78f8c6d0ab20d8404a830300de39747aa8619057605a404c8ab1187e43bc84c8f5b1f053f7678f8e41222d3f1e04a8f1f16960c948894f1f86420252636cc6d030a390478f8c41a15a310278fcc6d030a14dc720c325012931b604a83210319212e5fb872d17f120c625685389007181c04342c38d7e0b0a3bac6bf0aa6212a2f3ca7f21922cea0e1c1c3170507164018424822711b423d8c4c812b179c7aa86bb1f8e42dc78f835f0bce42647e3837102263d5435d8e5d0c3218cc2ac806f1eb60254889911503de40c43ee87df0f661eb477485c7013e31b204ac6250d6a1aec2df871321fa41f41c387751e1a07f47ce8091012a07148888e4102f620c27e3cf550d76044c61f90ef022601bc7ad8b4b15f207bc1af90991f07305c3dcc7651845179e0898f710226179c620860321591d961bd80bb0cbe15a4236840d0555179e08985e70a6f1ccc29b45e780de044c7ad8f830bce3dc40f7873318463ba43dc87651f8e431c3008c089f8f18048714f839706044c3998b4a9ee7145c8314f5ba0ca448c5a54f1f822606322f3caf90e662c9a166c1ef221d08fe23690508227044c7aa86bb030a179c11f806f059a179c88281131eaa1aec3198f1f06f607bc7ad873521fd3d6e05b8fc71d02418a78fcb231d431cd459245e786be061416681131eaa1ad435d8e5d0c661c4c03790991d42443412e8e5d06fe3c7c45d88bf159a2aac54586d71f3a027c187910b21020e547538de51e263a8c75382390bce3a2278fc37f1cba0e5405b825d1e3e43cc496892b1db53c7e4f189df1db717bc7ce4ea186f616fc53b8b25217a1e443c787930f6e1f3442d8ea106fe1dd41cb81ed04b23ba45884ea18ada02dc57581210dae0c3c39582df046a0a1c87842cd82263d5435d863316de14345c04113822606140379107059a2e0c5678e999986321612e81ef0c3f0dec05b861e859b06140898f7306be044c1668e9906f601bc88381ef04ba0d4c0ac8c8520c61e343d6875b1f064232642c1ef04ba418c3c887b719093a6608990ea9097045c77b42cd82260614166871d9ee62b3a166c06f0226441c881825d03de0dec05b871d059a330c30fd0bf20c50b3605b837b00de441c0f7825d02b20d7c1a982cd0526418c3c687910f6e08ec0d982fb0e5e3a6439681171f8e32ac37684fb19690b368838353016e0dec0f7825d02b2418c874878d0f220484166875b0f6e0a2c11d82d50c3e16fc81f86468c3f09740f7884b105237cc30f8c859dd23262425ce4b0e163dd238ec0b706f607bc12e90630f221edc11e871d0caa330a38ec37b06fe418c05b81ef04ba05641a990e902420b341ca90f08a2f1e4c19941139e3e044c1af81850a2e18644258a7f159e09740f78353050e0e5c19e82c10336084438e87aa9097145c30c8f1f02260d7c7ad8287072e0cf41b482c1033644940f790630f1a1e443d687b704220d4c7748c9c8a2f3c7c089835f030a145c4258acf050e0e5c750837f15160c3c3018acc909f15a476d484b9e3e145c89281ef06f602dc14390630f221e0c3db823d0ca21a3c301860508ca03bc03f910090931e3c3c481568a2f0974892432b90b61caa089c32b0c3244940c28f1f04ba07bc0898acf06a6145c424871d8f663ba455945178d421c742a1872d15761afc566411386be0614892806f0656186478f81ef04ba0dec35080b70a2e026404f9055050e0e5c1bf90630f1a1e4442587b7047606cc427855702d23f7408981eb0c0a4304043806521d9213e63a8c850a860d4c38e4517816e07bc12e837b0a2e418c3c8878321a203a228bc353042a1eac3d7878b109e05cc28b871c86570d7c1958099030a01bc7ad8f1f013e44a4555855702d23f74067905f050e37ae6f5820d1ba944a61439125016e0cac78f81ef1eb60d7c1bd809900de180c83187910f6e08f4328868f08ca44a43c190d101dd44a605b837b03de418c3c887b7047606cc35091290c52155c3bf81691fba07ac03d80ee9e3f01bc78f4f5ba24a01bc12e8f1f8c064462195c287224a0d7c0c28397067a0dfc301837b225a2b3c5fc9049198a3d6c090878f0dae0c3c1958f1ea25b01bc88c83531eb644ae3968acc9eb701bc350912b06f644640f7825d06be02dc314877f0f5603b4107846503360afc302815f1eb544ae88c81ef04ba44a45678bf9198a02dc1878da321023792894c2b70e5a320a892d1251705449e1be9058a24b180c0e1512384c2097457c44f5816e13d2890c1b305f5447e6628735198544760368136a23715cc0c15119964e1cb459250f7a16e43da88bc06f15f2445639c8b24a2271ce45c04ee986f602ec7744fc799820dec32a823c856f0d4c15b8fc7205944462b981330305443e32b906aa21b0a1c1cb510b872a368a884c5e70de9441e593872f16454416132825d16450b363c687910eb61edc1665103a1d62e0a880cc610e5a318a314c78b20c501be03786291ea943fe2868caaa1fb0c5c4f1462980de18a435d90fd216d18a631490fd187a01bc35d8735187d43f684f806ea1f707cc13a8224a1f30dd481550f7987e43be39a8c3c8c530d741408321072e069c190828106ba18a2872c6390bfe0e5a3d0c71306ba15647aa8e5d0576) (ReplayFast.packedGroup 6 0x1bc15482050d4204bc0d742b1820a0aca102c5bf0c92183c0fd8f8304a603e48048169001e3eaa097c06f055204bc1358ea0825f433c146837d02b20484864878d0f1e1f0c3e682dd0dae2c9464d834f025e1d6c10282b085532ed45658bf519824324146837d0dae04846dd42a5813a026c7aa86a10ab243fc15282a9056e0a5c0d7864b0b15027604d8e5d1eaa0d9c2ac871300de0dfc18d912504f6196404e865d052d19662df86cd0b3e0a6c32c465d835e192e30f81ef225902760378b7f20f22ed466083151931026e72e8f5506ce156438991311ff6027487f83270d4201bc15282a9056e192c32a858b013629dc55d8a8b069e07bc085830705661f040038ce119f203e4307865985f20d22325cb3b15be2dbc2f3834f02160c1c310c78d0f860aca04dc2a505520adc87f83270d42441432a858b072a026a2c5c61f20c60cb40f7878d162a2bac3e1810b060e0aca04dca8b060e026a17cc84d03fa05a40068dd6856f0cc41468a8b0c3e2cea152c06f176a2fd414682a4813b0d9c1bf8f55226239742df809d0c92183c77c905f019e12647d88e04855301bc5738a85190a2cc2152c06f16462dfc83c8bb515960d3c0f7837b1e46056428b409d8e263c3435785bf0c5602742cd88bf11fa2774470861e813b1c4c786809c8523013c0c282911cba3d542df855921ee18b44aa895920260a8e2f985a88523013c0c290f7030a30f44aa8e5d1eaa16fc1b38ffb00de308c3298c2d12b22e540858211187a308c23b8af9182e192424c809f0c1e38a40af8db884230d9c04ec5f31479026e751860f0be6199a027cfc11ee20d64037871d1eea44c4193804f05020e5c892836901362e0c5dc8cc317f202dc1328121060e43c204dc15900de43ac76d90e9016e418c1a8828d02420c1c3c6878f0eb61f3416c823121e1013e1ac8f7522621c74883804f1d322e0a027c72f01362c2c32583591eea44c4875837b220e07bc1a9806f1db6447c193871d02b23204027809f056e36bc1528e668137155c397804f8e3a0d647ba913121d602dc1bd910703de0d4c0378edb223e0c9c0ac89d713b6418c3c687910f5a1d6c3db828b051a0a44147823d047643a432e865903660dfc17c82fb0dda209c15490ed0546026404e809b042205a43108fb50b16013c3ae42a985160d4c66f8349211a37cc1088613055241f46fb508d8e363a0c6fb4fc1830a3dc278acf151f812c2e846861d161542368468b22a2db073c11140af835202ba809c365202545464f4915122d70d941a45169863e0bea8b3c0ff0a7145862a7844b22c211228b2c2230c1e170c322516381261062066c01d002e03328b0c3b509351ed618382dc855708f415587b50a3e1d6a8afc07f22bb18145ce43af86e60eba8adc1ed044502be057822286271a74256829e861b0c4c5ca830d17190c4e8ad830d0625456e61f8309178d456613a81bd22af0e1478e485786ee1594370812710ad200e40181eaa2ab1c5414e8348a2a716742d18664a2a31694012829ea29f451c648514d86ae44c23c0c2650f013f1e64187351901187e132861e8acb15947e350d1a1a22ee221ec3650879452e3038f46a29340fc4f25139a2722ed218ec31d072d3fee2a88ffaa28f1034236845ea28b06a405782269df33be45bf865316cd3be632a8ef8a2870a041ab9124a28303540ab430d860a0c345db40c187360302189c31317ed44fe23b8458a1fb1e2c87e513d8e722eda89dc30517e944e61888c3ca26f256439e89dca26b1544391513386b644c61c0827b225f0c9c1cb512d8e6a2c9439e86b915f244a61ad8722947b155439287230c5618f451e512586fe448e18d8396a23f09ac8828b7ea22f1a9c15951158bb616a2889c3110721432e35090caa2231ae438f510f972a1cf45da510d870e4442885c6951f261bd23c3c7c50f0d440e5da91018e6a2eda87fc37b06ee2cea060c06101821dea879c37d0ada09ec1c081bd063643cc3c9885b072e0cdc19c82fb2166093a87ec7dd206143ce18d827b06fa15b47918171016a046c87980d2900b02e440250f3868640da877c36b206143b619882a3041d439e0de8fe71df605dc06950e3860e0c545fb50d18e5a2eda121c2431fcd432e0cd82b09933033c0688c990cbe37d2863c5bd044d410e1ba90429b0f04a42b382dd1b0e05c279dc27f1e75429e3e2878e9db71cbc5da4e418d7a16a23f7d0e70d6b1b5c3708cb680df01bc72087ef031a1ad47aa86bb21ed1ad67aa86b50d76397476d90a712b13b6e1b0871307123c3476d50a78e72278a3f7c32100de0e0472083610fdd3ec67d890a71901430600a800b016542fe1c087eea03715b41be81709e470df480d4ea19d423c8a823cacb0ada411a85ed0cb18a61434630508d8c463202720ce41211a01bc13e8f70a15b02cc0b4508181324202846ce4104f601ba7bacf75223d39068468e411561415e82b8af904d630f2720c3251c8142361908e40a0e341c40938121158542060828168a0a31294793c3b51e4d39068288e411ee141f62df8646a0cb01cc12850519c82180c558503f8e66255280ec253203a093a7fec0651f453f760e082509f8f1b843954f838e2e3ff27abc2471f6d3c7e252854f076a132a097c0b908ee1e146c5412b825e04ac0134e4180de0d5479d4d8b86ea4162636c3611ca9)))) (q (q (ReplayFast.packedGroup 6 0x196668b81511b29192e006800b019518a631f86b70e4103f607e869b053d1886146861f86ea361a148c56901760a422f3c551099516661b190888acb154c1b180ab207113de0398f2e865b0ddc2b2431d816e40aa17cc37b20c50b7e79b914684ab15cc7ec41af86ee15b4090884902e102761bf831c81370d6c7fd404f809e42dc04d405d86960aca027c05d00de027416f804f013a06bc02e873d04aa3d5435083671ff639741c6806f176a2fd4655834b05f2415c1968acb051a43240858620865b1abc35b862d20de07040f98bb517ea0a341b3871307120d241268f1d2012194480885df10ae03f40808cb502fe13da17cc06f176a0a341a583671ff632ac7aa86a106e20be212acf550d420d9c7fd873d04ea0dc40378bb517ea32ac591834b051a095481841c38092088a04ec05d071a070c04e430d86960d345734211853204ba04ec05d0e7a013c7aa86af0d6e06bc72e805d071a084418690570c5a0272186c06f176a0d2c1b883910fba1e2c823831f21ce1bb4741421180de2ed41a5837104b20e443ef806f070a1c4c1b38f0d1eaa09d472e8ffb1646096465589dd176a186435082110216320404f8e5a836f064471981b6835f017403781af061a0b7e39e82de861b013c7aa86a106ce3fec0d7805d0e7a41dc1b8806f176a2fd4655834b051a0be61c8825584aa1f7a16fd13b176906be02e804f035e0e340e1c06f0e7a44e20d7d07700de3d5435786b70d420d9c7fd8e5d0ab21c4c18f8371071a443c89b873d031a0d2c4ec8cab070e0e4408587df0f860acc145834921b2184c17c405d813601740e181af156215641b38e5d00de426460b8625178e30fc36b830d12aa256419486050bde1a1c0898f6f1d950b7637286e91c5509563e1810b056508c611882d88387026c02e81af038609540c68e5d06ce42643128f550ab225544ac82dd1eca03142f784191f3a05fc7c042dd9cba18947aa8c3f12aa256433185190a1a30b212ac09b00ba06bc55841c396962ac41b38e5d213218e460b8af91eb607bc3dc41af8c06026a08ec47b01e101760378359050e449430181850386426472e86190c7206bc79d830300ba2a145db8b8d17422b9c1be856d21921b5c090809f0f221e3c3c987830f9a216c16f872b0366194412880b522be03ac23d915c80bb0d6414391250c0606140e190991eaa39742df86190c7206bc79d83030e260e04037805d06fa047412a82a9a1921b5c151c78f0f9a0a5a12ac121051a05647868b2513c60d3c864878d0f1e1d6c3e681ed05b20d240d98699208104765fb86050a262f5202ec7131e1a39743128f550b7e22fc5458acd00ba07b41a48699216a16a202ece5d0c7229dc1a790991556027c14683770c323d5402e87ff0eb6146c2128ab280bb29dc1a786d7051a0ddc45e88b9045e21543e582dd05b6017408e81b30546001c28f815d0e5619442e7825103721e8c3ac8029033a09547d58cd8854729dc1a786a10f82051c15941af80de43fc0d78a8516622edc5c68ba115ce418c18786d70242027c0f7825d0f1a1e3c3d687cd1e2208520d7c2a3035e0aa215bc58b0f1906be146815921fe06bc3c6878f0f9a0a5c36b8b250b162e02154d0ff15d62cec5ee81ef04ba0d3c04f86291c610a8e53f8aab14ee07bc12e87651565070e301806f038643441ac8287224a180c0c283811e760c0c154837d054607cc152884b02420a340f9856d21921e443c787630f9a0a5c16c86d70366320c78e824d0ca202d48a38c9a85470d6414391250c0606141c08f3b05520c0c4258121051a0564864878d0f1e1f3414b82d90da61ad436b81b3164a0d3c3ad81ed049e09343cf8605098e13ca0e1c287030a180c1ac912500de43fc15181c321a20cb41548159016e418c3c687910f1e1e0c3e6884b052e0a342c591190c761b5c662860503c20d4415b875b0132456a2c5c1ef069e1d6a196c06f06b20a1c8928603030a0a8c0e190d121fe162c88c860503c2089c04c80b10659162e0e190ff04ba162c328868f03c2119415480b70c521dfc07680cf1bd5162e12e81ef055202dc743906285470d64143912521fe180c0378185072e0cfc0e190d121c60a8c88c82a50b160aa4831878f0f9a212c14b86050cfa1a1c36b90870e523b222c5c28706b20e5c19f9125030a180c1519119054a01bc0e190d121fe08a404c8605065b0aa405b90630f221e3c3c187cd10960a5c36b82b798c2421c03f80ea855344ac56742a58c76412a151c06f0386434487190ff03de09741a78ceb10960a343ad878d20921cb485d4297851a0c1c86942918cbe451a102c28d0a2d06be87f90630bcd000e2cc80028137013c148809b031904be18f9036813739747aa86a106ce1564389871900de026c140843d0c5a449409781af050216fc1c081f31e1a45441a486990b5207042eb8f1c835f01bc88190e3219e0a3487f806f05520a5c0d78fc7016e187c831832d0f1a1e443e18783056642043c0412f86ce026c14091251cba18b47aa85bf0ab244c47fd9013013a01bc097891b122e0a8a097c32721fe04bc2b682a504ca1954831908b040a1e4c42d872b05a624b449582a2854b2dbc303850b16ad081619390a0825f29fc5458265060e428204ec5f320dd026e7aa8e5d06ce156438c809b013a0a941c0827b072e0c0c03782a92202) (q (ReplayFast.packedGroup 6 0x61c4a085d1081225cc43888ad11b20df413590a48ba300844a0801b030e032c2d0859b0cca0b9c0f381db04a217444b988711f6623ca2e8c6071282174439a88948ba30b4c2a583a50316076c1d387130a7215bc2d2859b0c0e1bcc0f485a10cca25044d582e7074611dc32985d113e525061d282d30a960e9c38985390ade2734173897f0c0e140c4f7402d8b42166c16986650a960b9c2bf8571005a252c4bf897312de21c4456865308d625024a5c2d30a9615fc016856f0b42166c332859307460e84204818b1eaa397474186490c0e079c0f481db03c607fc019895f13f2252c39c89b093f30b9c1d189f919fa1d7c23586530ba33b7c77585d11d2d257e4af873913dd33f61d086531d5e19e476b4cfb83d2078c68b822293f327cc23b846b10ed27ce3298ec885a70b9c4f982d313e61cbc39a860713f127ce173897f13e61cb430389ee928302e470245e785ce179c0c589408bcf0b9c39e85e712fd33de2b784ec8bcf0b9c012801300421ccc39c8989130a152c682876b0bce0d9c08c9099215933b62b784ee99d33ad4732820d1b4d25ae398896a999f0e047c74cb18a96278e2b7857e805b006c010802c85cf0b9c1f18cb0938b1cec39f895e85cf0f8c67489c507e20fb41d083a305ce1a1c34686811da23aa476989e31abe0e8c1d081d903c23a4473a8053005e16bc104866d1045278e66787090c06143c4f149e98f46208a4e2cced05ce333c4f48cf70d0e144c4f18505138a1544760873f12c933de3018cec8bcf1ae42f349e9999e143c67b89e313d20e8467682e719f60f9c34386811ada35bc38d87291ae21c2c6b94cfb87461a1c3408d771af21c6c3948d7b0e1635f267bcccf0a1e1cb44f44cf58e6e33ce39889f899df1cec39889f28bcf0e841d385e699db0f8c674c2e7199e126a444c04f1111333e17383a10746333c66849ab93561cf44a54cd1874a0e9c6684cd7850e44ba66ac5491f4d33462be8cc98af614e2173c2e707460e846648d6907d635aa664c3ef07ce35d2173c3f105cd32c600d8013010d1ab61aa86ac967b14444f742e787460e841f983ed1d9d0b8e17382e29673183c3098252927316342cb86489073133468184ce876300e41d847f98a9644a23d3ccb10e6630ba382c73118d11a1667784d919e5162623e8c8687a73ccc1e941918cbe195462740c1832203021e9c7170bc20f4c3428664800b074c0f0800487a71c5c1a383410bc2131c126866e85ef3d8c3e740058b120012169c72f1311077e1398d9e800b0bdc0f1819303be16f46668cd105a636ec00242d3999217540308ccb068e0d041a285f30bde17642eb82fb19ae093c66a883905a608d43d38b3d16721fe426b865307a500166668cd119921c5c38a85a90e0a335c66785d500c21c5449c86f3000a1bd249ccccb06760d04303839720011c166648341068a1b4c16982fb12721c1449a49398e2624e4301872f1261333638b8715074644522c4c15505ef162467a8dbb05ee176c67b42f78b1233d46dd81e3199a0f1c0ef85d90bae33b467e8dd70f4e1fe417b458983c6333467f8cf707d233a41a383410326077c2de8ced1be617bc2fa85d7049e33ec11a858916b3194c5ac4df399da33a438b83470e2a0d042d48df3049e33ec11a858911e6194c30289009be71c4c86a86050c062624396898499ff1c5c38a8193074616f488a4b39967e1b5459c4ccf9be6333c1f68cfe9be70f9c1f88cd09baf33a467d8dd7104537ae1858c429baf33dc0308ce89b771c5c38a8193074217242d44589846a16226dcceed091a401a3dec14b1b2d1e962e28cf88d5b0c8c79d45b1896e16c435647798e163ef2195c56d06f63ddc32f879306550b3605e82cc8ed70d842a58e5489cb13943b540899f3e02243bc87a484df018411a88230f7a09ba6d7c6ed026d367e2ea8f9a9abf3b0c1f88d5e9b2b15bc4064d898a8e3c3c2654d878a9e132a68bc33f072d341e2a6816899f3151c77b4ce58c6e2122670c35b2131337e2ed83d899b336240708d1c822711f408945378e6214da661c73f216d18a61b2862899830dd48304cab869e396a226c377089932a628785091809326637684ec811b02341a44c8586de40a262ec0b72109315e06c80db01ae037c68b4c3d81ce039468349d780ea0f7a220c44113ad30c600e800f016530ae0c98c2a89530d7c82a40578952015a23cc87708f221c258ac235162930ae0cb8224982f14245184b7f84c22b625b7c5ef1e612c562e78d9e961716ec1e149b78dae1b8461c45078a1213fc61544fd9a22353c0728d6089f313e427e8507136d13e64e184f9139d110e2ab844293bb064c4ee4865878200442d44295852a219412d8862852b099c13088d080af0a5402b464d8b2a168c3264adf8a2213fc2878c5c9597003400580c893bb06540f549d98b820ef24ebc5c120b9256628885090a1e315a496c5110a122afa48dc5110a1230c247ec4ff0a22142465448e1a05e355245fcd4f02a2386a426c6b11c81212e2d285930d9921262a89110904f3d546728e5c8f73154428c87228f030a5c146858b0f950ac635082b08ebb0a342c5471d86b2448a151c37505451ad618d8321053d1a6618f81bd1fce034a33ecfc30362170c2214667860e3722168c2d11b9906a60d490d68cbb154c26642f585e20ca207ec2f501f9) (ReplayFast.packedGroup 6 0x223e0098a3c9113004c83948478026211a43bc01320e921c600990349047004c7ca4817802638aa330c0130cc12006009903c8f43004c7f8479d80263fda368c0131f391b0e0098fe88c4f004c313467380261b0a32ec0131e55195e0098fa08a33004c28c464780263dba2d4c0130b51009e00980268bcf0d544af45a59e86165c20c45a19e92002c72f459b80d63f7a2c9c7170e2616dc3224479810e00f40b4419183222d645a943a78b1a1bca1d0c4a509950b9e0b484cd099e011c2e2843307810ad60098229044a022c79f41fd801e1b42016c7370e7e306a010c8171001004e0168889002623cc49189c506ce42644b5401b8dda21f2009c02d11120ad40098cef030a166c00d8021019610a40fe42d3870209dc78e42b58c0600b44448cf5005a22b2012c2872249004e1698559005a22b415a835905ce16842c9802500263c847aa8649087605a408c81fd057642fa169c2e7005a222416983a7091e143c48242b587420ad41d3c02d11120b9c24c8cf505ce00b43008494874b0df481443a187420ad604d83a705690e861d385530b42164c1d283a10c8e112c0af865c874f00b445685530b2616941d083a70996133430181170d910ad62f3835b11ca00b444481fd04f60ad21d1c15906fa3dca173c3a305ce00b4444847919c2262223cc2e7074a0e8422185a10b26191c23c83a505ce0e8422185a10b26191c01681fd04f60e9417383a1088616842c9864711ca1e841ac802d11120ad40fe447986b600b443b42b5a24a0ad21d1c673005a22241738ce1123d0b9e01688890cae11e41d0888f05ce3b541d18edd0cae1e740ed88708f3b223c17383a11daa236400085b50b363b9c1d18edd1d2a018447481e71d7a08d441187a31e9a1e746db8fcf1c06094447b48e98742223c1738ed507463b7432b887091b3223c17383a31dba0e8476a865703c621c66bf83e910e10b9e01688890b42164c324865705ce1cdc301898490e325bc46c8013004202cc7dc8870911f18642cd888f0d1e195c339c02d0ce62222447c657005a2224143867385ce223a32bc02d1112195c302860707420e8c20481e3000216842c986490b36004c01081e701662cf4339897f0a2223a24bfc20d040e3af232bc02d0cae2222472c713005a2224472897f1313180467a497f8e260b4a472c2e70e2600b448288888ba30d1c472459b8b3600b4444459b8b3617444bf90d492d70094009802112d525fe0128013004223cc491896b86ce1564855909f1ff60464856459b8b42166c33790d506b244c4668447988f211f4241896e92cb156435c8935823205a2498cef51909248e39f873712c9174686a868121aa174448fc7370c0633ca482c731131124061ac913091e71cfc4b548e5800a0892465c005068e0cec13b8224918b09dc667488f8e7625fa43ec31f1df521de89881fc9097181404347a18aae3c0a32bc657131e11d443b465788fa11a443e42b5830a0e0401285a504f60e5c19086b5069207b415a88c5126227bc48f851786ea0aa215ac55b0e9a23a4465893512460a4e0ac83751ef2086e146834f0a2d07f64568889043610f40c28293056a195c0fe874d120907f601085a1087a07f41b387130b26009400985a50f41195e10d843d052600842d081fd06ce1c4c2c980250026169432b87a1a15606c414f8349064e0e5466a4657915a086c21e8889030a0a4c15a86570e9a23a232bc8ad043610f4444818505260ad442588ad043610f4444818505260ad412f82cd0f410ad600d8021019216840fe85e70ab600944628931111e2404472815906ea02dc0b9878d0cae42ac15a813720da27ba32bc9310eba247a149c021115a3974444821b030a168421e81fd0c32179c2ac83670e260094009912506fe09641a4828b0526195c04d811902d2026447988c51202239448f815906f207bc1a78e6691e71cec4444657804216840fe834905260a2c12c8656863b0de418e46578cae24143a689008caf004c2c981b10ab6195c462888f11ca247c0ac8379016e0adc0b9465780360084064865710971d3446546578b36164c30483e308360e843d08657017a0b347df8ddf0ebe37ea3d0c74d13610ad67aa83670e260ad41c98348843722b472e8f550ab20d9c38985a10b2600942d28649050223cc0b4821b04421e84425809d053e0d241c98cd58036166c79880131005212e1d083a7099a212a3d0ce5d06ce15640b4822112be0e4c3d0495fa1220e5a479c8ad1cba16842c9864905020d9c0af88f319f60e8c1d08499081123ce4568e5d0b42164c3248281003600840c280c90026127404382e710e223cc4bf826501b122b672e863906ce0614670888912be3cec30285e70ab62224173887111b225bc456805111e5257e7aa83670ab2257c0b4802500260aec08c8ffb19a30b9c3028511130925ee31b8e5c91132224173897a93f332ac3ef479986ca1e624f9ce211c3e11446df45d18aaa17424e6c1ef017a41aa333c1210ccd25ee302897a935715443c3c6391d810abe3c382ae92e715ac0ac84a1208a32124afc0130042338484f80b28cbb0e841d3865c92970d9c0b449418aaa31b244ac5510999179e38985591e050b1619282c4805b179c302802c8ba30e941d08f18805b0b4c016871319a100b6169854b05ce0e8c1d283a1005a335422286430132))) (q (q (ReplayFast.packedGroup 6 0x564448886710c61b5c3c0430986fe0e0447788ed02b20e0c00c8023026e0484184878d20350c261bf838111de0c1c146834f06d21f0c3ad8201072638da154c2a911cd004e47a838106fe0e0c1b48141002623ac49288cd126e241c0f7834f02b20a343ad878d05f2225a009c7310026016447a838106fe0e0c1b488dd117624ac47c8917051a05642c5878d219105063508f5480271a8400987f90282239c39b88dc8283004c47a837f07020e0c1b481411242231c499890302b20a342c5878d05f222420a0c6a10ff20cd439b86a1122e1a9c89a89ba80271a8447a838106fe0e0c1b489890d46004c326814113ea24944668937120e0a340ac858b0f961cdc184887f065e274a0a0c01306fe0e041c1872d088e056426986a30b4e167437a86a106d2065400c80231242240c146858b0f1a1cc443f832f0282273c09486e1198238d41198e42865f153c1a084a5074215bc1704013802622cc397873513e9004e1c1837f07020da4009832f089a1cc443f44d392661a94484444d8b461674248866f0d1d111e46386a511410cbe4fa832f09221cdc43f401389a6111c35186a10b4616742ca85a700260e843118925119a24dc48389d3069e05642b681ef089a197c4d946238b4e167437a87d90c4600fc42e89330dc2273a269c6a30a8e2432223c6a30d42238c24783b511fe111c299815f09a5238e4718493121b21fc398890e91c7169c2ce86f5065e1f64311803f10ba24cc37089cf0e62278c43f485d8d4a1b5c48447d991c62432197c9f5124a233449b8907069e05642b6828d0dae07bc3ec885d065e1caa47fc48f20b523d60c588ff11ea1cc439689de91eb23d447f818b0e26244e4fa873713c9243e39b89f491ff0c9c47a833b072d23d61ac8f0c91c71a944cd46a38d4627d449286a7138d1a8e47189130d462482471c6a50d52270a459c91d13d61a944f8487f93be245c35289e490f30e0c1ad8f0c90e71ccc459480390fe259a30fc645185513d6133826d11c50ff644580b711fd0a56370861e80b3062c02c422b864e04be0ca80110032064c4014059830e249c43984f500b21ccc4e34059825e15bc7b084f5124e23d42bf84a50ade168c2ce8595032a065c00c8193003e21e448784cd02be05840658f4307c612341fe8645083208ac29c834122a6095c14a82891996336c66e8ce700b233c2493c12f0ade21cc27a8967129a151c2bf818711ea21fc487c59d0032124c7a148f58ade0064011880d1b5e1b2a43cc59d00323d4a290cf2702be3dea097c18709ea04bc43c84f5030e04bc01180190272065447a88a712a2048c1be901b0f221e3c3c987630f9a1d8442d890b124e1484369831f05f91486453837d12a2159c435859d0032007c395872f12b61484065894707c202e46e5844f1b9914862b38493128e24f405c852092171b843da48f5830e13d4399812f8046006409c8199124a25fc4b388cd112e274c1a5836f190a1e2c3ee839104c2241c09789370dc225aa459c73d13e121fe397895a90f31ccc485487389ea21cc2858607127921ce399873d13e2142c300898689eb263c1b48f7d1cba3d541b3890f0a96004400c80230232061c0c58169013227bc43f84f5114e21ac4ad810b10e609944788385026e249c09089b10e223832439c86b013242944a344f589ea1cf446044f58d42152c3898019003e13d42bf856f019621cc39e89a690e700642ce83e10622042c38889f289eb0c44085834b013218641b485a3003e11942bd843b083214e424f887310f2017427a8997131609b485248798f821f0c3c587df20b20e4413689a689eb15041b4828d10f224a44d3838504da13d447a487982b222ca439c15910e621e42a088b3881a15ac7ff487f916621fc4a689bf04da42944cf49ef8022007c682909901652716246857e922b43f482c490f921e3df4489490f922a00440118f55121e1ae408c490f8a9615bc2bf81871142004400f8367131e39740c5816906d2242c04c843b10ce02cc682891d04da4294487491589f624524d8c3070616242a4c7c71306ce3c324c4c8e711a61a9447549858e7e1ccc4f2494393361ce44a1497f924a0c444b3496f92de259c3a1896092df1d2c3a889f48f6b0a343da496b860a18824afc46b0f7512062ed8e1888df120c240846f14a124be0de8f5c81b3036462b8c3d1a4e03846c8492394d61b5c512482b905634fc723814f1c1d20ae4158d3502923882415c14502863582411c2531046093236cc06f147d0c2609483090db20dd4415491f8c86412a482c5430fa123de2b1847307921182479d05908ea428a336c66d17ea087c39f8bc88cdb19b45c788f317fa1dac5fd821f0e722f22336c8f317fa087c5e48187151a0dbc513854d125e0c44336873920622fec57685f30c1d23ce10f87331791087e10f818b17e9087e1ac821f0a122fa210fc7310e6e087c5fe48e98ac23172336c7dd21362f8210fcffb17f506ee3888f54805f00bc029866d0375086610c821f069118a602788848c1f0d9480986291e4218b42d445df8bbe3c84307864691cb07cc78e83350449236603883da888b183c2f085a8876f0edc0568444915b02e4206846d20451b2e2b786ca90cb011c22083c50b8a1c9a047c611011e1062009c01310c91ee600987b8909b004c426412b802604aa16ec01305b9) (ReplayFast.packedGroup 6 0xa1c02787310e7627c2160c72d058118a6333823d04b219fc48388eb03de241c0ef864d0c521e443db8ee9136519fe333823d04b2077c33f903e8d0b0aa439689608cff19fc39988d7030e07bc45382f90f221edc77489468cff1ccc4784667847a225c333873310d5199e11e88970e62062c442464d830e2792314c897120e0be446643df851a1d6a11ec011047a22444c783950e7221aa11ec011131e0e5443583df0479008e44580110045077e39f81de8c4706ac87d421186b6223a095c0c7018a009c0958210827f175c09f45d18aa21ae442486310c4a1c8c19b85eb0d3e16a22d3c545081a14922cec2791e1516061b38720876f0e141a1829b104508660028218859b155c1db425f84be0b3221ac54713c50ff61ab90da8743151c1d043b18b721de20bec33f02f9023e21a808e86d70cec2e843198c5e413a184c00519c50c16389909c85d70d4c81642bf86f6213a14bc37f0e39087e1ba829682fb0d1c43b416d83e60a920b1c25d057d00661b28018827b1c4c8b540c990e6200a011c7530e9e22141ef8890803f0c14146805c803318e461540118e2600441b28f0d00220d9409e8193003e0dac1c9839507020dfc87283b10192013c0af81990e76008c00c8137043e230417586671239007e008813d213e0c22008c011003e05b44c7817d0166058c09e909906130c24027417d872a004a064c019003e05f4064416d82da04f418c897b0c510c6618c816d12f60c2218cc3b1072a263a175c3fd118105b60b685a305d50c2639f873b12b50bae3f88e5c80a31584028413d87be0bac6828e5d0d1204f2175c3191cba0bac344818b061113e615d832885d7062c1b382eb13de0c22175c36707be065c0c9822305d50c261ef830912c113d62a5857e89a7027c2e3431987be0c62226c3850601111e33f868b04a10f7e3b580588763065c0c9835b0446004a1b5c71310f10c6639c873d13d50afe47480b70f0906660cc819306ba0afa15cc319125d0aa639c873313e908de2b08f78825f05b4097801310d60aa41928236855305b4009886b046e21ac02c823d8e7e221211bc7391121065611c82371d1d05b60978013027a0c9402c816d12aa065411e8f5512cd08f619280590e6225520cac19503bf1cc44b341958d7214244a6416d825e04f419280590022007c0b6898506ce15640b480b321321cfc027416d825e04f4192805902c2057c0b682a9130905b6097813d064a01647aa8984827b04bc0ef823d05d604f41818739020a239c499826721de0dac3ee87e10f161e240af8195126600640118137118e04846cb914102d906560c3873f00dd04f60ef823d05d604f415c8195058d0e2e1c589f50e9e27c21c5c7450e9227aa1c1c1e908110b1e1af8d06832b004c2d1859d0b2a065400880190b4e06640c9801f0166058c0c382c701961b1c4c790990716199412842b98b2a00442d381990326007c037835f058e1b1c2ac816901661d4c3a8909913d504f611e80130332064c09e806f06be0b1c362896e827b08f40cc8193027a0d7c163413d8a8e0bac097823d03be0c0c2ce859500220ae409e8609070615bc25284cd20660f021c1c59d0032169c37c83b107be099c22386851e1a0da481887e50f26061c1c14447939e144c4bb43838a0640a4463413d847a151c0ef8011003e0e0c1d8813d0a5a12a44e280b2827b0bac13381df004608f400c813d0b3a169c37c83e30d8a004c0ca80110326007c2668f2707ee02cc3268ce91286027c6d08d970ee236aa1d8c8e70a06236a1c1c5470b3a169c1c18fe485d704bc11e81df0026004400f896105d6255428685030a2625344a8893d094a0ec479380b309510ec625285470b3a169c15d84cb07070fdc37a86ca85d71cdc4b0423d83be04bc009832883bf04bc0ef801311ae006400f838306d20e1c1758385114e032447880b705f209740f78def0f221edc394823c8707004c4b0898f0e5a259a0efc739025e0c0c00988e703be231c1b790310fba231c1b7878b20b226b20efc387030e263c4b789de825f04bc009838303be258449e860506131cd44ad41df870604bc4ee8013032a064c1d8830b062e2604302840507fe101c44889eb061211340ef84471d1d1136759844788ee26b20efc8531fd6077c23b87a300023aac40c84fb20410ec6097838313ba004c0ca80110032064c04383b10c0a10141ff8407112227ac1848446876327740098195002200640c980870c0a10141ff83091d363a747308e890b6a1754030850d0a0639ec1d844479d363a747308e890b023a7a1c1c9dd002200646ee432f8ab2252a184c30909ea218c134888a861321ac4ad826b11ad0aa6008802312c9004e115801306420aa2160c9f50e62277a154c8f5066a004c0cc819305820afc2ca85a70552045c36342a993ba004c0c988f5066a066416085a706fe167437a83830022006401186c5026e062c043860507fe18a427984f8802723d41c182a90702227c44d801311420dfc0118019026e0c2412e885e86130e0c1bf88a5060e06541c98e890b3a38dc75282d71d4e1c2c7c642a9802623d41c082a906122342154c22b004623d41bf8019070604dc1c0801f01920da42ce85a70dea0aa446a8933121221a412e80b7062a0e4c6f242a9832a0cbc05b844704ba0aa446944479bc237bc16b8dc6865f)) (q (ReplayFast.packedGroup 6 0xe6c1ce87a112da22ac4b8903306de15b482c80b90ade1e443c789790ec61d8409184630e5213823d0c5250f7211cc3d088af206615bc28088b68f7314944c690330ade14044d147798e7a22340b8897d0ef211cc4d44779911a0dc44d48545030e230a35cc3d907b6163400583c08acf0f041d045258f721f942928779083605c439c8181130623244d7856708ce1f2a0c0c5470afe14b435c88491b12060426747e58ef2151c41947b9830e119429287790f721f2c7be873911251f2e1b885451efa1ce44d747b99efa1ce446445258a4a061c0b887b9115625c41b88173817211b40b947b988f60dc439987a3919e15144da47a186de15123c0c5e505911de60c383710ef20e741cf878102b215042b687d10f1a05c4285886f224e25c23c0c1710a1622aa3bcc8b502e225d4440847b0c3b26842a2c0b902e51496399889888b315b43e94171830e1494249817111861cf422c452588b205c41cc861d0f02152c3bc852510c222bc1b888b108da1cf44618d05113a39741a68267013e18642118739100e15143b38c6d07220c44451452582e218742928781830e233a3bcc54908b205c42bf85710e7a0d9c84c88c28ecb0544078461d8e661162290c52d0a5e14822a2c187119114ee2b4839b073a194c89f45258ae213d222cc18b02e209160c388a882e70e6c1ce856b1e7205ca0b8c1710ada0e6c1ce824508ca12344c687b910e90916292854b02e215fc2b78459048a13ec4c9424588b20914292854b0afe15bc27d89a312f615b41be839b073a02e482c87910ec6116c23b84fb1395116612285250a9615fc2b7852f0a5a05c42b6837d07360e7429d80b920b21e443c787630ec2116c23b85451326264422c809b0a0626722a2c52112f6270229dc98d0a42268222cc56d073e0e6c4c989451322048c281873d09c226744cc86d30ba10916292817110ea062c436873d12f622320b8c5250a9609142bf856f02e109162a287350ce21494122856d0e320e641ce846510f614ec4498ee508b21d9430c880b0a821ffc21041718a4a09140b845458a4a09142a285678a9615fc2b781718ada0df41cf839b1106048c81481710f1e15043b0888109c23df438188928a8b124c446453b90da1cf444642458a4a152c12284930afe15bc29d80b9134615b41be812302e215042a2453b8ada0564791878d0f221c843b185410a76268c2a2c9a11efa140c4d7453b87360e74236845a848b106c2b6839b073a1e8c29d8781048914ee05c8245935215b4292854b02b20e641cf839d0e7a1cd44a489af0ff231b404d86a1122226840858541048914962b3852508ca1234249856d0a761ccc30e453b8e5e2662292c0190ace05641cf839d0ada1494091853b137224143c68f23110602e44d1453b80321494091856d06fa159c0ac839f0a8e15fc4d1852d0a5e1de42d387a1110514962b6856706fa05c42a2853b0afe14b429785250316148439989448ef314844c945258ace15b41be81710a86062c3bc40198ade00620b8c159073e0e74292879502e1159e2b389d50ade1f2c00c47d98ada1caa3e5c39b073a11944da88990ad61ee605c878188b6203c3ca8f228acf048c2b3839f07360e741be90290f221e3c3b1876109c21ca44da878108c51e8e3d187b9133211dc43a47b988da11ac44647a3931a26a423f887a8c3b05641cc839f073a15143e987fd084218740c5895c8f431e5482c479d8a9227123c0c0b9113111661cd839d08b2116c05c865311191de6399894e8ee33ddc3c887630cbe118a3b2c8990136220234cc5731019090e0de831f070a1a6412182568ebf1d7c05d80b715691d7e5b480b91501070e0af81c302311d5e558873f15621cc439b8c468e8b07cc19b8299044a167402280268e830d5c66b4721873a0e7c3e8471d8c56064a380c30706162e6236cc7110bb20bc47c646d184ea034a361c6871e351a9e21b89d88d4707bc12e876485d709740f790531fea0baa34fc4dd09b23912345c6d917391a1639d872f18c50ab672284d91c95069615681a48cff1a4c3808844834b3e640d242118b7e18440c9401180220842095c0110255174600885d0888b004422245df8022177a307c0110c1d0ad600882b48ce70044666466780221ee2330c01110990b7600882dc8cbb0044447464d80222222182c0110609191e00888708c4f004440b461f802219822d4c0111001168e00887a08b2b00443ce451980221b42275c0110d850b06008862685530044339422b802219720efc011104106660088518832f00443234193802216a2013c011004d04be27587228193197c4e640239efa046200cc54d0afd004e0a381511a71004600980c9003208ac0118011110a1cfc43540238192004c00c822b03bd00661608013819204bc00980110032062c01140598ade0f82009c18b0026016415440138026180c0c983210551064e0cb80c9025e3c1c0af81988027032409780130192168c2ca83630162187a009c0c9025e065c0098f0703250e2e6ea875f1bcd008e011886a85830e2c16089128717004444287371121064e02c838a802703240cb81930eae004a314c6891cb90aa634282a912cd08f62b79032819318a413e823d019209ec314c6290502193411e80c887170e2c4ad89670e822582326c2830c51077e0ef91488c5308f433386290316) (ReplayFast.packedGroup 6 0x1e2c3ee87d719760c5c818843d16391f5e3b5843d175e132458e4725891a0ed420446a98e7a19ee2108507036e0e641b38c37030e1c9421e8a9b0c321aa41be8c2108ee41643298791106a19ea210c7d70842200c39c8cba88431f5c0db85070732200c6498c7d08da10342a58f7d030e39746538ac50c3215041b790590f1a1ffc2128421013e0eac58e8c5b0be2183a401c73d0fad20061f281c9108d1ff61b28ffa8faf0e6461b8c150ece2a6c61082df817215ac893865305bd1d9e0c385078fae06dc4bd8507186a1f5c0db839918f632443fe806f175a427c58d809f04ce0dc41a58f7d1cba329430c8541084a201c3b391128ffb1ce465b45078e7e06dc39b8c391efa141a0cec0ab004d00260ce819f00111fe6618832e8fcb18fc31681928faf1f5c61a873d19691f5e39f873b186d1e864db8bc48ec30e1473f46a98ec21aa23b4c6dd17dd1d86133826b186d1aa657b826d163900260048760840b0d4c0f782048a47148c3b445e78bce29f2142cb7b163e2b1c0288c7e836f0e6410f86a9036e0a1465e818b0fca30ea142c26d04d6099461d8b2116fa1cd48a68cbe836f0e6435487a118761f5c65e8371050a2b2439c8cbf192e02e482c87910f0606da3ebc6a90f421cf461d41b7836e1f5a3f2c7390c0632fa3ebc60118bd1e8e23680b90ba11e860c5821e8f0b1c547af47719926416456241b780fe4312010c021036d1d8601087d68eb30084416475580421d52004c02100111c8601087588d531ccc29e4639813e18de0f7825d0429047603f811c8c3b1814603453d843e062c29e45e7816e02e45b240eb9e46010e02180ea8ba31e14791457784ba03222a1c63b0162384a29ec53d0e5a180c61c453d8e5e30da142c187043f0a1465c821f0e6630d20b6c27902d90a1639882848a7702c485444e1813212a2142c21f0e7e30ea118c47508fa31aa10fc185031a0e6429d853d1972013c1ac828504622ddc0b68c7b050a2b0c1be856d00de2eb439683fd196e0c0c04e8bed20e2432414687910f1e1d8c3e6821f05b21ca40d988c5016a453a118c28500de2eb41a88ac306fa0d6417c82310e5a32da118cac302b202745f6813b20e20c1c146823109c114f629e857706b244c42a145778a761cc414283590a86027409d8bf30aee0c0c183839717660cfc2e0c1a71e0e057c2f3457795920d64142809d17e604841cc8b7d016e0c9c0678dc88a7714ec65c83590e5a32dc8988b1b07322b0c5bb825d0192324229dc53b0a7b1cec3988cbc8a7714ec12c827f0e622b245908b7d0192325a29dc3590a760c0c79d83590a7a150e39b8731197d14f604e873102760e645648b2116fa2fcc05b825d0242033c6e3453b86b20e6439b8731197e2b24590809d17e604ec090853b22622df229dc25d09c30c9c71b44bd8c4e1d12213c5590f0d08c63c6878f0eb61f341184399884e299c1cc8a330e72299439e8a6308b317ac2ca44278e6628cc1ccc18b14c20e64533873714ca1cfc519809b0a12295a1cfc55f073b11a41cdc40d1eee02f432f877687331cc453042a385463de2182c1f304ea247a122c35b0ccd05ce42485d10c6218940b8c6e90dca064a056c3050a7218447904021815a05c401089e102e622f40c2824482e702b40b8802113c205cc122c73912ad05ce0b880ad004227843d18171015a09144ca888702e202b41be8172848b02b40b88244804302b40b8842713ce008445e839b137a14ec2a18399073e042c35484bd073a2052213c0ad02e21d841cd853d015a05c44ca8021117a26f4213839d82b20e7c1ce8458884f397430c8f550d420e641cf839d0ffa205421384bd01320414197402182e202b41cd89bd030a13844ab88871232042c39989e70042397402786390c6e237c04f8994804305c405689bd07320e7c1ce873d1eaa39744ed86a10c3218dc4ca853d084e008425e44c986220dbc48a439b815a05c4264895706b2221c0c288bd134a0e6c89888fa873702e42b5839b073a1dc22a2c5730b46060a29fc1f703ea0772264c0ad02e23df43d040ad8e62132429f85450a1217042bb80ad116a0df430e40ad8a12170429e897b1382061439e80ac8b8314242af873f015a061445a81590e421e3489389a08a8b14244e4453f8992142444040ad8a12253a053c0a7015a009a275c5b90b6e1602264c4eb0e623df426488cf030a1512264c37d02d61322275c73109d614444fb44eb8ff21cdc28789830abe0e641cf839d09d6267429f873f0af239744b18619030a108446485c10ff913ae27587e48ff3144427f89d08fe3154c77b47e58e7627b23e9c539011e3972264c4c911311f2e1bf87b986b2335a3d1c72d13cd05ce0b989a48f431ccc4f347798ab212943628117099d17060ac87d28a7b05c429e89bd0a82265229ec53d0a7e2642264c9b508ea1e8a1e2c3670ab22194197804b09920f142e085808ec3221c4bd804e8a8b1cfc4b4453b923213860b8806f110d09161ac9099009e221a0b8c24509c205c40c5893f0a02254a122c4e102e2062c49f8245128a14ec23d886c8a77062c270886d031613840c388a90a8a2522122c4e1031615bc122903312b909160c584e110da252429d880f0f2a449c122454586fa1512292c56f1fb113860c387790a4a05c4270886f10ea40cc2b78501110513862928171073e))))) (q (q (q (ReplayFast.packedGroup 6 0x88c04c88810cdd021e2ba8069092a06440b480030d92109c0d4868f015603642f7862701e6057c0b284ab099a220a034c6c90e8e033c2ba849d032205a400181a9019a1b241c681ff04522054043806b00d219a47028de91bfa378c33a826e8e8f143c342474390fe2112114c575093a064400181a9019a1b2405580d90132057c1148e5d01e621dc4ac42298bce08a44408d811aaa21fc33a8b848d9306140b4466f8a1e14445ad428385062dac05c8a828cd31cec3af455d8aba1eea2c4c5f9032508a6114874d0e8601fc633422980fe31943a38c6883ef1cdc2c440038bae19a40d480d1000619bc2c781f702d20d5c1148225008a064443086050782109c0af86c909a2220a443c5110a1231e2382c50f0a221c12442c1f720f5220e39b87310a1232ca440c8e9016e010a43fc7430e9a2e1a422cb890e8e2e1225ec4f309da3f242528844838f071c25e834890f70e0413b81f306ae0a7c78b82d3203a45b243cc8c5037e02a225ec29b039212f243bc4a5112920ce2db90c68c2337c474f80db1ac116f625286110b7a021a22ac0f308aa1c9a308c041007a13322dec06700d620322a2c5bd03d5120e49691270f0d033623e84830e6e312a00ec0b70c21003e00e800f019a1512342c5750d0a1cc4633448788ea121c416c7311941200e38a862f06d51ff645f815502a634ba322c5270a5e112a31dc14d1a71184605c8b6c8b87184432244d580ca38b20c8c1910ab2126e2f9860e8323180c0c8446f8a12143c3988c5887731cc45ae43138e622dd20c8c1690c0e0642168c86d015106462ba849b08de06420d4c28102d106460c28357050244c406880cf0aea064403f831906ae02741938397067e06a47c2808700d20b4474f8df106263b22168c73b0ebe19b41688de28633355469383131b010646068868503221d7c70243138cea1d7a173c2290b86088a09ac1c7026a135204bc53506260d22013c027033a025a055c0ab159603620b4c7fd213e05a2141c0bb016e2ada0b4c1690aea1d5a0b8cb510e862d3a0b4c7fd213e05a43fe82e702e105a60b88575050605a2173c63b21990a0e0c6882d0dd20c620b4c575031a05c43fe816d0b3202c431d857305064514812880302d2060a0b8c17108610b763988c1c82e30d8c2b987fd10ee12942a983b9105a0b740b881f7104a20cc0af860105cd21de39f873110eb142461946bd8e622e6a1dcc553094a18d435e84cf0996057c1dc8f51215d21ce39f88728ffb1cfc438873f10ea1ff443948758e7e1cec2848c2e90e71cc439d8c4490e31cdc39d8c4290d321c44348a9690e302e405d8a7a90df0e7c529486d894a13b403a8fd890d7176c2794869816e2d12433c3650a5212ac39187d71e4116f62de860888df11d42378487189d219639d8a5a90bf1b3434b84ec9043142455e40a9904202a4013485d8c5a3f442c046158c2a458a380c85f0e0221745e54589890e1622431c26d04c22e1242fc70110bd21860d382831de5217e18b83111721217618a8b8a90a70d8c1a4908f03e619ba427c50914bd139e29484e6904714242888a5c8e030c3c380462f8c8218bc0c948219042009a18cc5730aae12944168319104521360f982750445211629484ad126917ee2f885fb032520d625584f090670d8c1418228905b12942b98fd909da04c48a5469984aa1a642f286669007005c066880286333fcc18c4823894a19840b883bb1b0d208632b841482d304c40968657025a0d8c2d18119014a05a42958096902f07cc13a81a8902b02ac407c03d065d202e08c8027014a0cba403c01710073a1408c41dd803a12b40ee41a986c606a20cec0a503391f5e31f86cc8f0f14442848c8e8ee30a6409e476780d6374a354c1f304f2088a33dc47508fa30422f3c5e715aa1d3456945e78e8e1d0c56845078e621cec56944218e621cdc53942e38e621cdc56a42a98e621cec53842938e7e1cc451d428580e2009a118c2e30f0a06ee30f824e81f31aa40dd8259036e141c1f485591eaa1e1c670818b08420d6c3899125050a3cec19080f9186208c43b840f987d2141c0db835b050a3cec19083810376096489286a90ab23d543c3818b08421c4c19780f9069208c60f6867b0abe14445638bb1163e0a4c5f841bb88420fa40db850706b60a1479d85e704fe06ec0c58399224a0c8433d8ce104610a160db83e90a0e156476086251eaa1e1c670818b08420e64301828506b60a1c89285ef05521cdc33d45e7836e0fa4283835b0bce3cec13f84210316449489883210cf60d6c8988766850b0a1465b477187260c8480546a98c06141a00bc017001604622f3c1b707d2141c35485590842179c76047678c0a2b7a2f3c3990bce033c3438de88d530fa414385068cf732dc5d68ac30a2e2fb2283c3e9031606dc1cc804f0a0e026c284873b194d141e39b873b197510860c283e8812b23f404a8cb687d306dc210897b036e141c2108d0507320fa433d81870d52099c3b346a98d521d9c3b88739084631fa3b8c739192911360e4844c8ecf1ce458f46a98e722b1a33dc1b708b2108230ec09f021632aa211c09f0f450fa60db85070842397430c8d050732305457b809f184210342368187153615ac05c912701d61e343c887ff0ec6108c22d83e90c3910863548399036e141c210867b0ece2b14649836f0ee2) (q (ReplayFast.packedGroup 6 0xc2b980510712178c7aa8e5d0ab20d9c35b86bb0d5e24e442382111062006c14f45e382e612d419941738bc612d439f85e702e6180465445e780a2086c25a85e30e7e39741b386251236199c34c823502661e7a2f1c73f096a1cc42ba87570a1e180460744b5830a086a00dc13300351276187834f051a042c88b44838c2a127420c427f896a371210dc575031a086c028827f00d244cc283427f80a20e0410d87b905c63d5472e862508d224b2122c355064242fa10dc5750436063211ac27d0cc63f7210dc21b1202014210dc21b00a20e04001816906b609ec85f83211cba3d5449c87bf03321acc7c18b391ec61ad2119c7370e762ca210dc0510aba0914028823504663d5472e86250c6215641ad8f3b0e260e040ac873706fa09fc19084690d9a04bc0f6850917d62eac10d8482846739743128f55000608cc234c5ef033109fe13f8296846b014413f824506b23cec14b85610e621cdc5ff8f790f221d8c19082350e5211a4651455f8e621cdc59642458aea063412280af00a244cc154424580a209142aec3810f7114f61ac809c848b108472e8625104617bc1224469817211a2288c3851f2d12760fd824e88fb06f40eac1d501a5001600281a8866715d4661887080d31cdc03441698e6e1cc439d8cc680a30ccc23e860702d2014404d849c88fb014423e84f78e621cec5c3447d80a20ccc1dcc50f0c020ee2199c05106661cdc5b0433380a203cc0b480870e6e000c1ad8a1915c606147aa8a830d420ccc59a86330a122dca199c37d02b2027c23e834f004a2cfc864828d060e1e343c8879306661f0c3c182010eca0aca079c73701e508d65df82a317fd01460b487310e761cdc02882351912321c1cfc09b0a1231da11ac6030006014439b816914962c3c1cf873704690e7e0c28aae846b09740648c7080a305a40c28169046a0e7c00184f701361cec410850910ca014458b44f78e6e1cec0578b2900a22b421cfc0030e761cc41548b2b00a2061428342358c0605a40c287370e6208d40b4439d86f61d7211ac235084e0e741cf8a790d462ada1cfc051073e2c4a1cec86f140508d62af8ca3073a2b52119c5110a122c620cac233032a37a411a8de2893b143c2848b5484673afc74b82331c0911560258454804f195c01341f7894a219a0c8c19103ed11a6234855c89331c6429e44298b6e1b0a0d5c377035510564398f7085e70bcc27b43fd800603e21c5c1f30da10ae61c282b88357049c48541698e7e05a433d81aa85271cc460741f582e607d213bc7510ea62e120d8c277169d05a639f81b102d21cc4614416983620b740b481b105261cc45a886a315fd0c663988b5083630d9c0d8802d1ff607d62848c12836305a40fa81b102e60c642848c1e86330c642848b468633142460b86a315e906c60d8831906af1cdc5a7431982d2405c28886a315f907d60b4857501a2126418c828903ea2d34508865303ee3afa0fac2890cbe3afc0fa8a0486331cec61242d18e762e5a13bc74d169908a608589f884331cec60c41f783ea2d341358ad683eb099412e8afa83972b5c04f8b42838f195461241b18e6e309a0d5ca2d08d228ba0c8c26d141a099c57040ab80763f6a022c1b100920114197403b8076203a001c0ab035605a40018190815702ac8a68168835705a4055914d000602ba0d4c1f3038d06863988a4482df1dd421040ab82d202ac0b789ab0006108430180aa8323109c210416f800602ac0b484270e62213a0b2ca19017a294a057c7370e7629ba055c16900060614055843d055102ae05780ab0e7629441cf8a4882af06740af8ecc815f1cec50040ab8e76285a054cf512076089204bc4eb0c11000e0b480030322109c039c6050e09000e039816900060ff41c0827703e606441ab9125015e0c8405480970b3202c4825884d000a086442c887a812f0d5c0f98381012e15cc0bb864d22aa13c4789910905a502a61ab827703e602bc3f483810852231443c85e3039e4554442819280e7000c0b4807304ee0e041ab912507fa0c840f986c91ec621ec1a48593119501ce1ab827707fa10a446285e3039e22143324003800605a414081650c0a1b240678357087a06442cc80b101520cfc1c985c1082a0b9c068866911063c7c1158fbd07ae020c27980730156055468f8d2b1a3a08d43a140ab9bca36340708d208153000c2cc8105016205a414081650c0a1b2406783e306ae449421e841b032207fc2ba839706060c842f3856101a219a444181a11e3e15941da810f0a5e4024054916104320f5c04186411f7a0764279811b02de1e3c3c48157071602ac3a141a18b32068432088831e3e15940878fbd05a1068605885992096089c0fa81ab11063c7c1158fbd10d905960018191087a1c12079c73b1709033664f865f170901a639d8ad0800701a43028002810f14443988b8880071b24067806902d20d5c0d491250aea1b240018191071a126404340ab99b2038411a8d92810f07dc0ff86691c0a37a433a866d010e39742ac862d019a37f41378de301e6072c05540f39c0a37f42e683e303fe135c06c831902be08848078dc100021fd40ec8f4d03421842066c3d5032e02ae3948e06810f179c2b08f790f2214443b18b85190e0a4464f40698d92033c3648169032201a421382e303520334043807b06ae07a40f18397067e) (ReplayFast.packedGroup 6 0x39747c9808f038d013e3cc804e844b000c89e406f800601ba10dc003146a01bc5ca41c79f0214620d8c25d15e1068600187ee82e709841b68ef5210505a62a0842482c7000c0278a1482531cf453440f38006013a064c1290dc23742057c34f0c71021e376909680d3071c0344073a0a20ac478f400583e60e143c2861f04f207cc1c287850af207240028627044901a65a68653168900763f290fa8037007413b40118022296c1338b16802309b41348a0880071cfc00d800300220b441964003865a25ec008801b00061382008c0030e76021c37f807300d2006c0b9832d0a0a00445cf408780d2006c25a407380d2006c3a140698e4e000c00d86030435006e034801b0aea10c443983671ff61424034801b0e7e0cca034c069015e026c039832d087a14240b14073815e01a404d801b030a01cc39d882080e71cec2848069015e0d6c89883271cba0cb431580731eaa16fc04d801b010e0be474081a080e702bc034809b0a1201ca057c01b015e0ff47a040af80360aa4243801b00d206142838359226213dc154825d0ac20c7403f86070d0901a600d8069003603240b4835b065a155439186a1087a08cc1a780af02b209ec85f9125060615dc146823706ea1e343e182b3020a0cbc04c873b0eb608044798f868193006c07980c900d3061403440c9803605a4057832d087a08cc12e873b01923e1a0d0c0b706f60d3c12e81ef07460a2c146866d04760dfc2d4912082c7006c39d8b16810f006c39d8b7080e7219400dc6c30035010e05c80431b15006e2ba801b02c61d5a00dc01b06b244c4039401b8d86021c00d81638c02143c0d84087803615d4361875680370cb467083fd00360ee4043401b86b233840d080250036058c30087310a1e2c1a0b1c35903423384012801b19ae0da40c2834f0e620adc0b18ab9051a11d432f82aa856f07bc12e834f074603241468be4803706142af82e3003605641bc88e9051a0ada0d0c32d12f60cb42ab84210a1e142427f81a10b8206dc2478f1f076a17b435882c10cc117063988a5e84ef09dc50d45239c0e13646fe43fd89fe0ff2155c0bb03de097429182aa8af309e478e45778e761cdc5fd44e18e7e1af2199c73b185d0b4619982d088df1ce45cb43138bee0c4a199c6bf0665069619081a4830333940c0409591fa0252234c959217910c619990f686af0d6c79d417182e22cc2080c1010d3908c61c28230834b0a042e0412f8e2a04ba01bc037034900462f8801086ab09f433d43199c7a136c75942c39ca6136c770429392721df2122c17d0c2d087e03690648007087c15080030aea09140c641b18e7e0a4a0b7c251049a175c0be41638e622a42001c4ff01f2000c161401b8e6e1cc45ff4003836205c418c8171003633841aa816f0036338400187750af2157c270816286ab006c67088830c0211ba191c25d1f890c66001831905523d042bb84688633006c4a087790e0602bc12e80c90f0d0c4e2f586830d123f2c0c942c38da20b0c398801b12821dd42848ac0858706c436882c300d10b061608ef085871b4400d8ce105c509de05e80b714a905c60b88357065a05c418c8ce10e8905c639881b102e209dc360843116fa1b04191835509f60c4c161833d19ad10c63ba850916e909de36084f683631b44218417182e203cc1968ce1010d05c60b88277036105c619690b902e21d44364474790d228423a2c73b16650d5e3988b3686331cfc597832d06ae250418c469d8d3a0a7a25ac73b0969086e398821a8e871cec3988bbc8e4f338419646d18e7e087c0c282d1065a25ec35e41c78cbe071a028c0510f411afe43985550da1087e0c2832d043e0d842aa90990da21afa10fc73f043e1cc42ba87570eea21d2382c6d50dc228a235fc6bf06591c0e1b0843d1282426411946d198da21ca364c74b17111b0e4bd832c8d7f426419942c58d7e045c16246c198da155419646bb86de24c2157c28d06e60aba19bc3371e791ad602583c0827301d409c40138026382c0a58d2e812b1ad404a463f8c7e1b042c046b58a0641fa34cd0c9214e007a33dc37d0f162144791901b016a046c7b290b306c90e6e2b6839a8cdf0dec77746698e0639ba331c5df04a111f61888f0507210d961c2847c808b0d9c2ac8e73008907ee3e1875b03da0d940fd464189e6139c2228f20838b071489342dd85ba410a30ac64b1e0116ce2d983d8852b0a3414a45e786ca18fc2dc87268bc70d9431f86228b6723642d945e183e60e143b845b38bc20f7e799825086bb0d441ef41a786ba069a0d2c5b30349167661890c10271157627d8c7687230c441a58390896b1cdc5dd44698e7620b220ac12702462a1a1cfc35900490cb600d84ff01f1029613c838706c607cc052421f8aea13fc10f42dd8f26216c196421b8e6e2efa10cc26304c229c20c8c191140907ee11290cb0e4d07d61358afc8353049c09189fa81a70d9c069823503f6199a0d3c1a7109904ae40b812b0715029605287850c6a189c30f90de814b09e40f9838706c616741b580a503520d2412680c70e8905ce5d4809b177501464db86d5179500b636a8a8e80371cfc00d8051005a08640fa82dc80a3014400d81730e621cec1cf8c8882e7014400d87370e76321a028c0510aba1cdc00d8731191639743128f5508d2221a00dc575043605cc25a84150e26))) (q (q (ReplayFast.packedGroup 6 0xd6c10a913102921b5c09287c1093a188c368412586ee0c1c14688510f92001c3da82db0a3e056c0ae81250e561c844f441b39eaa1a8472e8619069e0c1c14687e506b60cbc08282b30f8e1ebc31b87712262052428986050d7902be3f28f670bee15b46708159038a0c840d980af1ef21e3421387a10bd61de41ce8634815f1df43a1874b0e8a0be43c687ad213e39742e08619015d06ce0d98321838a05ac03786030f1209da0e2c35706420d5c19381b3884e1c5c72e86250c3215b4670835b03660714311c5ef0ccd06ce39b81b30c1d071631187430b821b2404f8541038a1422311c56d1ef2145c3c686390cae188c3ff809f0a82109423744e1816e02e427045f78e6213dc03785f70a2e180c3a94225844a185a167c78d0f1e1f3416c82cf0eb51f96079805c8fc30d0c7ab47d78e5a15523e2c72d08611b7613c8f288b231b745fd43a78b220e9a3ddc72d0c1d07561c281d48acf1eec2b347b380ba1cf43d9471d80ba1c7439e8a388f7f1cb460e47bb8742012c67c47b38e5e28ea3aec7350e7a3032045c12b0116303a38ec73500b916262f785888d3f1c8c790812f0fad03f636580fd10191a6680490028cdf04d412e823a8c7b18f438e464180de185a2afce47029635822aec7331941126e39e8c64890f1a7c76343b78e662b4a198c65316d509ee13d8c190316121a13dc27b18fa1ccc39c8c89190e3df42ae427b84f61ce4643427b84f639741db8b0d0c5a0cc21dbc4870ed601940c38aad00ba13246374331890e3d54357856f09ea17ec24b427b8e66322202ec75d00ba061c500405d8eba01743dd41c9894a12b408c405d80ba1ccc538405d8abe28dc1b7827b06ce1efc1cc87e514de3df47aa86af14b6397435086b702161a6451386ed00ba1f843c783911e46096424d81c9016a0eda02ec55f0fca29bc1b387bf073209ec51b8f550d423df452d810b0d32289c37686b70d5e0c441b787130f8a0174198828b03920e443ee878b0f66406c791811b016a19043f48a170cde29423f4c38510010726389849b070a211c0e4916889371d742a5849b03211f962af8739146d1efe2af8a3709f6296c7fd873914dd1eee0c58a3684f701942af827b146d157e0c5875c84f71d74399873914e21dac53740238ed6008a0b1c55f02c6062c57d4163963a058c27d8b1682c73df43998b2a82930614341414584f60a1c0c581628287050c7088e49029e35020a1c1451c46050c6b141458292051469b46c18e5e1cd427b90ab09fd18c6318815502a634b2318cd3b02a23832234c123024e2a32094c0f3025106ce0d9871683771b5c36041b38f4211a4146812106ea0c1c7bc878f0f9a0b640d9878d0ab20d64079804f1e421c8c31882870a2e0dd40ac828d0d821554359834f073a1d6c24781ed070206ea234c4b30f4211a43dcc60501e51e8622c80f28e2f1df431a87a109ee1ee427f809b0e2e142c303829a8f73061428b867a8f431e840c2867b0efa18d42b682a30c061e223d0c72f0eb9003e1c3910d001e201a3ccc2650639086e3cc8317062a086a3ccc6610622183c03784ff062e1d42345c40500820f0a001c0030d151e2600189228f0f000c80a477d800628923bcc00314291dc60018a7e8ecb000c5c14489800612223aec00314d11d4e0018cc48ea3000c51a474d8006320a245c0030915145600185148e97000c59d474580062e323a1c00317b91cfe0018bd48e77000c5e3473780062fda398c00317f11c9e0018c528e2f000c52c4703800631d2368c00315751b260018be68d87000c61646c1800632b235fc00311711af60018aa48d63000c555469d80062a2a344c00315091a160018a9c8d07000c566467b800627fa33cc003181119860018c3e8caf000c573463980062e8231ac0031439188e0018ba68c2f000c5ca460f80062eda2fbc003177117ae0018a0a8b83000c57545a980062c9a2bbc00314ed15d60018b108ac3000c57c455f80062c8a2aac0031649143e0018c9c8a13000c5ef45078006308a282c003149d13fe0018a6a89ef000c53644e180062d9a25ac0031695123e0018b80890f000c640447580062aca237c003174510c60018c9a8847000c56744218006318a1fec00318990f7e0018c488747000c630429b800628fa11dc00316ad04d60018b0080cb000c0328bbb176a062c237406580062ed40c58b970e662ef41b38ffb1752142c3038b9e800b09d4002806522b20d8c1bf406584ea00148ac83851cb2019430f83690536214a095c7390e6631a2045c72d1819019631a90c6800b0e2c045836300ca0e8c311800480cb08ec095831f04ea0e2c7d1806d00ca04d430381b7092e450c0af8013105619e428083b998ce1ccc605423ba28608de11d872d046d0e8e31a800486ff07cc8b28f0a86f7187c0be825286db2a8c3978a9e86d31c5438b81928667152c307432d866a385a050c40d0142257a119c267084507d611981f518850c366a78e9f01c6368a171c0dd1bc9096e12d82d180063d6a160c2c907bd0ade001830c8563000c39c8c608557184406f80e71a41096e0018a351416096c50a42a986c6195c0ce822284ef000c50a89ff0656293a10cc219143509a62ac804f8006013a11dc23b0e661cbc621423b998e1cf462342378e6a1ce4622423384da099c5944129800604a20e3c5591eaa) (ReplayFast.packedGroup 6 0x13ec8198235180a150c77e8aef17260c8c07a8b4110fa02fc0fe82f70cfa376c004819f00fa00840314145809e2a4c33c8a2b026a03e40918c030172000c3298729181612440a2844f02f2374446c8e5082f302fc17b8e00828b381c17b8e52826b013c0018135028a302a0b4c04f224e2a4a0a2c04f047a19e209ac04f00061cbc3ae8c0f02270d9c05bc5f30cb9000e09a8113009e02dc605800315de341404580b7009e180c6054003809e04d46018a2b022602dc6058c010a9a027c0a28a93224e1e343ff9053181e180c1b38f21000618640b48c04828b061c08941358316044e0278679022608ec1c08359016e1f9409a872d19ae04aa09ac04f0cf2044c0a28359016e0662089c04f0cf202dc3f282870536013c33c8359016e1f941ef8113026a05e40ccd125000d05e617583fc8227013c33c84270842180c3ea40b782f2062c0278187152628ac60082df1805013e027873d071a0ee4301808a809f013c05b81130e7a013c1c6897b087a29045818aa70e7204ac12384c9189d044e0c3804e816f08cc39c812a809f057430182b08007000c0c5804e8007013c001812b0e721cd40458aef1a0a302a027c003025604d412d829b0aa2013a001c56d0256000c3c680b705361ce462e8679047643cc09840b780061e340ef825e8007106c095872d04d207fc0cc800305361ce404f8679062a145c0c08113065e43040b58003069e0a6c3d681ff06fa056418d90f3047619bc7d680b703de162c10782a71b7d044e095841b0332000c39c86790a2e060418a829b013e057c24a8113063636b20ccc18b02561cb413487390eba3d5472e8c0b0d660662134c42104bf062c045425b8e5a10820efc3670e26406c08d8553074a432407c81810ade129429286f1015904ae0ef812b1819077e0c583a282570e8c0958187155104ae24d812b12f6077c52142338e7a180c11942478ed6180c032873d172508d62948f0e84670e347be8c5509f60fa4112c4971961077e62583a3071a126c0458d05160a027c13387a318a1071638784f0830306045e0818b0e7d06060e28181151107160c3873e8303071439c818117b1071611281df0389089639e8bd683bf1cfc2488d05179a2f3c510823315d1060639f873d0e662f5c5ed818119622f4427d8bd2838b1ccc5ed41bb897600da0d9c3c10f4a0efa0bdca470a1a292a0bcc67102bb03cc14d411f8fce17140ef84bf08260f0207ac11f051e041c25180f4823b1bfc08e41318e5a1cd4003412f817a1412096c12d028900960128006825b097c282411d8e5a123a074c537000d02be0dd86c8811b13843b880bb08e901162bb825d0ee1007e196824c800f1f94003815d003e116480c401f82ba001c057808d0262156402787e5003e19040228f7d0d86142c3008678808b0a84022873b060e1a142b083670ab20ca433086d701d212d41c4827d1bca3a9c06381b3048e04bc88440e98e76198436b81ef057e141a00fc7e5025a01bc15b87e506e2007c074811c82831554218823f0e9903a614680e901320cbc082814081d30e443f1878301d205440a0c14108f9049e7bf8630823b1ce439b401f86e20e443ef831112f639747aa8f7d0c321a8400f85c10e861874364401f9eaa1a847be897b06e20e443f187830fbe1f0c037801f020a042c1978703013204743008126825b01bc32b8745061643bc3f18783025a16544bd8639013e04742f680028263057400380af0fca09a409882670e72180c2aa413180de25ec7aa8e5d0d0a0b4431281790ab20964022813102f60fa42b981c5018a10647c081998bde14620bdc28d060e13ec42b86c30ca23df40cc9067065207040d941318c2e099c32b408d82ba1f9484f808c825b01bc112408d82ba001c04686290fc9049e393867900061cfc1b882b7051a04c2046c18d0fca02341f480b50e261564037812d05a2037c06d80d7046a165410d81a10dee0ca46d88ecb1ace00ec7b48179024e392c0bd916721c105e639d82670b8104b6037812d0e761d142e0837107221ce43ef87370f5a16544bd8e5d046a1d0c30c84d30e9504b61f486e1025904c6085847c825b180c10d86f706523a9a046c7e5016a07142b9806f008a0234096800b053e180c194412d80de011412d87e5025a00542ac87131cba25ec31290c108320cbc0e48538825b0d9c2ac87130fca04b47fd859512f6165c37481dd023213cc00985f1015504b616d87e4811b01143f28179026204b415985a3011a0b6e194829e811b0d9c3898ffb1eaa0464804808d065d0ace02283670e26003414f83290b2a3d542cb8698853f2dbc0d941c58ae61c4c1c48235223604b4037855906ce0714275837b0b3e12ac29c9099083107161b385590e2607e41a4812f053d06ce0f5803b1095057600387e502b7180c3ab4007815e001c0c28422800f02bc003806f030a19ea003c7e5084e001a014c8090521001e0578029000e05260c2869c805306142bb4007815e04943f2871719c200a40034125830a1a22014c09f030a1ac2003c0af030a0d3c18387e50e2e33841ad87131cba3d5430c8625036630c480480070ee2210c0f7825d0c6e0d243d58393072a33ac1d740079cba186467086b1069e0a341ad871307020d240f681f906ee02cc01481250f561ec400387db0a36109423a41259cba189430c86bf069e)) (q (ReplayFast.packedGroup 6 0x398407b81d91cae175402f87fb0ee600aa02fc0331a8a015414f82a708a2135c3e78dd480b7091c7f68e64808303546ea402b810200ac0af8d9a80670104202804107fe01041848e6500660e0c0ed8e61105e395a019ce630066010402d8d9b05663994186805f0fee207415584b90529017e01983090002010402f829b1c5e114418dcf7f1ba90c361598e650baa076c72b42b387fe010214ac15f1c29016e02083ff1cc6016c6ea804100660c24732838303b6398472b80610baa0a9c3fd87a91fd61dec2c282cb045e20a471740c385660aaa02dc3090002107404c80330082030c18d805b08a20c3414a42b390360aca019c04100660c6e1ff8e6480670c2426b832300650c26203804084e709cc153420f89b2136c18d8e6e808307a412d832b1cca0904000823b1cc60104201820f1bb2153c73083311cde10ac1848199188213a40a68e2e86631b4c26c81991f0a13ca196c56f18810cae2ed8fd28647136c6a38e2e864308d4676431b85e238ba189c46d08d60172186c811057d0be6341872d08450ab615684db090d0bae142805c85c7062c00442dd82621a0a16dc2db1532062c36842db8e722afc39e860315790b5616d86030f660b547be8a3085b728e4004856f0a060e6216ac4b3001215bc1cc84fb14610b4e1da825a85a3151c41c411f8ade047c40642bf87c6122215bc3e309150ace1f183ac85630f8c7c542ab87c61452153c3e307a10a7e1f183ce85370f8c1e5429587c60f32001c3f100050a3e23d8002850b11cc001428188e2000a13fc467000509de289800284d31214001425f87e6000a12dc5010005091e1f6800284830fac001423b87ce000a093c5ef024d08ce1a3853e810f0e1404340fd8ade03f20aec55102b9083e2dd868a83f715b41aa40d384fa034a0f7c72d184d077e39c87331915073e39c8733194506de2dd86b481370fa404d81b6823f151c2b78525094a33e42f284cd1e86002c08f41cd87de000a0d5c4610a3a11720d2c50b0005067e11b8c43033e069459490c90f1a1ffc3ca856d06c21f942a581590c663c8421e8caf0c32321c27d8541197615bc2bf8465193e09fc81341a5a1921e2c3ee830b06ea40c402e419f80ba01941ba8c4321921e2c3ee839104b20c2c14a8cbb0fca15bc2b682a30da61e341a5828d0a961c4c165815902d607d421e81f703f613b4278862d00ea077409b419987d23b040db417f8dca20d20b4c4db09b2390a0a2c48d001104be71d84dd1d75049e0e085f30bae0b4c11b40e58a92089c6dc844880ff01fc001407791ee000a026c5c9009a3ccc07283f500123ea42bf80598bd201dc02c40e7855618441718d4e81cb3ccc1fa81cf0bd2166c0e680e5024e039c7bf82ab02be1ff2073c12701ca026479983f5039e17a42cd81cd0abe039c0b48d4e81cf039c0a58e36824f039479983f50bd2166c0e6812702a605540af817e824f049c072cf3307ea073c2f4859b039a01dc06c80bf07c20694097814501ca039c2f4859b1e660fd40e781cd017e067c082819901b106967f1879e817f02fc186419f8ffa067c05fc0bf09f9067e0cf80e701c219620cfc1531a6a03946844199829a0662093c1cf0bd2166c0af814d024d05a679983f5039e17a42cd81cd055634440af8f7f02d106662f4859b00ee06646848d0b02ee3cb47f18fb48333057c7bf8d2c8303099c5bf417f9a5e34d406f8d1a82cb0a0c0b28a0282fb05a40a6863082f3195419841698c62051c0a58d3082bb1acc253414582aa18ea097c155025d04d609a814702a234fa09ace0f029634d2099c73d154104be0a68d3e825b05346a1412b88563102094c67100f904761e48002822b04743b240258ce20092087c7410f7503d667480f51b3a08246da40f5840e082c73e40e98262031e39b83070c1d03160628a730e7228ea062c72d0e6628e205fc0e701c236b204ec67101d1021603a8084811709f438c8671000e027409981bd0115027619786030e3219c40038095022a043c32680d28117022c06280c70e3219c400383870c06018c2ac897b065e120c0bf822b1eaa3e0427586cc81171c643388007070e060c2938367037a198c0ea407d81e60022031c06f0011013e1d580028013013c0049018809f002402787508013002403186c10fc9018e1cf806309ee002409887330e5e13fc3a887e5030a1ab413b813109fe002403184f70e661d440c2867b0efa1cbc3f290c906be335c19f81a50bd60d4c3c6837702b21ab43bc81ef0eb61e443db872905aa04bc12040638e32001c360800980121d4480c804f8c0604a2010c0930509002600487e5073e1c5a004c0090e6a13fa004c009050214f438b400980121c5c1ac85eb013a1f940c2812d0cf500263e58716800700240c5829b01e600240018ce108421f54301815d031600260278679030e04d407c804f180615a433c8a2b00062a4c0b4837d0f1e1e4c3e6885b00121b4c195872b09f62d043288653180a302c248897b011640cc296852f1dfa2e4c0d581810c8e1b9c37584430d1e0eec0be83128013013c5158c0302d21e4c42d8a9306fa04d407c8569028a1cac26c804f026a03e4549837d1456300c0b4879310b615a40a2872b0daa04ac16e81810db61b7c3c787910ec61edc3c68679024602e449d80030aae1184231846508ee102c208840f1816) (ReplayFast.packedGroup 6 0x1cf41db41338e6a04ca0daced3048e35ba0d6cee3048e360a0d5c1ab1aee08ec6b641ab8006091c768402b80561da20d1c58f077610620c7c1510006097c2628e24818f0c540634183850a06aa07ac24701e905ee123823b1aa1059e193843082ab181424a4145817210c2095c7d70b5104a60ac81211b160dd416741158d061d34218840d021b15a405c8777224d038e07f90f481c315bc64c40df81aa037c06ec2c309ba136472740d581aa137426c8dca81ab380426d8dd08187057c0be40bd9e9e0206340825080c337f426d8dcc80b7016c06d805b048e03846c7401f888e07cc00f405b80b6035c02fcd250476348a02dcd130476345202acc2701722a8201cc1d903c2239201bc69b0de500ce019826704c22b72019caf504ba2d1a018c863169e099462140218a8e129440680210a7100be08a848e80571b542c8401b805e337c017802b006209dc0008fed0036004c01b85db1e86002c5858d510b6a00e47998d4b1fda34e46ab8f4f031e00cc02a8d5d00b6356c38882bb1cba193a02acd4b1a3e1c3c78d86811ab2094411c848f16e612440278b60806700dc2ed8f4300162c2c6a885b500723ccc6a58fed1a72355c665818f0b1e16e46ad84b700aa016c0198d5c80b712dc16b85d30d2619fc41e88191f4a1d6430d83b280ab355c6a888331a1e107c1068b091632191484981c4806f176c7a1800b16163fb401b40338bb63d0c00a803302ce16aa019c42f0831006e0178f331fda00ac7a7803104ee129400d800300660954273852500aa0bfc71c8de71d163ac426582d70e22016a02ac525044e1ef402a85550e2221242d4814b03590156000820d029638fa019c277005e00c4015801b1fda139401b85bb0ce600ca01bc003029638e200dc5db1e663fb47a78ccb00361c3c2728033006e015488681831f1a1bd41c983a102ba1d5a02acf4f1996176c7a180151e6601542d585470929015668f8f6b04a2059201bc70f094a361c62085b90d2a104c2c48f1a806704ac2d0401b9a9634e468f82551aba149416b805b0e222124086807d0252001c211868107ca006a015c031005e09dc01b85bb0ce600cc12f80550056011c21f8fef07860f0425284330a7216ac2b984351a963fb469c8d5d05ae01f4094868f098e347c02d871110920434003842303aa006a02dc4310d061cdc05e81d5091d015666f802e806700cc017402b806e00ac21a856f036a1312015c07d0056131c34740339fda2382018c02f0bb609dc00085b70ce600c466f80370cb600ca01bc03704be07346a840379aaa000c755403380660b240154033886a08d42b782e113b100c62db85db0d0e182419283270e1e1c440188cdf0006176c2db86870c123d3c01984370876379c6d2807d01aa15bc7f687b302fe18f2019c0030d0e052c01986a7036e33e403e40339fda38e2018c5db1aba00c426b84dd13ae34e2018cd5b0d261a1c03e85db0b6e19cc0188437085a35441f48f43065a12dc00b80371a5d00c66ad869300fa176c0d280371a5e06dc7a183d90742005a017c031005e091c11d8d5100661a1c353900d086e01542b2829280ab091c11d8d5100621a9c343870f1aba136403e86cb013500ce0178247006208ec6a882ff1a1e09dc0008d57044e00cc38787111aba01546ad4033848e08ec6a882ff1a1e08342dd813f1ab217340198f1b165218246ae85dd09b2352c0d180610f2e19ac7c490dd037100ce09f8d590aaa16ec24883c1162600340058457030e032c68f402f806200040c78d5300063aa417f8da700661c3c2ec8429027e076475a80f51d6e068c74685af0c1a1e5c2e7802f0eaa0b2c34886f48067000c75482770066403402581511c3900ce75d80031d520bfc6d380011d6a00cc3888eb900ab1a4c38d85af03461e6c41d81a50d5500ce75d813f0e523ada018c0311aaa091c75940318482097c6a9402b81b20022000c0010cd200cc6a281551cc2052c717802b0db239b2015c707000300cc6a28001029638ba000c0331a8a05440aa8e151cc2000402a8030800300cc6a280011cca00ac73184d709b239bc2ec870f045a39b473887ed1076083c09d86f90d2216c4150818505e901560008e6503b2395c2ea80331a8a01540158e6300060a9c3fa87f71032207473882ab1cda12cc020c2bb002d00c60198d45000239940ec8e570baa01540158e630062000c0af8d9b0082107c73485b700b6017c7ac84d7054e1fec3b9808080bf000473281d91cae17540198d4500aa00ac73180030596083c17882a71cde1fd43fb8819103a207c73882ab0dc639b425986910e221bea02dc0331a8a175407b805501aa37540bb87cf1e5a135c1658272808300cc6a2815f1b3603dc02f813700b605dc020405f800239940ec8e570baa00cc6a280550056398c01880030596083c17882a71cde1fd43fb8819103e160c158405b806635140158e6300060004204814500623d6426b80c3096612dc736871102f500060198d450056398c00183fb0002054470a815f1b36107407180331a8a00ac731800302aa39840ec8e5700a600c404080331a8a00ac731800307f600042ed80310eda1dbc40c881305620afc15b85ad0ce239a43298f351cd500ae0198d4500b600ac0198d450802000407180dd0636366a015c3f71cca10040198d4500aa00040a881551c2a)))) (q (q (ReplayFast.packedGroup 6 0x61c0f1884d0162057c7fe824d067a3c54223823502060674041801c80cf001c1b181f3030e09447fe81e3044500f60038005007615342b78067007a072427787670afd019e13a800706c6341c0c38ffd0b32001401d81f3049a0cf40ab806b0106001c12880a3064100ee003836303e6061c09d80e321ea09d42b780f71ec6341c128824d06823d2a011c007000a0d8c0c3854d0e260c14011806d015a15bc13a803b01c643d4033853901ee341c7d1900504a100ee0038305015a00ec05580ae8077001c01d8083011636541fc83d500f9022e003856f0e26153404540af83ee33b2056c007005e0ca43808d05030e0fa409d86f7011a09d4016c6f7027600b47258ea7082a09b4234402d82760144015802d04da38da036c00700da0014017802306521c041b18713030e153404b856f0bce205c13a81eb013a02bc36584a50bb202b2057c0070ade0d8c7d78d0704421604885885e813b001c2b7817902fa203408c409787d204ec37b82ac80db001c0118d050c16176c003806d000a00bc0118305030e205c13a83fb06521c0403e83e902761bdc24080e7011b1c140d48e4a80fb001c389854d0ade0f5c03e808b90ba0774405407d800e15bc389854d0c7e12940ae8fe50a72064c20b822a80db001c0118d050bb6025a011c0070046176c1994023800e0ccc2cb83050a9a404c6828005005e061c2ec85fb0042089409d402189e6007612d83e8800b001c0f98187070a001400e83330042192c2eb82568043001c00e8005066639742f0838506c607cc0118d07043a175c127401d800e00142f0838503e604f41b187850a9a456440b838b04ea178c036869f000e178440b838b22b20d8c682871303e60e143c28021106e0bf40f085d7003901b6003836300da1f3c15a880b088a03f2037c1b906d9001603781f3070a0d8c3c2800504ea02c478585f30c5d01ce003854d085a3322037c02f000a05b411b40458e4a001a010c0070ade0082017c18b000d003e1168608801300240bd8ea8801305ec0018d52800f00240c6809d000e011416e400781160df482c878f0f9a1e443b1878d0ffe1f0c05c856b02b201f43388007008a0274007802f070208bc082806f050e0e3410080e90f76045424c835102621cdc2aa828d035e0484151835d20a604a4083810902160b640f8874d0ca202bc06080730305022e04581a10a1d022e3e28045801e2404017c00f030a00bc0458719008a0be2045c07d0ce2001c16581a10415011603e800f050e14f4045806f005e003c092830700fa01141438185019e02341938de48117003c0178148808b00bc082800f030a0112017c08b00fa19c40c680070e3200bc1bc807d0ce2001c38c8159020a01bc069856d02561eec1028c5c834300940074105820a063603e839f001d041603e86030209045603e8671000e01bc3dd80e909ae068416e862101a5041608a807d0ce2001c007806f013a1eec1a880e90e320a1c2cc853b02da0a94082819b005e07b406982af02b20b7208ac0d30262003c03e8671000e01bc04e87bb051a080407481ff071a1a0c218874d06fa15b409090c9017211b4456878f022a43e43e6826f05b102760c2800f831a01f4045800f0139082e211800f0e6101c60388f448403062c03e860500fd077e6188136804b0d6438c818b004a01f20e6cc1f0d8610f40e6818705b507365188c130d86341416f8c2e838f01fc8154179895a33b20b8c21904c209b45c341698e7a30720b3c1df0f7e306a066c1790199056e12f8241039a35a20aac22d1e3505160a282e30e7228b20a2c2e31496180c02e873d1459043e39e805c818f283c1718739140d010e0c5804280c728641cd8a5280870a1c14b806302aa15b4004828702b219c4003837d028a1e3402182a503da0cfc063835d0e82034a063c671021e001a021c0090ada0df40a2878d0c0a01fc031815508ca031c2ba86570b82010c18381af013204141ac9068828b41647bc8508818f19c400383530c0a002403f837d00c615b40ac846506b2031c3ad8145205602e4284828d08dd0516338800704ba05141c08cd70f760a3406941458e960a340b840c7801219c400383590f86181403f806302d611940ad8203018e44c404680ea818f080c3dd80c704021a940a280ea82b71814004807f06fa19c4003856d050e05ac232902b017202341c0872d02ce0e5a0a0c30b062e2f8a079c6810d0e3b62069c1310e6d02961058d0c807309d401c400f830a022c0ad86610012018c307837101e6003c247826107221f7440484310012198439982910ea625ec3c3400f8116056c330800906e2086c079800f014a155413390310fc61e0c3ab897b01a602d40a0415b84ee1ee400440958b0e11e2045c60300f9003e03e81850c06018c0c6800f0eae0cbc04a8573038d003e0af815b00c6063404a800f01161d5a0adc671000e1c640ad40fb898603ea097c169025d06c6215804b1cee2c2a0c0c1810361098e0018d8484ab0cd42ff42398cea2c52107c20f1ad6091c767420f8006083a116c5f900fa062c116420d841a343a116c5b70b7217e42fe811180fa044411b4031806228e450c826300b907560018d28831f13140c781d5026a35ac7f6820f847635d20eac241039a35a46998fed028e34f20d1c6b51cee16340d180151e8507161a586ba8373) (q (ReplayFast.packedGroup 6 0x361401f808d0d263bb45858d49009606ec69b400d800606ac05e806d005a106c02782ff1a3235dc00781550b9617740f281e1007e02346a68d571a9213645858207006a066400680890202114c69440bd809e000c0d582ff1a3235dc7a88d99098a3524046870f03ca355c1138207018e035c694807d0c950236046803f015613640cc404f9ac6000c0d58cd302a634dc0248023836206da001ccdf011e176c1648fed00460ea402781d5027a013405e80db0d1a000c68c80d71aad036e007849701b6112a05ec0231fda000c6a0815f028e34da027c03d01ce03cc799814b08ca1a0434680bd01fe397402740ff8046337c271803f00061ca46c1404f804606140a2804f1e8e002c00a8cdf011e3fb479983a9078e13c429c86d30816106407f870b0dda132c5118a4d14260dcc32f8569098106160018cd281ff051402783a9030a03fc04e83b1057a0aec0f541858b1e167c52e86c70e0e098a0a5c10b19bd039e07980e719bd03ce72e8053805e1eca011c0f300a6062466f8f4700162c2c07e842b004503ce7f68e4d0296061a06dc08f02fe104c2fe819280a706240c38f3301823a4c2ed8f47059237e4029825f1da9014e02984970ce21a340798ead01b609c411c81ff071e43047628db303c2081c73c40c18d72023c0c280c3001a002c7a185a50b1a0ef425f80c0831334042dd8672830f35b42dd85db030e407c1e04187805a16ec6698cdf1e8e023c00583c301fa10ac033418583463db20c1c1cf03de30a20a0c141184e0c3c5e140578276015c194417b8e2614e20bcc0091fda004a0b6c03b032d05a65a68b6915022de44b98b70825319d4094823b0369057639c8ab682b71cd46134157968a2d245a1840d04fe04742b1845a829301fc063413d807a019a098c08f011a16f2095c15b041d04a60da80031af1026e055825b0135049e3af805c824b017413d846d193d04860c9861f0489047e13d872f02d104565fd873d1795042e0478066821311dc13d410785020baa082c105028a09ec23b8c10820b041402e846b145d041623f846d1849040e047802d00cd0406007815510d5001e676800681ff0b4400340fd865a001a070c0e1000d016602c800681d3047c00340e581ca001a073c23d000d038e704800681a71e7400340c38366001a060c567000d02fe6588006815f13d400340ad858e001a055c6cb000d02761d08006812f341c003408f8ade001a046c547000d022e2b8800680fb061c00340738312001a036c491000d01ae246800680cf15fc003404d8afa001a024c57b000d00f62a680068077152c003402d8a92001a013ce1907ba0942011c435000d00862ed82c0803f33dc003401995421cb45514005800e00140df81bd030e006400f80210c0644240118f2d095607047c68275102e33b401382a9023201341d04027800e00140de8019003e008430191090e2a167c2b7816d0a9a0772011c0070e2a167c2b7816d06c6153468381dd03390086003801f0ade006400281bf037a205c1b181870042341c0ce84ad09da18147994021800e15bc796806a803f00640028363003e074c354401f800e001400c8187037a04ec0df8363033a007c0de813b0382074487d8627095e0a740af8102803f07640614019800e061c00281bd003e04ec00c81c1037e00840ce815f1b790086002836303a6213200fc007003200140e0801f066606fc13a881706c607cc37280230042009c78582e70c5e170a013c817000a06fc011802106c6023c0e990fa8047070413a836b1006164a010c0070ade0d8c2a68539106207240ce8d068033001c00281c1037e09d40de8817030e008400c80070ade15342cc88031e5a072410b85388033007c01080190c0e125a00cc019000d00860038187000a06f409d801f037e00bc30383db0041007e0038005038206fc13a81bd102e00bc1b181f3030e1c04194802d004614cc29a83490492009c25680ff095e1bf400f4023800e061c0178275000a06f40e081bf06c615340118f8d0e4608da011c00706521c041b1854d004604ec796856f1a0e08dc38987d28047008c003402d800e00140de802f06521c040e081bf04ea0d8c0f98187067a0d1408082f3005a21643f981c30a4a0f7404b402d800e09d41b181871a0e067414e86f50047007c2b784f0803f0fa4016808c800b00bc00f80050c0a008c11b4005800a00bc00f832900761c04011804904ea0d8c093854500ce1a1c01e4049800e0014017801f065200ec13a8023030e15340be813b0ade049c2bf85450d021e7c128401f800e01f42b7806d007600141b1854d0afe01243cf8275000e00140c38363004600ec036807d0a9a15bc2bf80491f92007c0f98251049a0d0403985990c0e028a039c36302be0724785807306fd0126003856f03e605fc0be815f011609d411182e71e16094402484450139022e426817d00923d3c04e401f800e09e4249808b0f3e192c0be801f0139022e003849304f208f4051825080fb00bc1f4860704b501b601d806d0b3201f4041c6070c06125a03ec59900fa181c38884d1031d01f62cc836304ea07cc30380a880db09d41b181f302be0784111401f800e15ec0af801f0b661e7c3c0806b839213c2033c15f017e031201ec15f1e1500ee13a83630076078c87d403b800e019c01e80050076008c017836303e6) (ReplayFast.packedGroup 6 0xd941ec805a80370124047808b03fa0bdc09d82e905ca0bc400e801b05da005c0218d990b76023c1f4808b03ca181402580810a460944093873502c9006e045808f02760ba417282f10036007604785db01cd006e022800c802f181c0064011811e022c2ce400d811e0072005c0bf02cd002636784b102f5000e3d3873d000500060048021064e023c000807d01bd000638881e9064e0784116860303ca17cc1b4807f00220004005800c80071cbc6194001811e10e4011804d0fe21314353842b01ca1c7c001867700023fe2004c603064e1c4402e8021011e006c24b802d002e002200dc0af0f6500460f281e10035002e19381e50c060c7c1928711013a07a43878009001616640bc81a5002230ba010c3270039005e21b871f0f6500260f281e9064e19c40478009002e20fc09485db01fe00843178190802f19dc001400b811e058400b815f00fa3d1c25e4009811e1c3c0048fed1e8e13c40058179064a0722040c0d11e2e0e140b7407b803e309201ac03517f60c5c5e440738dfe01cc3a7815a80e71ce4612407184d2041c64f406d82662b4439c80f480030004104820c80030294000406380d6040a02dc0d50a060592023c251070a093c1a181f91e121132021c409025500e601781670c06047a01ac30f1bd500ce18881c48053176c007401f803e1bfc003803d005e042c1f487390119007e301801f005e309a00fc08902d61ccc651909f1626294c133897b1cba31c40398619013e1744141801f0e66328c84f8b13013e099c1b8838d0efe1eac3ee80f1042640c403d819b060605040de827d03d5007e3c590c9013500560968d64801b125c003c07d005e180c0148605000e3ccc006801500e209f4128401580da18147e680151ed5001e006852b0a6600e401a80330c0a1a1c346800902be397412d80c50332016c003809308a500360268605008e1a34343806d0146010c01c802904b606640478007003e209407b821f001a04da023c043005200f402380490a71011e3028f3306820d1c1e9827d049d010e01486050d0e096c07c85ef045a12ac09040398d1a00a401c8681043e010c0658f63223a02443b04043807200a4340821f008601b4128868703a6018c19a838504aa077c04b40398d0200e4019804702fa00a40ec825080c71b741298fd7067202cc04b40398066011c0be804300521a0401c81d900c500e6019868100da05f40218335012e3eac01486870071018e036824f0af20ce47d58096808f09f40144043805209f4019804302fa192c01481d90101010e32580291f921a340de8080806b181400e806d0c0a00d4061804700da181401a80c3012e02b4197833b0182131425287f101d202ac7e480e11f7500d6302806d036d00ce302802900da028c01a4029805200cc017860500c6180c13b80d6805300bc302806d0066025453d8a9500c621a4021807f08ca03bc014877e812b0254301873902c90256031806d008600cc302807f08ca03bc3bf88090c061ce455782911505010e0198a970c060572019c04300c6033c0198095213e180c0c14095819e018c019856d00860df4036860500fe119404a831d038e1d1c56d8b5f013e03c4301878301e61f8c8184095812a2bcc1308ada812b099c12e8b4480bf096c07c40338c0a01b403f846506fa430c054826704c200cc56c909f0e662d8a019c60500da01fc232804306fa430c054826704c241643c88763017203ac04c856d081a116c1e3811d01f20254019832f020100ce133826100fe00f40b0803300be1154080c73315c900ce09881a50065025612c803d00da18141b1809703ae016c04a81310d0e42c400b40a980860df403690590f221d8c302807f08ca02e40758099218609643ca856d02b200f4080909f06c6025c0248109073610345a8815708b6169c1e3849f09de08cc79280a900bd0426232806d0086181403f837d218602e40758101213e180c0b3410183960e6c0c0406380c6040401789fc82030404031c06d028a010c08284650e72180c031410588ca28441cd8a2e82031ce43018a0281ff3fb40bf83d881eb04cc54f40f382ca0c5c43440e780b20f8403a830081bf3d8403340d981b20fe406f812e81b72adc2368aae81af2a841308a82818f1ccc56a40bf88da031205ec73905a9026e0fd8be280e7119401e810b005e03e40258073182228bc1478601011b140c613407381f2012c1b88073011a32143c6878b0f5a1f7439c8a5318e21ccc6518713213e0d9c72e8b130c32027c133834d2062171c10a839102822dac0f685111749023639c808980fa2ada039c6030097012c0278073004a04140448c930e7204947be84fb191902260258465017d01ce02580250e7a0412027c31302120512025c04b0626013c017855d0209013e025831308fe29543a4802f0209012e13d814508ee1cbc639403f8e5e30a201ac1e703b61854128400d8dde1622001c003048e00d2001c0350006003412f8edc806b000c0068d77048235fa006c003035600d409f804b001a01b40aa8729007d012e00181ac801b000c006803505fe3d440db8d99098a01fc025868d02aa079405581430e3a01cc0fe404b81ea089c0a440358b76012c2ec83690092008c0068003048e00d2025c00d0006026c1238b0b009600d60a88e26801b000c6bb81ab009e003437f87110e1e))) (q (q (ReplayFast.packedGroup 6 0x1ec0138001002a01f40178031009a0d4c059807f0ad201bc0ac808106fa0234058808f0f1a080c3ad828b003a01741ae80430eea00fa00ac02300030044013807f000200bc1f4807b0076015c034807900c6033c0bb84d50029018e03f8d2b026200fe0d28002804b00bc01f40138e66004a008c02f013e00941f4807d0021007e04e801e80b31cf401b40118e2602e4008805500b215ac040836f011210f403180a100e202c2044c0550022024c3c887630f0602042b58037011202ac03a80a3008f00b405080a9008d02e605c806d013a024439e8c1a817310f40318071014201b41be809d0ad60204058409d8e7a056a024c7330091010e5cd872f00a500a602b872f16a10036399809c8017010c042801880130034014400780160022001c007000502de00580de80e3001c038802880db001c03640b5800e05a2027c007009d02ce00381068097001c025406f800e01ba058c1c7005102be0868028815b001c7fc40ab800e067a03fc07f005102a611f802880d3001c03440a78f3200a2052c1730051028e00380cc814300a400381f4813f001c11b409d800e05c204dc007104d025e4028028812b001c0c84093a12a00a2048c2df0051023e0758028811b449c014408b800e24e2044d1470051021e8298028810b099c0144081817200a203cc0bb005101de04f802880eb001c5fd407381da00a2033c0070cc90196003864880c3001c336405d800e2f2202dc007185d01660038ad080af001c5a64055800e310a029c00700c901460058538809b001c57d4049800e2caa023c007165101161358028808709b4014404188ee00a201dc00701a100de003827a806b001c5c34031800e3112015c00b00cd008e0588022805300ac017802900fa27f2014c007001600ac017871d0f6642ac0578713007600a40a2805d02b20df42b68f7d1eaa397451886af0a8228bc082840d0ca600144138939042214e424f80a1204e1f4405a879510aa43243958a1f0da6090a016ceff000900ae003810e805300a4003805280530d9c01780b7000e1c72013c00b01a5008e0d38004803f007c7ea4021803e01ca00ec31f010d006e1be87d88033001c0b140178076177a009c01f1941004600f8c9e801f1a5c07d400d850a430a003c00b007a001c033400b805e023c1f4800b0c0a096a005c00f001a002c00b808f07d2022c008813b0dee004c064811502461c246e44013802e003400980b90e39004e039801a8023004400d8011001a005c38e80b900e50046008800d06fa005c009879310b61f6400c80cd0e7201a200cc00d06fa0044009879310b6023c00b87d90ca208dc007800b070a06f412b83391fce3a0c0714013801a0df4047904d07d10046007800d06fa002c00b808f07d2022c2ad86d30daa004402c82fd010a04e407b829905f60e1401880cd02ca37b46fa8dc305121c7411b814f087a012c8154011811e0fa436a86d3001a0df400b855b0022046c00c801d02ea004c3c886510ec61c7411b80211faa310c8a3827b087a07d401982b900c9008604783e90daa1b4c007800d002e1cf40ad847705be01dc60d806b0a45007604783e90daa006e006801701161c7405c80550e7a3f52009c729001e023c00983e88033023c1f486d5001e005c04580d1019a0594009c4d91bfd004604783e90daa1b4c007800b002e022c77d80d1019a059400884df1bfd004604580d1019a05946e7400f8016023c04580cf05ee003c0088efb0025004604580cf0036092c00580110031006e007800b011e022c17b82fd003300a4009c00f011e022c17b80b5001a002c00b83e91e461e4c42d801308d200ac01a8e4a802700341be8017011e1cf4028815b0ca61f62007c08f01160bdc067800b002e1bdc0078fb70bb200da007c08f002e1bdc0458fe0801b003405e800d0e72003c00f8007011e0fa400686d50016005c04585270e1200641b3909f12f629d454a846d0d463b2c53d86f70bbe0046047808b04fa3d943b082f70fc1003e00b808b00d9003600b808b00da005c0458aa1018e005c005808b1542280c0248ab7213e25ec53c80db155e099c351809f150609f474f8da902a605340af80111c1d002e047805f002e181411b81e5001e3d543028049001a002c00b808f07d2022c29783c508820b3419782bb0e1a3ebc08c8f6301b21c72007cf550c0a0124006800b011e0e0c80887eb0bea3e4401380750082003c32181910025003e0258134801b005c72e8605046d002e0f480490036005c04783e90a4e14b400e84810086008406e800f0652045c26786c5030600341da800a801f023c00e848107d2006c01080dd008616ec04580cf002e008c0ec804b008a07940078841008d008e1c2853104fa076419b8301068608c2010c08f003a1204021808b019e00a404780170bb21bcc2cf86f705de3a0c2dd88371e3607948ab83b50c92044200ec01b002e023c1f4808b0a4e14b400e86f7074e3a0c17784cb0052182c41b8f1b03ca09441da804b063201840ca80310e721d1a00ec01b002e023c045801d00ae0ca40ec8023004200a6302800c8043005c30580208047005c293852d099613e42664021811e0fa406e80790096029c254401d811e0fa400b801b003a008401481e506ca148402588e10a0600c2010c0dd00860b4c025401d811e022c2f781e50c0a) (ReplayFast.packedGroup 4 0xf4015800b000e00da005c02f007a00ac39e80048013000c040806c800b000c0008aa1000a306c003c06b04b500160018c2701220152001c005000642ac01e800d005e000426b8f551efa397435b86af000e13ec0e64005801a016439e8004800f1c4c045821100a2001c00787f8800b000c855800109ae014c03e8f551efa3974350861906220044002800b003200cc03b82db06e20022008c0032156014c188834b005e000426b80b5014a13ec16d400380061ccc009400380261cf40178011001a00e4025800109ae01f40378081012625cc1cd87910f16000c01a87830fba007401d82c50015004e0178011001a00e403e806f002602440184013805e0044000856300fa01bc040800d0072103402580970f221d8c22f80690f1a1ffc3ca815909ae169c043849f0942000c77e80050e5e0062008c0110e7a004a008cc290e5e01ea006c00109ae009c02f4001802200540898000801308a41c8400180020034012807d008200bc037856b007e009c03f80a70052008c1be800880470114011872f15fd00fe017806f012200e2006c73d000300bc0008013002a009c03f807d00de0dbc004800d010a008c024403b810a0014024401d80de0dbc0398391013201dc02981a7015900060008015802200bc03e8083016d0006008802f07d2)) (q (ReplayFast.packedGroup 3 0x15ac04f837d011a1e443c9876310b6002c0068027016602c412c8095001e00040018e5d0c563d541b38713000e02042b5865100ce005c22f801b0572102c36a8f9301fa03e2007c1bd070a3974315836702d61d84128834303f23c2418085d902d900360268007011a1e443c18e5d1eaa16fc040804f006e026c032839b0152184c02b82590ec1002e3898007087a00b4027803700d2103405740098e720002003c001005e0082002c7350001000e37f800180fa000c017801f005e000c0368007081a00bc00480010ac600f4015800508ca024c3c887830ec6117c048802f000602ac03a809f01461c4c02340078002) (ReplayFast.packedGroup 1 0x178003000201f40364001805e001400180010012001c030809f0a2e014c319850d00b5001e00180070102))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25644 : (runProg 6 (evenMask 217) (s25644,get4 s25644 0) p25644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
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
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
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
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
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
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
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
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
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
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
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
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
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
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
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
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h44 h63 h64 h72 h76 h78 h80 h84 h103 h108 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u52 := (R u116 Z2628 116)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s25644 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3674,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1096,(R Z4780 u72 72),Z1096,Z1096⟩,⟨(R u116 Z1856 116),Z5708,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2671 116),Z7143,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4023 u72 72),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1238 84),Z5231,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2047,Z5807,Z2047,Z2047⟩,⟨(R u116 Z2872 116),Z7542,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R u65 Z452 65),Z4408,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,Z5468,Z1412,Z1412⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6552,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,(R u44 Z3055 44)⟩,⟨⟨Z768,Z4578,Z768,Z768⟩,⟨(R u93 Z1581 93),Z5578,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),Z6859,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1140,(R Z4839 u72 72),Z1140,Z1140⟩,⟨Z1945,(R Z5726 u103 103),Z1945,Z1945⟩,⟨Z2752,Z7240,Z2752,Z2752⟩⟩,⟨⟨(R Z269 u14 14),Z4202,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1307,Z5265,Z1307,Z1307⟩,⟨(R u45 Z2084 45),(R Z5833 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,Z7638,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z518 12),Z4458,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u84 Z1450 84),Z5497,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2306 45),Z6737,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z904 u20 20),(R Z4623 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5620,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),Z6959,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3855,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1174,(R Z4864 u72 72),Z1174,Z1174⟩,⟨Z1969,Z5745,Z1969,Z1969⟩,⟨Z2779,Z7340,Z2779,Z2779⟩⟩,⟨⟨Z323,Z4238,Z323,Z323⟩,⟨Z1355,Z5296,Z1355,Z1355⟩,⟨Z2171,Z5863,Z2171,Z2171⟩,⟨Z2989,Z7680,Z2989,Z2989⟩⟩,⟨⟨Z564,Z4516,Z564,Z564⟩,⟨(R u93 Z1492 93),Z5532,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),Z6774,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u64 Z3275 64)⟩,⟨⟨(R u84 Z969 84),Z4659,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1761,Z5653,Z1761,Z1761⟩,⟨(R u113 Z2554 113),Z7045,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3983 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1209,(R Z4889 u72 72),Z1209,Z1209⟩,⟨Z2002,Z5780,Z2002,Z2002⟩,⟨Z2817,Z7501,Z2817,Z2817⟩⟩,⟨⟨Z365,Z4352,Z365,Z365⟩,⟨Z1385,Z5427,Z1385,Z1385⟩,⟨Z2215,Z6189,Z2215,Z2215⟩,⟨(R u63 Z3018 63),Z7774,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4542,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 Z1533 93),Z5556,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2386 45),Z6831,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3333⟩,⟨⟨(R u116 (R u84 Z1030 84) 116),Z4699,(R u116 (R u84 Z1030 84) 116),(R u116 (R u84 Z1030 84) 116)⟩,⟨(R Z1817 u103 103),(R Z5683 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),Z7095,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,(R Z4806 u72 72),Z1108,Z1108⟩,⟨(R Z1866 u108 108),Z5712,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u116 Z2675 116),Z7165,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4032 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1251 u72 72),Z5248,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2052,Z5812,Z2052,Z2052⟩,⟨(R u116 Z2879 116),Z7567,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨(R u12 Z473 12),Z4422,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1417,Z5474,Z1417,Z1417⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6714,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,(R u64 (R u44 Z3071 44) 64)⟩,⟨⟨(R u80 Z813 80),Z4584,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1593 93),Z5584,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2497 49),Z6888,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3434⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨Z1145,(R Z4846 u72 72),Z1145,Z1145⟩,⟨Z1950,(R Z5730 u103 103),Z1950,Z1950⟩,⟨Z2764,Z7268,Z2764,Z2764⟩⟩,⟨⟨Z283,Z4211,Z283,Z283⟩,⟨Z1316,Z5274,Z1316,Z1316⟩,⟨(R u109 Z2116 109),Z5840,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2965,Z7643,Z2965,Z2965⟩⟩,⟨⟨Z531,(R Z4482 u103 103),Z531,Z531⟩,⟨(R Z1462 u76 76),Z5503,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2314 109),Z6743,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 (R u63 Z3216 63) 64)⟩,⟨⟨(R u84 Z921 84),(R Z4635 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1712,Z5634,Z1712,Z1712⟩,⟨(R u113 Z2521 113),Z6974,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1191,(R Z4872 u72 72),Z1191,Z1191⟩,⟨Z1974,Z5756,Z1974,Z1974⟩,⟨Z2783,Z7348,Z2783,Z2783⟩⟩,⟨⟨(R Z347 u72 72),Z4243,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1359,Z5301,Z1359,Z1359⟩,⟨Z2182,Z5980,Z2182,Z2182⟩,⟨Z2994,Z7708,Z2994,Z2994⟩⟩,⟨⟨(R u12 Z573 12),(R Z4523 u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5536,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2357 109),Z6801,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u64 Z3279 64)⟩,⟨⟨Z980,Z4667,Z980,Z980⟩,⟨Z1770,Z5659,Z1770,Z1770⟩,⟨(R u113 Z2558 113),Z7057,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4002 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1216,(R Z4894 u72 72),Z1216,Z1216⟩,⟨Z2032,Z5786,Z2032,Z2032⟩,⟨(R Z2836 u103 103),Z7507,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z374 u16 16),Z4360,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1392,Z5444,Z1392,Z1392⟩,⟨Z2234,Z6408,Z2234,Z2234⟩,⟨Z3033,Z7810,Z3033,Z3033⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4547,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1553,(R Z5562 u103 103),Z1553,Z1553⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6839,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3343⟩,⟨⟨(R u116 (R u84 Z1035 84) 116),Z4704,(R u116 (R u84 Z1035 84) 116),(R u116 (R u84 Z1035 84) 116)⟩,⟨Z1822,Z5689,Z1822,Z1822⟩,⟨(R u113 Z2617 113),Z7110,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1117,(R Z4815 u72 72),Z1117,Z1117⟩,⟨(R u45 Z1886 45),(R Z5717 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2713 113),Z7183,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4038 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1261 29),Z5256,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2070,(R Z5823 u103 103),Z2070,Z2070⟩,⟨Z2893,Z7588,Z2893,Z2893⟩⟩,⟨⟨Z495,(R Z4439 u103 103),Z495,Z495⟩,⟨(R u12 Z1425 12),(R Z5483 u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6720,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,(R u116 Z3093 116)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4595,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1627 u16 16),Z5595,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2508 113),Z6893,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1149,(R Z4852 u72 72),Z1149,Z1149⟩,⟨Z1956,Z5735,Z1956,Z1956⟩,⟨Z2771,Z7311,Z2771,Z2771⟩⟩,⟨⟨(R u78 Z293 78),(R Z4223 u103 103),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1329,(R Z5286 u103 103),Z1329,Z1329⟩,⟨Z2133,Z5848,Z2133,Z2133⟩,⟨Z2975,Z7650,Z2975,Z2975⟩⟩,⟨⟨Z556,Z4500,Z556,Z556⟩,⟨(R u29 Z1477 29),Z5516,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z6753,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨Z934,(R Z4640 u103 103),Z934,Z934⟩,⟨Z1736,Z5640,Z1736,Z1736⟩,⟨(R u49 Z2530 49),Z6990,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1197,(R (R Z4879 u72 72) u103 103),Z1197,Z1197⟩,⟨Z1984,(R Z5765 u103 103),Z1984,Z1984⟩,⟨Z2787,Z7368,Z2787,Z2787⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4314,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1368,Z5307,Z1368,Z1368⟩,⟨(R Z2186 u108 108),Z5996,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2998,Z7736,Z2998,Z2998⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4530,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 Z1507 29),Z5540,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),Z6819,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u84 Z1018 84),Z4683,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1789,Z5665,Z1789,Z1789⟩,⟨(R u49 Z2589 49),Z7066,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4012 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1224 u20 20),(R Z4899 u72 72),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2036,(R Z5793 u103 103),Z2036,Z2036⟩,⟨Z2840,Z7513,Z2840,Z2840⟩⟩,⟨⟨(R Z379 u16 16),Z4378,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1396,Z5455,Z1396,Z1396⟩,⟨(R Z2238 u108 108),Z6480,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3045⟩,⟨⟨(R Z747 u16 16),(R Z4559 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5568,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2412 109),Z6845,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3357⟩,⟨⟨(R u29 Z1050 29),Z4714,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u44 Z1833 44),Z5695,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u116 Z2662 116),Z7120,(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1128,(R Z4823 u72 72),Z1128,Z1128⟩,⟨(R Z1920 u103 103),Z5721,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2734,Z7207,Z2734,Z2734⟩⟩,⟨⟨Z247,(R Z4043 u72 72),Z247,Z247⟩,⟨(R u93 Z1292 93),Z5261,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5828 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u113 Z2928 113),Z7625,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z509 u76 76),Z4451,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u84 Z1441 84),Z5491,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2299 45),Z6726,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3158⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4607,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5605,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),Z6946,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3843,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1167,(R Z4856 u72 72),Z1167,Z1167⟩,⟨Z1963,Z5740,Z1963,Z1963⟩,⟨Z2775,Z7333,Z2775,Z2775⟩⟩,⟨⟨Z309,Z4233,Z309,Z309⟩,⟨Z1346,(R Z5290 u103 103),Z1346,Z1346⟩,⟨(R u44 Z2151 44),Z5855,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2984,Z7657,Z2984,Z2984⟩⟩,⟨⟨(R Z560 u76 76),Z4508,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1486 93),Z5526,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6767,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R Z959 u20 20),Z4651,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1752,Z5645,Z1752,Z1752⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7012,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3884,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1201,(R Z4884 u72 72),Z1201,Z1201⟩,⟨Z1998,Z5772,Z1998,Z1998⟩,⟨(R u63 Z2802 63),Z7490,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z357,Z4332,Z357,Z357⟩,⟨Z1381,Z5422,Z1381,Z1381⟩,⟨(R u44 Z2197 44),Z6045,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3009,Z7759,Z3009,Z3009⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4536,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5547,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6825,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3320⟩,⟨⟨(R u116 (R u84 Z1024 84) 116),Z4694,(R u116 (R u84 Z1024 84) 116),(R u116 (R u84 Z1024 84) 116)⟩,⟨(R Z1812 u103 103),Z5669,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7085,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3596⟩⟩,⟨⟨⟨Z139,(R (R Z4018 u72 72) u103 103),Z139,Z139⟩,⟨Z1231,Z5219,Z1231,Z1231⟩,⟨Z2041,Z5799,Z2041,Z2041⟩,⟨(R u64 Z2860 64),Z7526,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4402,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,Z5459,Z1407,Z1407⟩,⟨(R u44 Z2243 44),Z6517,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3049⟩,⟨⟨(R u80 Z756 80),Z4567,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1567 29),Z5573,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6852,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,Z3375⟩,⟨⟨(R u93 Z1082 93),Z4724,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,Z5700,Z1848,Z1848⟩,⟨(R u116 (R u84 Z2667 84) 116),Z7132,(R u116 (R u84 Z2667 84) 116),(R u116 (R u84 Z2667 84) 116)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1098,(R Z4781 u72 72),Z1098,Z1098⟩,⟨Z1857,(R Z5709 u103 103),Z1857,Z1857⟩,⟨(R u116 (R u84 Z2672 84) 116),Z7147,(R u116 (R u84 Z2672 84) 116),(R u116 (R u84 Z2672 84) 116)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4027 u72 72),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1240 84),Z5232,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2048,Z5808,Z2048,Z2048⟩,⟨(R u116 Z2873 116),Z7543,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨(R Z455 u77 77),Z4410,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1413,Z5469,Z1413,Z1413⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6681,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,(R u64 (R u44 Z3058 44) 64)⟩,⟨⟨(R Z776 u77 77),Z4579,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1582 93),Z5579,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2492 49),Z6874,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1142,(R Z4842 u72 72),Z1142,Z1142⟩,⟨Z1947,(R Z5727 u103 103),Z1947,Z1947⟩,⟨Z2754,Z7243,Z2754,Z2754⟩⟩,⟨⟨Z270,Z4203,Z270,Z270⟩,⟨Z1309,Z5266,Z1309,Z1309⟩,⟨(R u45 Z2096 45),(R Z5835 u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2958,Z7639,Z2958,Z2958⟩⟩,⟨⟨(R u12 Z519 12),Z4460,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1452,Z5499,Z1452,Z1452⟩,⟨(R u45 Z2310 45),Z6738,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z906 u20 20),(R Z4627 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5627 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),Z6971,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1175,(R Z4865 u72 72),Z1175,Z1175⟩,⟨Z1971,Z5747,Z1971,Z1971⟩,⟨Z2780,Z7341,Z2780,Z2780⟩⟩,⟨⟨Z325,Z4239,Z325,Z325⟩,⟨Z1356,Z5298,Z1356,Z1356⟩,⟨Z2172,Z5864,Z2172,Z2172⟩,⟨Z2990,Z7688,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z567 12),Z4518,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1493 93),Z5533,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),Z6775,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u84 Z970 84),Z4662,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1762,(R Z5655 u103 103),Z1762,Z1762⟩,⟨(R u113 Z2555 113),Z7049,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3564⟩⟩,⟨⟨⟨Z113,(R Z3990 u72 72),Z113,Z113⟩,⟨Z1210,(R Z4890 u72 72),Z1210,Z1210⟩,⟨Z2003,Z5781,Z2003,Z2003⟩,⟨Z2820,Z7502,Z2820,Z2820⟩⟩,⟨⟨Z366,Z4354,Z366,Z366⟩,⟨Z1388,Z5428,Z1388,Z1388⟩,⟨Z2229,Z6356,Z2229,Z2229⟩,⟨Z3023,Z7787,Z3023,Z3023⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4543,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5557,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2393 45),Z6834,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3335⟩,⟨⟨(R u116 (R u84 Z1031 84) 116),Z4700,(R u116 (R u84 Z1031 84) 116),(R u116 (R u84 Z1031 84) 116)⟩,⟨Z1818,(R Z5684 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z7099,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1111,(R Z4808 u72 72),Z1111,Z1111⟩,⟨Z1871,Z5713,Z1871,Z1871⟩,⟨Z2681,Z7176,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z221 65),(R Z4034 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,Z5253,Z1254,Z1254⟩,⟨Z2056,Z5814,Z2056,Z2056⟩,⟨Z2882,Z7568,Z2882,Z2882⟩⟩,⟨⟨(R u12 Z475 12),Z4426,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1419 12),Z5476,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6715,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,(R u116 Z3080 116)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4590 u103 103),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R Z1604 u127 127),Z5587,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2505 49),Z6889,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1146,(R Z4849 u72 72),Z1146,Z1146⟩,⟨Z1951,Z5732,Z1951,Z1951⟩,⟨Z2768,Z7285,Z2768,Z2768⟩⟩,⟨⟨(R u78 Z290 78),Z4215,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1321,Z5280,Z1321,Z1321⟩,⟨(R u109 Z2121 109),Z5843,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2967,Z7644,Z2967,Z2967⟩⟩,⟨⟨Z550,Z4494,Z550,Z550⟩,⟨(R u29 Z1469 29),Z5504,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z6744,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u84 Z922 84),(R Z4636 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1723,Z5635,Z1723,Z1723⟩,⟨(R u49 Z2527 49),Z6980,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,(R Z4873 u72 72),Z1193,Z1193⟩,⟨Z1975,Z5758,Z1975,Z1975⟩,⟨Z2784,Z7351,Z2784,Z2784⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4244,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1360,Z5303,Z1360,Z1360⟩,⟨(R Z2183 u108 108),Z5984,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2995,Z7710,Z2995,Z2995⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z4524 u103 103),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u29 Z1501 29),Z5537,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),Z6806,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u64 Z3280 64)⟩,⟨⟨Z988,Z4679,Z988,Z988⟩,⟨Z1786,Z5660,Z1786,Z1786⟩,⟨Z2575,Z7059,Z2575,Z2575⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4006 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1217,(R Z4895 u72 72),Z1217,Z1217⟩,⟨Z2033,(R Z5790 u103 103),Z2033,Z2033⟩,⟨(R (R Z2837 u103 103) u127 127),Z7508,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z375 u16 16),Z4362,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1393,Z5449,Z1393,Z1393⟩,⟨Z2235,Z6449,Z2235,Z2235⟩,⟨Z3034,Z7813,Z3034,Z3034⟩⟩,⟨⟨Z724,Z4548,Z724,Z724⟩,⟨(R u29 Z1554 29),(R Z5563 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2397 45),Z6840,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3351⟩,⟨⟨(R u84 Z1036 84),Z4710,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u44 Z1823 44),Z5690,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u116 Z2659 116),Z7113,(R u116 Z2659 116),(R u116 Z2659 116)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1118,(R Z4819 u72 72),Z1118,Z1118⟩,⟨(R u109 Z1905 109),Z5718,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),Z7202,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4039 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),Z5258,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2073,(R Z5824 u103 103),Z2073,Z2073⟩,⟨(R u49 Z2895 49),Z7592,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u78 Z502 78),Z4442,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1426,(R Z5485 u103 103),Z1426,Z1426⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6721,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4599,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1638 80),Z5598,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2509 113),Z6897,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1154,(R Z4853 u72 72),Z1154,Z1154⟩,⟨Z1957,Z5736,Z1957,Z1957⟩,⟨Z2772,Z7312,Z2772,Z2772⟩⟩,⟨⟨(R Z296 u72 72),Z4226,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1330,(R Z5287 u103 103),Z1330,Z1330⟩,⟨Z2136,Z5850,Z2136,Z2136⟩,⟨Z2978,Z7652,Z2978,Z2978⟩⟩,⟨⟨Z557,Z4502,Z557,Z557⟩,⟨(R (R u29 Z1483 29) u61 61),Z5517,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2322 109),Z6754,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨Z936,(R Z4642 u103 103),Z936,Z936⟩,⟨Z1737,Z5641,Z1737,Z1737⟩,⟨(R u49 Z2531 49),Z6996,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1198,(R (R Z4880 u72 72) u103 103),Z1198,Z1198⟩,⟨Z1989,Z5769,Z1989,Z1989⟩,⟨(R u63 Z2795 63),Z7375,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z352 u103 103),Z4318,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1369,Z5308,Z1369,Z1369⟩,⟨Z2187,Z6012,Z2187,Z2187⟩,⟨Z2999,Z7737,Z2999,Z2999⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4531,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u29 Z1509 29),(R Z5543 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6820,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u64 Z3284 64)⟩,⟨⟨(R u116 (R u84 Z1019 84) 116),Z4686,(R u116 (R u84 Z1019 84) 116),(R u116 (R u84 Z1019 84) 116)⟩,⟨Z1791,Z5666,Z1791,Z1791⟩,⟨(R u49 Z2590 49),Z7082,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4014 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1226 u20 20),(R Z4901 u72 72),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2037,(R Z5794 u103 103),Z2037,Z2037⟩,⟨Z2844,Z7514,Z2844,Z2844⟩⟩,⟨⟨Z406,Z4384,Z406,Z406⟩,⟨Z1400,(R Z5456 u103 103),Z1400,Z1400⟩,⟨(R Z2239 u108 108),Z6488,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3046 u127 127)⟩,⟨⟨(R Z748 u16 16),(R Z4560 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),Z5569,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),Z6846,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3359⟩,⟨⟨(R u93 Z1070 93),Z4716,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1836 44),Z5696,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u116 (R u84 Z2663 84) 116),Z7123,(R u116 (R u84 Z2663 84) 116),(R u116 (R u84 Z2663 84) 116)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3726,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1131,(R Z4824 u72 72),Z1131,Z1131⟩,⟨Z1924,Z5722,Z1924,Z1924⟩,⟨Z2742,Z7227,Z2742,Z2742⟩⟩,⟨⟨Z250,Z4194,Z250,Z250⟩,⟨(R u93 Z1293 93),Z5262,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5829 u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u113 Z2934 113),Z7633,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,Z4452,Z512,Z512⟩,⟨(R u84 Z1444 84),Z5494,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2301 45),Z6731,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u64 Z3169 64)⟩,⟨⟨Z883,Z4610,Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5606,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),Z6947,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3847,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1169,(R Z4857 u72 72),Z1169,Z1169⟩,⟨Z1966,Z5741,Z1966,Z1966⟩,⟨Z2776,Z7334,Z2776,Z2776⟩⟩,⟨⟨Z310,Z4234,Z310,Z310⟩,⟨Z1349,Z5293,Z1349,Z1349⟩,⟨(R u44 Z2152 44),Z5857,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2985,Z7658,Z2985,Z2985⟩⟩,⟨⟨(R Z561 u76 76),Z4513,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1488 93),Z5527,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,Z6768,Z2329,Z2329⟩,(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨(R Z960 u20 20),Z4654,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1755,Z5647,Z1755,Z1755⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7029,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3885,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1203,(R Z4885 u72 72),Z1203,Z1203⟩,⟨Z1999,Z5775,Z1999,Z1999⟩,⟨Z2803,Z7491,Z2803,Z2803⟩⟩,⟨⟨Z359,Z4346,Z359,Z359⟩,⟨Z1382,(R Z5423 u103 103),Z1382,Z1382⟩,⟨(R u44 Z2198 44),Z6056,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3011 63),Z7761,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4538,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1530 93),Z5548,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2382,Z6826,Z2382,Z2382⟩,Z3325⟩,⟨⟨(R u116 (R u84 Z1025 84) 116),Z4695,(R u116 (R u84 Z1025 84) 116),(R u116 (R u84 Z1025 84) 116)⟩,⟨(R Z1813 u103 103),Z5670,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7086,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3613⟩⟩,⟨⟨⟨Z141,(R (R Z4019 u72 72) u103 103),Z141,Z141⟩,⟨(R u84 Z1232 84),Z5224,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2043,Z5802,Z2043,Z2043⟩,⟨(R Z2863 u52 52),Z7531,(R Z2863 u52 52),(R Z2863 u52 52)⟩⟩,⟨⟨(R u65 Z441 65),Z4403,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1408,Z5460,Z1408,Z1408⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6520,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,(R Z3050 u127 127)⟩,⟨⟨(R u80 Z757 80),Z4572,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5574,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u80 Z2470 80),Z6853,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3384⟩,⟨⟨(R u93 Z1083 93),(R Z4772 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u116 Z1850 116),Z5702,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2668 116),Z7133,(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3677,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1101,(R Z4799 u72 72),Z1101,Z1101⟩,⟨(R u116 Z1860 116),Z5710,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u84 Z2673 84) 116),Z7148,(R u116 (R u84 Z2673 84) 116),(R u116 (R u84 Z2673 84) 116)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4030 u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1242,Z5242,Z1242,Z1242⟩,⟨Z2049,Z5809,Z2049,Z2049⟩,⟨Z2876,Z7544,Z2876,Z2876⟩⟩,⟨⟨Z459,Z4412,Z459,Z459⟩,⟨Z1414,Z5470,Z1414,Z1414⟩,⟨(R u44 Z2253 44),Z6684,(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R u64 Z3059 64)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4580,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u93 Z1590 93),Z5581,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),Z6875,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1143,(R Z4844 u72 72),Z1143,Z1143⟩,⟨Z1948,(R Z5728 u103 103),Z1948,Z1948⟩,⟨Z2762,Z7249,Z2762,Z2762⟩⟩,⟨⟨(R u78 Z281 78),Z4206,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1311,Z5272,Z1311,Z1311⟩,⟨(R u109 Z2110 109),Z5838,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2959,Z7640,Z2959,Z2959⟩⟩,⟨⟨(R u12 Z520 12),Z4462,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u84 Z1454 84),Z5500,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6739,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z907 u20 20),(R Z4631 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5629 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),Z6972,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1184,(R Z4866 u72 72),Z1184,Z1184⟩,⟨Z1972,Z5748,Z1972,Z1972⟩,⟨Z2781,Z7344,Z2781,Z2781⟩⟩,⟨⟨Z340,Z4240,Z340,Z340⟩,⟨Z1357,Z5299,Z1357,Z1357⟩,⟨Z2179,Z5866,Z2179,Z2179⟩,⟨Z2991,Z7692,Z2991,Z2991⟩⟩,⟨⟨(R u12 Z568 12),Z4519,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1495 93),(R Z5534 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),Z6794,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u64 Z3277 64)⟩,⟨⟨(R u84 Z971 84),Z4664,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1763,Z5657,Z1763,Z1763⟩,⟨(R u113 Z2556 113),Z7054,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3994 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1211,(R Z4891 u72 72),Z1211,Z1211⟩,⟨Z2030,Z5783,Z2030,Z2030⟩,⟨(R (R Z2834 u103 103) u127 127),Z7503,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z369,Z4356,Z369,Z369⟩,⟨Z1389,Z5429,Z1389,Z1389⟩,⟨Z2232,Z6372,Z2232,Z2232⟩,⟨Z3028,Z7789,Z3028,Z3028⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4544,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u93 Z1535 93),(R Z5560 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6835,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3337⟩,⟨⟨(R u116 (R u84 Z1033 84) 116),Z4702,(R u116 (R u84 Z1033 84) 116),(R u116 (R u84 Z1033 84) 116)⟩,⟨Z1819,(R Z5685 u103 103),Z1819,Z1819⟩,⟨(R u113 Z2615 113),Z7107,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R Z4809 u72 72),Z1114,Z1114⟩,⟨(R u45 Z1873 45),Z5714,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2682 49),Z7177,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4035 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),Z5254,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2067,(R Z5819 u103 103),Z2067,Z2067⟩,⟨(R u116 Z2885 116),Z7569,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨(R u78 Z491 78),Z4434,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1420,Z5477,Z1420,Z1420⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6717,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,Z3082⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4591 u103 103),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1606,Z5593,Z1606,Z1606⟩,⟨(R u113 Z2506 113),Z6890,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1147,(R Z4850 u72 72),Z1147,Z1147⟩,⟨Z1953,Z5733,Z1953,Z1953⟩,⟨Z2769,Z7307,Z2769,Z2769⟩⟩,⟨⟨(R u78 Z291 78),Z4216,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1327,Z5281,Z1327,Z1327⟩,⟨(R u109 Z2122 109),Z5844,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2970,Z7647,Z2970,Z2970⟩⟩,⟨⟨Z551,Z4496,Z551,Z551⟩,⟨(R u29 Z1470 29),Z5506,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),Z6748,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨Z926,(R Z4638 u103 103),Z926,Z926⟩,⟨Z1734,Z5638,Z1734,Z1734⟩,⟨(R u49 Z2528 49),Z6984,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1195,(R (R Z4876 u72 72) u103 103),Z1195,Z1195⟩,⟨Z1976,(R Z5763 u103 103),Z1976,Z1976⟩,⟨Z2785,Z7357,Z2785,Z2785⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4246,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1362,Z5304,Z1362,Z1362⟩,⟨(R Z2184 u108 108),Z5988,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2996,Z7725,Z2996,Z2996⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4526,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u29 Z1502 29),Z5538,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6813,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u64 Z3281 64)⟩,⟨⟨(R u84 Z1016 84),Z4680,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1787,Z5663,Z1787,Z1787⟩,⟨(R u49 Z2587 49),Z7060,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4007 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1221,(R Z4896 u72 72),Z1221,Z1221⟩,⟨Z2034,(R Z5791 u103 103),Z2034,Z2034⟩,⟨(R (R Z2838 u103 103) u127 127),Z7509,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z377 u16 16),Z4370,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1394,Z5450,Z1394,Z1394⟩,⟨(R Z2236 u108 108),Z6452,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3035,Z7844,Z3035,Z3035⟩⟩,⟨⟨(R Z745 u16 16),Z4555,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5564 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6843,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3352⟩,⟨⟨Z1042,Z4711,Z1042,Z1042⟩,⟨(R u44 Z1827 44),Z5693,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u116 Z2660 116),Z7114,(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1119,(R Z4821 u72 72),Z1119,Z1119⟩,⟨(R u109 Z1906 109),Z5719,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),Z7203,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4040 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1286 93),Z5259,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5825 u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2921 113),Z7607,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z503 78),Z4446,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u12 Z1429 12),Z5489,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u44 Z2263 44),Z6722,(R u44 Z2263 44),(R u44 Z2263 44)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4603,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1640 80),Z5603,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2510 113),Z6909,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1155,(R Z4854 u72 72),Z1155,Z1155⟩,⟨Z1960,Z5738,Z1960,Z1960⟩,⟨Z2773,Z7330,Z2773,Z2773⟩⟩,⟨⟨Z300,Z4227,Z300,Z300⟩,⟨Z1337,(R Z5288 u103 103),Z1337,Z1337⟩,⟨(R u44 Z2138 44),Z5853,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2979,Z7655,Z2979,Z2979⟩⟩,⟨⟨Z558,Z4504,Z558,Z558⟩,⟨(R u93 Z1484 93),Z5518,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z6756,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨(R Z957 u20 20),(R Z4643 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1749,Z5643,Z1749,Z1749⟩,⟨(R u49 Z2532 49),Z7004,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1199,(R (R Z4881 u72 72) u103 103),Z1199,Z1199⟩,⟨Z1994,Z5770,Z1994,Z1994⟩,⟨(R u63 Z2796 63),Z7390,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z354,Z4322,Z354,Z354⟩,⟨Z1375,Z5310,Z1375,Z1375⟩,⟨(R Z2188 u108 108),Z6016,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3005 63),Z7743,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4534,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u93 Z1527 93),Z5544,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),Z6821,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3318⟩,⟨⟨(R u84 Z1021 84),Z4687,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1799,Z5667,Z1799,Z1799⟩,⟨(R u49 Z2591 49),Z7083,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4015 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1228 84),Z5211,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2039,Z5797,Z2039,Z2039⟩,⟨(R u64 Z2849 64),Z7522,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z429,(R Z4390 u103 103),Z429,Z429⟩,⟨Z1402,Z5457,Z1402,Z1402⟩,⟨(R Z2240 u108 108),Z6496,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3047 u127 127)⟩,⟨⟨Z750,Z4563,Z750,Z750⟩,⟨(R u29 Z1565 29),Z5570,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,Z6848,Z2435,Z2435⟩,Z3372⟩,⟨⟨(R u93 Z1076 93),Z4722,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1845,Z5698,Z1845,Z1845⟩,⟨(R u116 (R u84 Z2664 84) 116),Z7124,(R u116 (R u84 Z2664 84) 116),(R u116 (R u84 Z2664 84) 116)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3729,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1137,(R Z4833 u72 72),Z1137,Z1137⟩,⟨Z1937,Z5723,Z1937,Z1937⟩,⟨Z2748,Z7229,Z2748,Z2748⟩⟩,⟨⟨Z259,Z4195,Z259,Z259⟩,⟨(R u93 Z1299 93),Z5263,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2082 u72 72),(R Z5830 u103 103),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u113 Z2939 113),Z7634,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z515 12),Z4454,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1446,Z5495,Z1446,Z1446⟩,⟨(R u45 Z2303 45),Z6735,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3183 u61 61)⟩,⟨⟨Z900,Z4611,Z900,Z900⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5612,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),Z6950,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3852,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1172,(R (R Z4860 u72 72) u103 103),Z1172,Z1172⟩,⟨Z1967,Z5743,Z1967,Z1967⟩,⟨Z2777,Z7335,Z2777,Z2777⟩⟩,⟨⟨Z320,Z4235,Z320,Z320⟩,⟨Z1353,Z5294,Z1353,Z1353⟩,⟨Z2161,Z5858,Z2161,Z2161⟩,⟨Z2986,Z7662,Z2986,Z2986⟩⟩,⟨⟨(R Z562 u76 76),Z4514,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1489 93),Z5528,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),Z6769,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨(R u84 Z967 84),Z4655,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1759,Z5648,Z1759,Z1759⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7039,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3886,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1204,(R Z4886 u72 72),Z1204,Z1204⟩,⟨Z2000,Z5776,Z2000,Z2000⟩,⟨(R u63 Z2805 63),Z7492,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z360,Z4350,Z360,Z360⟩,⟨Z1383,Z5424,Z1383,Z1383⟩,⟨(R u44 Z2199 44),Z6124,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3015,Z7771,Z3015,Z3015⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4539,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1531 93),Z5549,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2384 45),Z6827,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3327⟩,⟨⟨(R u84 Z1026 84),Z4696,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1814 u103 103),Z5675,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7087,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3614⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z4020 u72 72) u103 103),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u84 Z1234 84),Z5229,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2045,Z5803,Z2045,Z2045⟩,⟨(R u116 Z2867 116),Z7534,(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨(R u65 Z446 65),Z4404,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,Z5461,Z1410,Z1410⟩,⟨(R u44 Z2248 44),Z6528,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u80 Z758 80),Z4575,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5575,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u80 Z2476 80),Z6854,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3385⟩,⟨⟨Z1091,(R Z4773 u72 72),Z1091,Z1091⟩,⟨Z1851,Z5703,Z1851,Z1851⟩,⟨(R u116 (R u84 Z2669 84) 116),Z7137,(R u116 (R u84 Z2669 84) 116),(R u116 (R u84 Z2669 84) 116)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3679,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1107,(R Z4802 u72 72),Z1107,Z1107⟩,⟨(R u116 Z1863 116),Z5711,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R u84 Z2674 84) 116),Z7150,(R u116 (R u84 Z2674 84) 116),(R u116 (R u84 Z2674 84) 116)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4031 u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u84 Z1245 84),Z5247,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2050,Z5811,Z2050,Z2050⟩,⟨(R u116 Z2878 116),Z7559,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨(R u12 Z462 12),Z4414,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u12 Z1416 12),Z5471,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u44 Z2254 44),Z6713,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u64 (R u44 Z3064 44) 64)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4582,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u93 Z1591 93),Z5582,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2494 49),Z6876,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1144,(R Z4845 u72 72),Z1144,Z1144⟩,⟨Z1949,(R Z5729 u103 103),Z1949,Z1949⟩,⟨Z2763,Z7260,Z2763,Z2763⟩⟩,⟨⟨(R u78 Z282 78),Z4210,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1315,Z5273,Z1315,Z1315⟩,⟨(R u109 Z2115 109),Z5839,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2962,Z7641,Z2962,Z2962⟩⟩,⟨⟨(R u12 Z522 12),Z4470,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u84 Z1457 84),Z5501,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2313 109),Z6740,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3209⟩,⟨⟨(R u84 Z920 84),(R Z4634 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5633,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),Z6973,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1186,(R Z4869 u72 72),Z1186,Z1186⟩,⟨Z1973,Z5750,Z1973,Z1973⟩,⟨Z2782,Z7345,Z2782,Z2782⟩⟩,⟨⟨Z343,Z4242,Z343,Z343⟩,⟨Z1358,Z5300,Z1358,Z1358⟩,⟨Z2180,Z5869,Z2180,Z2180⟩,⟨Z2993,Z7703,Z2993,Z2993⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4522 u103 103),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1497 93),Z5535,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),Z6798,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u64 Z3278 64)⟩,⟨⟨Z979,Z4666,Z979,Z979⟩,⟨Z1765,Z5658,Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z7056,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3998 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1215,(R Z4892 u72 72),Z1215,Z1215⟩,⟨Z2031,Z5784,Z2031,Z2031⟩,⟨(R Z2835 u127 127),Z7504,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z372,Z4358,Z372,Z372⟩,⟨Z1391,Z5438,Z1391,Z1391⟩,⟨Z2233,Z6404,Z2233,Z2233⟩,⟨Z3029,Z7808,Z3029,Z3029⟩⟩,⟨⟨(R u78 Z715 78),Z4546,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5561 u103 103),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2395 45),Z6837,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3339⟩,⟨⟨(R u116 (R u84 Z1034 84) 116),Z4703,(R u116 (R u84 Z1034 84) 116),(R u116 (R u84 Z1034 84) 116)⟩,⟨(R u44 Z1820 44),Z5688,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2616 113),Z7108,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1116,(R Z4810 u72 72),Z1116,Z1116⟩,⟨(R u45 Z1885 45),Z5715,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2708 113),Z7180,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4036 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1260 29),Z5255,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2068,(R Z5820 u103 103),Z2068,Z2068⟩,⟨(R Z2890 u128 128),Z7570,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4438 u103 103),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u12 Z1423 12),Z5478,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6719,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,(R u116 Z3087 116)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4592 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1624 64),Z5594,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2507 113),Z6892,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1148,(R (R Z4851 u72 72) u103 103),Z1148,Z1148⟩,⟨Z1954,Z5734,Z1954,Z1954⟩,⟨Z2770,Z7308,Z2770,Z2770⟩⟩,⟨⟨Z292,Z4219,Z292,Z292⟩,⟨Z1328,Z5282,Z1328,Z1328⟩,⟨(R u109 Z2128 109),Z5847,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2973,Z7648,Z2973,Z2973⟩⟩,⟨⟨Z555,Z4498,Z555,Z555⟩,⟨(R u29 Z1473 29),Z5510,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z6752,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨Z927,(R Z4639 u103 103),Z927,Z927⟩,⟨Z1735,Z5639,Z1735,Z1735⟩,⟨(R u49 Z2529 49),Z6987,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3531⟩⟩,⟨⟨⟨Z88,Z3877,Z88,Z88⟩,⟨Z1196,(R (R Z4878 u72 72) u103 103),Z1196,Z1196⟩,⟨Z1983,(R Z5764 u103 103),Z1983,Z1983⟩,⟨Z2786,Z7362,Z2786,Z2786⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4247,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1365,Z5305,Z1365,Z1365⟩,⟨(R Z2185 u108 108),Z5992,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2997,Z7733,Z2997,Z2997⟩⟩,⟨⟨(R u12 Z579 12),Z4527,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1505 29),Z5539,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2360 109),Z6818,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 Z3282 64)⟩,⟨⟨(R u84 Z1017 84),Z4682,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1788,(R Z5664 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2588 49),Z7064,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4011 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1223 u20 20),(R Z4898 u72 72),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2035,(R Z5792 u103 103),Z2035,Z2035⟩,⟨(R (R Z2839 u103 103) u127 127),Z7510,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z378 u16 16),Z4374,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1395,Z5454,Z1395,Z1395⟩,⟨(R Z2237 u108 108),Z6460,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3041,Z7846,Z3041,Z3041⟩⟩,⟨⟨(R Z746 u16 16),Z4556,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),Z5567,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z6844,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3353⟩,⟨⟨(R u29 Z1044 29),Z4712,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1829 44),Z5694,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u116 (R u84 Z2661 84) 116),Z7116,(R u116 (R u84 Z2661 84) 116),(R u116 (R u84 Z2661 84) 116)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1121,(R Z4822 u72 72),Z1121,Z1121⟩,⟨(R u109 Z1917 109),Z5720,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2731,Z7206,Z2731,Z2731⟩⟩,⟨⟨(R Z244 u77 77),(R Z4042 u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1287 93),(R Z5260 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5826 u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u113 Z2927 113),Z7608,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u78 Z504 78),Z4450,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u12 Z1432 12),Z5490,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2297 45),Z6723,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4606,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1654 u128 128),Z5604,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2511 113),Z6920,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1158,(R Z4855 u72 72),Z1158,Z1158⟩,⟨Z1962,Z5739,Z1962,Z1962⟩,⟨Z2774,Z7332,Z2774,Z2774⟩⟩,⟨⟨Z308,Z4231,Z308,Z308⟩,⟨Z1343,(R Z5289 u103 103),Z1343,Z1343⟩,⟨(R u44 Z2150 44),Z5854,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2983,Z7656,Z2983,Z2983⟩⟩,⟨⟨(R Z559 u76 76),Z4506,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1485 93),Z5519,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z6759,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R Z958 u20 20),Z4650,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1751,Z5644,Z1751,Z1751⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7011,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3883,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1200,(R Z4883 u72 72),Z1200,Z1200⟩,⟨Z1996,Z5771,Z1996,Z1996⟩,⟨Z2797,Z7489,Z2797,Z2797⟩⟩,⟨⟨Z356,Z4326,Z356,Z356⟩,⟨Z1380,Z5420,Z1380,Z1380⟩,⟨Z2189,Z6024,Z2189,Z2189⟩,⟨(R u63 Z3006 63),Z7744,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4535,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1528 93),Z5546,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6824,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3319⟩,⟨⟨(R u116 (R u84 Z1022 84) 116),Z4693,(R u116 (R u84 Z1022 84) 116),(R u116 (R u84 Z1022 84) 116)⟩,⟨Z1800,Z5668,Z1800,Z1800⟩,⟨(R u116 (R u113 Z2602 113) 116),Z7084,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4016 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1229,Z5217,Z1229,Z1229⟩,⟨Z2040,Z5798,Z2040,Z2040⟩,⟨(R u64 Z2855 64),Z7523,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4392 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,Z5458,Z1406,Z1406⟩,⟨Z2241,Z6500,Z2241,Z2241⟩,(R Z3048 u127 127)⟩,⟨⟨(R u80 Z755 80),Z4566,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5572,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u44 Z2446 44),Z6851,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3373⟩,⟨⟨(R u93 Z1077 93),Z4723,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u116 Z1847 116),Z5699,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2665 116),Z7125,(R u116 Z2665 116),(R u116 Z2665 116)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3733,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1139,(R Z4838 u72 72),Z1139,Z1139⟩,⟨Z1943,(R Z5725 u103 103),Z1943,Z1943⟩,⟨Z2749,Z7239,Z2749,Z2749⟩⟩,⟨⟨Z263,Z4198,Z263,Z263⟩,⟨Z1304,Z5264,Z1304,Z1304⟩,⟨Z2083,(R Z5832 u103 103),Z2083,Z2083⟩,⟨Z2942,Z7635,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z516 12),Z4456,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u84 Z1448 84),Z5496,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2305 45),Z6736,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R Z3205 u128 128)⟩,⟨⟨Z901,(R Z4622 u103 103),Z901,Z901⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5613,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),Z6951,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1173,(R Z4863 u72 72),Z1173,Z1173⟩,⟨Z1968,Z5744,Z1968,Z1968⟩,⟨Z2778,Z7338,Z2778,Z2778⟩⟩,⟨⟨Z321,Z4236,Z321,Z321⟩,⟨Z1354,Z5295,Z1354,Z1354⟩,⟨Z2170,Z5860,Z2170,Z2170⟩,⟨Z2988,Z7663,Z2988,Z2988⟩⟩,⟨⟨(R Z563 u76 76),Z4515,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1490 93),Z5529,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z6771,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R u84 Z968 84),Z4658,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1760,Z5650,Z1760,Z1760⟩,⟨(R u113 Z2553 113),Z7042,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3982 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1205,(R Z4887 u72 72),Z1205,Z1205⟩,⟨Z2001,Z5777,Z2001,Z2001⟩,⟨(R u63 Z2807 63),Z7493,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z363,Z4351,Z363,Z363⟩,⟨Z1384,Z5426,Z1384,Z1384⟩,⟨Z2209,Z6128,Z2209,Z2209⟩,⟨(R u63 Z3016 63),Z7772,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4540,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5551 u103 103),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6830,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3328⟩,⟨⟨(R u116 (R u84 Z1028 84) 116),Z4698,(R u116 (R u84 Z1028 84) 116),(R u116 (R u84 Z1028 84) 116)⟩,⟨Z1815,(R Z5682 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2612 113),Z7091,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4022 u72 72),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1236,Z5230,Z1236,Z1236⟩,⟨Z2046,Z5804,Z2046,Z2046⟩,⟨Z2869,Z7541,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z447 65),Z4406,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,Z5462,Z1411,Z1411⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6536,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,Z3052⟩,⟨⟨(R u80 Z759 80),Z4576,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1580 93),Z5577,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6858,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3392⟩,⟨⟨Z1095,(R Z4779 u72 72),Z1095,Z1095⟩,⟨(R u116 Z1854 116),Z5705,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R u84 Z2670 84) 116),Z7141,(R u116 (R u84 Z2670 84) 116),(R u116 (R u84 Z2670 84) 116)⟩,Z3672⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25644 ok25644)
