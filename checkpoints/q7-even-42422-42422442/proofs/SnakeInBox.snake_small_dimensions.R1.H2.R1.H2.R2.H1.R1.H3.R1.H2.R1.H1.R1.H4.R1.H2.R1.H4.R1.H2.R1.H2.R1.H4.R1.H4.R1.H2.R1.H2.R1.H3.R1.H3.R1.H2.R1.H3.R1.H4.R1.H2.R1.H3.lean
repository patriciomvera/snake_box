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
private def s38424 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 9002947934765865107470) (lf 57349)) (node (lf 10847144912193109418018) (lf 7896026204447548293148) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575609) (lf 109964048318536) (lf 12953575609) (lf 12953575609)) (node (lf 1892515) (lf 1130533262130511942) (lf 1892515) (lf 1892515))) (node (node (lf 598025) (lf 105564056289308) (lf 7305793441184017317910) (lf 598025)) (node (lf 97318390292621) (lf 1008906382692761630) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455598217) (lf 698134917183275016) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 8707529810309797806088) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225023082331226124) (lf 900827139535339566) (lf 9076861025044543668262) (lf 1225023082331226124)) (node (lf 8929043885775664726162) (lf 7527172396562072010796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132506252353737) (lf 747682759824424974) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443662515) (lf 6493893502061884063756) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269787) (lf 123158994116684) (lf 9076897071433748742214) (lf 1269787)) (node (lf 9076653869361651826838) (lf 1008906384169156660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15034138824) (lf 1071946881670430756) (lf 15034138824) (lf 15034138824)) (node (lf 3547567) (lf 8707754992490189996044) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 9002749779680795328532) (lf 7158066364012550996100)) (node (lf 11208532105) (lf 1135017067729715228) (lf 11208532105) (lf 11208532105)) (node (lf 97926681115943860034904130) (lf 16913006670) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6778560549) (lf 1130533264412213352) (lf 6778560549) (lf 6778560549))) (node (node (lf 3020005387) (lf 138551552606236) (lf 9076843001849941131286) (lf 3020005387)) (node (lf 8707709974640019669132) (lf 1080973872335487006) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921869) (lf 891797947497889800) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057823949) (lf 8707601867903835865096) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3557007381) (lf 138550545244212) (lf 9076689893756261417008) (lf 3557007381)) (node (lf 99517816152213) (lf 131952938696748) (lf 99517816152213) (lf 99517816152213)) (node (lf 8929188018558074372242) (lf 1130537656418992142) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1103514964915290292) (lf 8559955859918876213260) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12684861581) (lf 123159664312387) (lf 12684861581) (lf 12684861581)) (node (lf 516139) (lf 7822338320538517733428) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 1130537658029604902) (lf 1827019) (lf 1827019)) (node (lf 3490077) (lf 6789068429939049660430) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 9002893894868871446548) (lf 10000375941)) (node (lf 15637815433) (lf 1135024764311224348) (lf 15637815433) (lf 15637815433)) (node (lf 98531217785703672605851654) (lf 131954817744968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986864231) (lf 5460866824533992112136) (lf 7986864231) (lf 7986864231))) (node (node (lf 918828892453707908) (lf 123155905798174) (lf 9002803831672416895012) (lf 918828892453707908)) (node (lf 131403384971407) (lf 1135024764445442078) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871693) (lf 698139315498287116) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960495) (lf 8707691939896383438856) (lf 7449960495) (lf 7449960495))) (node (node (lf 7822230220957683957892) (lf 112163273834572) (lf 8560226100085774745656) (lf 7822230220957683957892)) (node (lf 9002857884217955877012) (lf 1008906383766503470) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443416773) (lf 1130531059751780372) (lf 16443416773) (lf 16443416773)) (node (lf 974965) (lf 6789140486433576091660) (lf 974965) (lf 974965))) (node (node (lf 15100797085) (lf 711654508266242076) (lf 15100797085) (lf 15100797085)) (node (lf 2056363) (lf 900825490804768822) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 1098975076504469552) (lf 15101304989) (lf 15101304989)) (node (lf 3227943) (lf 7231862345302922264590) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764917767) (lf 3252619) (lf 6493992586751244533782) (lf 4764917767)) (node (lf 1417261) (lf 1080959578684112926) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 138554572898380) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 6789041405042750504968) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95667109314694) (lf 918828887084392492) (lf 8560226089090658467876) (lf 95667109314694)) (node (lf 16174686383) (lf 1135006073687015468) (lf 16174686383) (lf 16174686383)) (node (lf 61028331806791) (lf 1044912086343442444) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507192074417) (lf 8560226073697495678984) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118208171532423) (lf 16913031360) (lf 9076734940747651481668) (lf 118208171532423)) (node (lf 101717107957911) (lf 918829986730311726) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967038151) (lf 1044920335768289302) (lf 14967038151) (lf 14967038151)) (node (lf 1139548161054703804) (lf 9002803818478277361676) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 29140078338053) (lf 1135001674566696988) (lf 29140078338053) (lf 29140078338053)) (node (lf 16980091037) (lf 1080976072969388086) (lf 16980091037) (lf 16980091037)) (node (lf 1843423) (lf 936856485035114564) (lf 1843423) (lf 1843423)) (node (lf 3473717) (lf 7305739393590442262542) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 9076842997451894620174) (lf 1204357)) (node (lf 12282355879) (lf 900825489059938332) (lf 12282355879) (lf 12282355879)) (node (lf 12953526449) (lf 131954818678856) (lf 12953526449) (lf 12953526449)) (node (lf 1990851) (lf 1107994370387132486) (lf 1990851) (lf 1990851))) (node (node (lf 1138699) (lf 918820090991370268) (lf 9076680872263355498518) (lf 1138699)) (node (lf 97318390243469) (lf 918839887703670814) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638077641) (lf 1130484879457419272) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 6789077433839769534472) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 123158389964846) (lf 8560118009296671146032) (lf 1543675923)) (node (lf 31339638464533) (lf 1008916279237083180) (lf 31339638464533) (lf 31339638464533)) (node (lf 131956429430984) (lf 828747553117241358) (lf 131956429430984) (lf 131956429430984)) (node (lf 9224480056519836713138) (lf 8559928838321111941132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 221195) (lf 116553870327875) (lf 9076843033735778336848) (lf 221195)) (node (lf 3825655861) (lf 105565196501044) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 882796796832153638) (lf 761931) (lf 761931)) (node (lf 3457297) (lf 8707800028486463782924) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 7674638249566820237332) (lf 2483101701)) (node (lf 15637815463) (lf 1008918477186629660) (lf 15637815463) (lf 15637815463)) (node (lf 97926681115943859833552900) (lf 123159665180758) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 1108013062084804712) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217805837) (lf 783715955963707422) (lf 6494001601647080685604) (lf 42334217805837)) (node (lf 26941189316623) (lf 7896125284738862252062) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162573) (lf 1044920334828765192) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057627309) (lf 7674593206973476683784) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46732801187861) (lf 963877534855512118) (lf 9002947953457562779696) (lf 46732801187861)) (node (lf 103916265447573) (lf 1135023665873322028) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 747682760227078164) (lf 64327135043605) (lf 64327135043605)) (node (lf 974935) (lf 9076464693983683182604) (lf 974935) (lf 974935))) (node (node (lf 1302559) (lf 16107962531) (lf 1302559) (lf 1302559)) (node (lf 1548467) (lf 954862082686828596) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 1130504673351368752) (lf 2056403) (lf 2056403)) (node (lf 3440927) (lf 6051207674188580175886) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 8560226080294565445652) (lf 13221666949)) (node (lf 1044931881714614408) (lf 6420241643651337650206) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 963880284776317062) (lf 1080981571735568456) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798631) (lf 6493884492663606050824) (lf 7986798631) (lf 7986798631))) (node (node (lf 5301723147) (lf 131951999082526) (lf 7674674287159932289060) (lf 5301723147)) (node (lf 7010555477762724118670) (lf 6641611587432091074604) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510062301325) (lf 747682759690207244) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192090799) (lf 7305793433487435923464) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5838659603) (lf 116561118781524) (lf 9076843020541638803512) (lf 5838659603)) (node (lf 31339772796951) (lf 918839888777412654) (lf 31339772796951) (lf 31339772796951)) (node (lf 9003002017000365523092) (lf 1107970730417373204) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974905) (lf 9002749775282748817420) (lf 974905) (lf 974905))) (node (node (lf 15033680028) (lf 1080950782456741916) (lf 15033680028) (lf 15033680028)) (node (lf 4094074925) (lf 123158188703798) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 882806692436803640) (lf 16980353229) (lf 16980353229)) (node (lf 3391789) (lf 8707601871202370748430) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 7674584207470803320854) (lf 11208302727)) (node (lf 59926403964965) (lf 7379508364282998194206) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614661) (lf 131955757334606) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145191) (lf 8559928836122088685576) (lf 16175145191) (lf 16175145191))) (node (node (lf 1006739465) (lf 123156845396003) (lf 9076734923155465437220) (lf 1006739465)) (node (lf 132504104607917) (lf 7896026213243641315372) (lf 132504104607917) (lf 132504104607917)) (node (lf 61029271330887) (lf 1130533258238197772) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507057660081) (lf 9076734907762302648328) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963870386419851410) (lf 109964249645128) (lf 9076843027138708570180) (lf 963870386419851410)) (node (lf 135802505339063) (lf 131953072914478) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430036119) (lf 1130534358420930582) (lf 14430036119) (lf 14430036119)) (node (lf 974959) (lf 7674674273965792755724) (lf 974959) (lf 974959))) (node (node (lf 10773348927598900822020) (lf 1080959578549895196) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228309023) (lf 131953609785398) (lf 4228309023) (lf 4228309023)) (node (lf 1843409) (lf 1130533261996294212) (lf 1843409) (lf 1843409)) (node (lf 3408183) (lf 9002839848374808018958) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 7231799298206673846292) (lf 1204359)) (node (lf 15503646887) (lf 963875883843239964) (lf 15503646887) (lf 15503646887)) (node (lf 614467) (lf 963882483328925772) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 1062963871671484496) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 963856087936163868) (lf 9002902903167637831702) (lf 11476770955)) (node (lf 103915460010125) (lf 123158188507166) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560226109437932765320) (lf 747682759421771784) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1639370194458083372) (lf 8559964864919107715080) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 14161191059) (lf 819754099167117364) (lf 9076626843361478115376) (lf 14161191059)) (node (lf 93089501971846011145191444) (lf 7822338316140471222316) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7718215763) (lf 1130512367651176462) (lf 7718215763) (lf 7718215763)) (node (lf 139104664576181) (lf 5534689831825006821388) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269899) (lf 16913031246) (lf 9076897090125446414440) (lf 1269899)) (node (lf 12416639157) (lf 131954281709620) (lf 12416639157) (lf 12416639157)) (node (lf 778267) (lf 936839992360697894) (lf 778267) (lf 778267)) (node (lf 3408153) (lf 8707908114877520871436) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 8707691946493453205524) (lf 4630618117)) (node (lf 12416589989) (lf 963856087936253980) (lf 12416589989) (lf 12416589989)) (node (lf 117111747289221) (lf 16913268928) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 1130537662727225452) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479093893) (lf 105563720015902) (lf 7674593222366639472676) (lf 112710479093893)) (node (lf 61026049777679) (lf 963857187447881758) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827885064449117683724) (lf 1071941932593037320) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127393965) (lf 7305703361494888349704) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136283283) (lf 131954483052598) (lf 7305793459875714990136) (lf 117110136283283)) (node (lf 134702591025301) (lf 138553498894380) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308434414017740820) (lf 1130504671472320532) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 135805995245751) (lf 6789077436038792790028) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10551960982613777399822) (lf 16913268931) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564851) (lf 1008922876843819060) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 1130512369932877872) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178789) (lf 7305586271203111387150) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3309929) (lf 9076734914359372414996) (lf 1006706695)) (node (lf 1400875) (lf 7822194193255813709854) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 131955086180428) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 7674476113383164837896) (lf 15638257863) (lf 15638257863))) (node (node (lf 3154370575) (lf 878297596391964716) (lf 7305793448880598712356) (lf 3154370575)) (node (lf 8781505959783715618958) (lf 1080959579623637036) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886822541) (lf 828747552983023628) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080995317913796782) (lf 9002893888271801679880) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5838921751) (lf 15033958563) (lf 8560181070686570725444) (lf 5838921751)) (node (lf 30239992635415) (lf 123158188638254) (lf 30239992635415) (lf 30239992635415)) (node (lf 12617996332616565440534) (lf 792718756635082774) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7852597305) (lf 7674593209172499939340) (lf 7852597305) (lf 7852597305))) (node (node (lf 319523) (lf 864785696924467228) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 900819986267308086) (lf 12953559213) (lf 12953559213)) (node (lf 778327) (lf 1130531062167699512) (lf 778327) (lf 778327)) (node (lf 3457327) (lf 6494001589552452780046) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355835527) (lf 3441023) (lf 9076545764274534137878) (lf 13355835527)) (node (lf 33538124849165) (lf 1080962877219045406) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399367) (lf 16913399886) (lf 14027399367) (lf 14027399367)) (node (lf 15638241481) (lf 5534689829625983565832) (lf 15638241481) (lf 15638241481))) (node (node (lf 5435940873) (lf 131954482970668) (lf 7231916401692590342182) (lf 5435940873)) (node (lf 3691421747) (lf 900825490133680172) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 1130537656284774412) (lf 1712209) (lf 1712209)) (node (lf 8892402629997261095088) (lf 9076842994153359736840) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1543675913) (lf 123158724673603) (lf 8781587036667273412678) (lf 1543675913)) (node (lf 100617327796375) (lf 1135024765519183918) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 747687708499165220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 9076626823570268815372) (lf 3195139) (lf 3195139))) (node (node (lf 15369347237) (lf 7527082315773431414812) (lf 15369347237) (lf 15369347237)) (node (lf 516127) (lf 1135023666544410678) (lf 516127) (lf 516127)) (node (lf 1892581) (lf 1130537660042870852) (lf 1892581) (lf 1892581)) (node (lf 3391803) (lf 8560172033800502018062) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335435) (lf 3457357) (lf 6125057704176870785044) (lf 1335435)) (node (lf 127005338427527) (lf 900805692616146972) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663171) (lf 116561118134350) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1130537660848177232) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624500363) (lf 123158389817372) (lf 9002947939163911618582) (lf 13624500363)) (node (lf 6936768500368374268044) (lf 900806792127774750) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980235) (lf 828747552714588168) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 6789140484234552836104) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7748434236364146507923) (lf 123157383241780) (lf 8707746005082144538672) (lf 7748434236364146507923)) (node (lf 93091568025198314593222676) (lf 1135019267826745388) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14295916691) (lf 1130531059349127182) (lf 14295916691) (lf 14295916691)) (node (lf 139104664330421) (lf 6789068428839538032652) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10478164998020038606868) (lf 123159530987604) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516157) (lf 1008916279773954100) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 1062940781927301158) (lf 1810643) (lf 1810643)) (node (lf 3375389) (lf 9076897039547911536652) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 7674728321559367811092) (lf 9463472261)) (node (lf 15637880997) (lf 1008922875233206300) (lf 15637880997) (lf 15637880997)) (node (lf 8412670170696942895236) (lf 1080976074177347656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 1130537662861443182) (lf 7449944167) (lf 7449944167))) (node (node (lf 918820095354028164) (lf 89620801503262) (lf 7305703376888051138596) (lf 918820095354028164)) (node (lf 97318524477583) (lf 1008922875367424030) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082885) (lf 1107970729612066824) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007368015970476) (lf 7231952413996934955016) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 810733704834072708) (lf 109964048269379) (lf 7674737348549831868472) (lf 810733704834072708)) (node (lf 6936804533563976614036) (lf 864791195690647598) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916693) (lf 1130512368053829652) (lf 14295916693) (lf 14295916693)) (node (lf 135805928128694) (lf 8559964867118130970636) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 12819095695) (lf 6641539521041959993372) (lf 12819095695) (lf 12819095695)) (node (lf 1466539) (lf 1135024765921837108) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 1130531061630828592) (lf 6241755165) (lf 6241755165)) (node (lf 3309861) (lf 9076473702282449567758) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543626759) (lf 3244399) (lf 9076861015148939018260) (lf 1543626759)) (node (lf 15772000427) (lf 7379481342685233922078) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874311) (lf 1080981572004003916) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 9076428662987640897544) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911371) (lf 105564660326444) (lf 8560181053094384680996) (lf 96217938911371)) (node (lf 11879702701) (lf 810742496161595436) (lf 11879702701) (lf 11879702701)) (node (lf 8707800064226900869260) (lf 891797947766325260) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192107241) (lf 8707754990291166740488) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100615985488019) (lf 16107700291) (lf 8560226106682844512324) (lf 100615985488019)) (node (lf 93696104730989123407855638) (lf 900815588220796974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038389123694614) (lf 1130511268676403222) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056435) (lf 7305703363693911605260) (lf 2056435) (lf 2056435))) (node (node (lf 1368227) (lf 7822194192156302082076) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 1135017069474545718) (lf 12685058205) (lf 12685058205)) (node (lf 778271) (lf 1130537659237564472) (lf 778271) (lf 778271)) (node (lf 3244337) (lf 7231916388498450808846) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7305658333200028598407) (lf 774708756574732316) (lf 7231952421693516349462) (lf 7305658333200028598407)) (node (lf 90673421184014633310388236) (lf 7527091324072197799966) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13490512009) (lf 138554572963924) (lf 13490512009) (lf 13490512009)) (node (lf 7449976939) (lf 7231790284410349322248) (lf 7449976939) (lf 7449976939))) (node (node (lf 5436219405) (lf 810743601377476654) (lf 7674737338654227218470) (lf 5436219405)) (node (lf 16308936883) (lf 963875884916981804) (lf 16308936883) (lf 16308936883)) (node (lf 5436448841) (lf 698140415144149006) (lf 5436448841) (lf 5436448841)) (node (lf 1990771) (lf 5460875833932270125068) (lf 1990771) (lf 1990771))) (node (node (lf 153933104447496) (lf 112161125417036) (lf 8781695123058330501190) (lf 153933104447496)) (node (lf 7010591510958326464662) (lf 864791196093300788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101239497) (lf 1130512369127571492) (lf 15101239497) (lf 15101239497)) (node (lf 3350935) (lf 9002893890470824935436) (lf 3350935) (lf 3350935))) (node (node (lf 125906229502117) (lf 1135006072613273628) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 131956429209654) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 1130517868967493702) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 9076689875064563744782) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 9076734911060837531662) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 1008906382558543900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953575601) (lf 954873085050912840) (lf 12953575601) (lf 12953575601)) (node (lf 1990891) (lf 1071965573368102982) (lf 1990891) (lf 1990891))) (node (node (lf 13490004103) (lf 105563585798172) (lf 7674728322658879438870) (lf 13490004103)) (node (lf 130304007577771) (lf 1080963976730689566) (lf 130304007577771) (lf 130304007577771)) (node (lf 15638012101) (lf 698136016694919176) (lf 15638012101) (lf 15638012101)) (node (lf 16040943787) (lf 6051207670890045292552) (lf 16040943787) (lf 16040943787))) (node (node (lf 1225023082331226120) (lf 918829992434565166) (lf 7231952435987167510576) (lf 1225023082331226120)) (node (lf 1482805) (lf 900814488709169196) (lf 1482805) (lf 1482805)) (node (lf 123159329734856) (lf 1130494775464869902) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880275) (lf 6789041407241773760524) (lf 16577880275) (lf 16577880275))) (node (node (lf 237595) (lf 131955086164035) (lf 8707908152260916215888) (lf 237595)) (node (lf 9076653868811560468630) (lf 1135007173735530548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15034122440) (lf 792724804284579878) (lf 15034122440) (lf 15034122440)) (node (lf 3358987) (lf 9002902897670079692812) (lf 3358987) (lf 3358987)))) (node (node (node (lf 1089541) (lf 3440975) (lf 6789194534027151147028) (lf 1089541)) (node (lf 15637733541) (lf 918820091125661724) (lf 15637733541) (lf 15637733541)) (node (lf 97926090784102505085681668) (lf 123159530963028) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906709733) (lf 1071984265065775208) (lf 15906709733) (lf 15906709733))) (node (node (lf 3020136461) (lf 774708756708950046) (lf 9076861016248450646038) (lf 3020136461)) (node (lf 8707709976289488437388) (lf 1135017067863932958) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 1130512367248523272) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057823917) (lf 6789149491433807593480) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5704491029) (lf 105565331415094) (lf 8560226095687728234544) (lf 5704491029)) (node (lf 134702322573477) (lf 138550008463404) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 1107970730014720014) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 8707529812508821061644) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14832345229) (lf 131955757334595) (lf 14832345229) (lf 14832345229)) (node (lf 417835) (lf 1008918478797242420) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 1130538757541249062) (lf 2056415) (lf 2056415)) (node (lf 3522845) (lf 7674512145478718750734) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3473755) (lf 9076680871163843870740) (lf 11074117765)) (node (lf 15637880969) (lf 131956428996636) (lf 15637880969) (lf 15637880969)) (node (lf 98531217821732469624815622) (lf 138551887511624) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 5534653800828964536328) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171471) (lf 123156242350110) (lf 9076590807967389319204) (lf 1171471)) (node (lf 105015105872015) (lf 131956429013022) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510062301381) (lf 1130484879725854732) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927727) (lf 8781478916191355863048) (lf 7449927727) (lf 7449927727))) (node (node (lf 954862087519248516) (lf 12886237262) (lf 8707800052675719594040) (lf 954862087519248516)) (node (lf 9002857885867424645268) (lf 1080963977804431406) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295802005) (lf 1130533258775068692) (lf 14295802005) (lf 14295802005)) (node (lf 7986913385) (lf 7305649320498383061004) (lf 7986913385) (lf 7986913385))) (node (node (lf 15101075615) (lf 7822131141761518780444) (lf 15101075615) (lf 15101075615)) (node (lf 2056347) (lf 918839889314283574) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 1130537658700693552) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 7305649321597894688782) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3424633) (lf 6789140491931134230550) (lf 4765048839)) (node (lf 26941055131685) (lf 1135002774212558878) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259970569) (lf 123159530078286) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 7231763262812585050120) (lf 1908841) (lf 1908841))) (node (node (lf 95668115988618) (lf 918841537910636588) (lf 8707800041680603316260) (lf 95668115988618)) (node (lf 132504104607919) (lf 864791195556429868) (lf 132504104607919) (lf 132504104607919)) (node (lf 44535523106831) (lf 1044920335097200652) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507191877809) (lf 8707800026287440527368) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118209782210711) (lf 918844280247222339) (lf 8707908145663846449220) (lf 118209782210711)) (node (lf 135802102669491) (lf 1008918478394589230) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577716439) (lf 1130531059885998102) (lf 16577716439) (lf 16577716439)) (node (lf 1139548161054572732) (lf 9076590794773249785868) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 55528894341157) (lf 7379481341585722294300) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808193998979228) (lf 1135019268497834038) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101321425) (lf 1130517868833275972) (lf 15101321425) (lf 15101321425)) (node (lf 3506485) (lf 7674674275065304383502) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 9076861011850404134926) (lf 1335429)) (node (lf 11745419399) (lf 918839887569453084) (lf 11745419399) (lf 11745419399)) (node (lf 869299194305118384) (lf 138551888445512) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990819) (lf 1130538759688732742) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 918841536836894748) (lf 7674737329858134196246) (lf 1006739467)) (node (lf 130304007577765) (lf 105563720106014) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399305) (lf 698140414741495816) (lf 14027399305) (lf 14027399305)) (node (lf 1639370194860933196) (lf 7231799291609604079624) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 5570224147) (lf 131954482987054) (lf 8707691961886615994416) (lf 5570224147)) (node (lf 64325255864357) (lf 1080973873275011116) (lf 64325255864357) (lf 64325255864357)) (node (lf 1080987069898653896) (lf 1130504671069667342) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2007157) (lf 8781289767206029213708) (lf 2007157) (lf 2007157))) (node (node (lf 1286299) (lf 117653516173379) (lf 9076861048134287851600) (lf 1286299)) (node (lf 466999) (lf 954868686199095348) (lf 466999) (lf 466999)) (node (lf 761883) (lf 1130511269750145062) (lf 761883) (lf 761883)) (node (lf 3277077) (lf 8781587004781436207116) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 9002803822876323872788) (lf 4630585349)) (node (lf 12416508041) (lf 1080976071224557596) (lf 12416508041) (lf 12416508041)) (node (lf 117111747322053) (lf 131955758202966) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 1130538761970434152) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049483) (lf 810737553727979550) (lf 6789149506826970382372) (lf 95118293049483)) (node (lf 61026184060967) (lf 1008918477320847390) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 1130531058946473992) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 8707610875103090622472) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 83418980840616371454885892) (lf 123157517459510) (lf 9076734929752535203888) (lf 83418980840616371454885892)) (node (lf 134702859493557) (lf 1080981569856520236) (lf 134702859493557) (lf 134702859493557)) (node (lf 12544308438262509879364) (lf 1130494775867523092) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 974903) (lf 6051207673089068548108) (lf 974903) (lf 974903))) (node (node (lf 10551816850382935736334) (lf 16107962563) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548459) (lf 123157382545460) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 882802294390292528) (lf 1728667) (lf 1728667)) (node (lf 3473695) (lf 6493929531958414721038) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221798021) (lf 3342691) (lf 8707800032884510294036) (lf 13221798021)) (node (lf 1044936279761125512) (lf 6715389548831227346974) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1035937878814244998) (lf 1135024767264014408) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 6789032397843495747592) (lf 6912794663) (lf 6912794663))) (node (node (lf 2080497671) (lf 138549405138974) (lf 8560118002699601379364) (lf 2080497671)) (node (lf 8781505959783715651750) (lf 7527055302971760164908) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323533) (lf 1130494775330652172) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192058031) (lf 7674728314962298044424) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3691241495) (lf 116561118134339) (lf 9076861034940148318264) (lf 3691241495)) (node (lf 31339772698647) (lf 105564793847854) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 1130538756333289492) (lf 1761367) (lf 1761367)) (node (lf 7986815033) (lf 6494001588452941152268) (lf 7986815033) (lf 7986815033))) (node (node (lf 15033958558) (lf 6420241642551826022428) (lf 15033958558) (lf 15033958558)) (node (lf 4094074909) (lf 131954281726006) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 1130511270958104632) (lf 14832738461) (lf 14832738461)) (node (lf 3457325) (lf 8781388847497343172622) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 8560027923010472411158) (lf 13355786375)) (node (lf 26941055082509) (lf 7822230222052832739358) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512069) (lf 138552827101262) (lf 13490512069) (lf 13490512069)) (node (lf 15638257865) (lf 8707502788712033533960) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288457229) (lf 123156845584428) (lf 8707908128071660404772) (lf 3288457229)) (node (lf 16174817457) (lf 1008906383632285740) (lf 16174817457) (lf 16174817457)) (node (lf 61028197523471) (lf 1071941932861472780) (lf 61028197523471) (lf 61028197523471)) (node (lf 132506789224625) (lf 8707908112678497615880) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 963870385950048390) (lf 954873077803057219) (lf 9076861041537218084932) (lf 963870385950048390)) (node (lf 101717107859607) (lf 138550142681134) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577650839) (lf 1098963531296833558) (lf 16577650839) (lf 16577650839)) (node (lf 1720439936224313406) (lf 8560117989505461846028) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 88255274414894044026257412) (lf 6715425576528734748700) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516151) (lf 138550679552054) (lf 516151) (lf 516151)) (node (lf 843877) (lf 1071964473856475204) (lf 843877) (lf 843877)) (node (lf 3424567) (lf 9076626824669780443150) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3375437) (lf 7674521155976508391444) (lf 1335431)) (node (lf 15503515783) (lf 131954281512988) (lf 15503515783) (lf 15503515783)) (node (lf 680003) (lf 123158994092108) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 1130533262801600592) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 123155771580444) (lf 9076689879462610255894) (lf 13624254603)) (node (lf 130304812884133) (lf 131954281529374) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 1130494775062216712) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 8707538817509052563464) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013723795) (lf 105565197197364) (lf 7305793455477668479024) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 7896125292435443646508) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704933395) (lf 936833944174329870) (lf 5704933395) (lf 5704933395)) (node (lf 134706483601589) (lf 6051198665889813790732) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1286173) (lf 963886874261880899) (lf 9076870070726705397868) (lf 1286173)) (node (lf 12953526455) (lf 138551351476276) (lf 12953526455) (lf 12953526455)) (node (lf 680011) (lf 1130517866820010022) (lf 680011) (lf 680011)) (node (lf 3424537) (lf 9003056020057410568204) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 9002839851673342902292) (lf 2483200005)) (node (lf 11879620745) (lf 123155771932700) (lf 11879620745) (lf 11879620745)) (node (lf 8412670172896167502018) (lf 16913400000) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 1108015258624950299) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835717) (lf 900806791724818462) (lf 8560036937906308562980) (lf 112711552835717)) (node (lf 91276186993368266130636814) (lf 123155906150430) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114947084) (lf 1130534357481406472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368016167116) (lf 7674638242969750470664) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 99516339626117) (lf 138550680248374) (lf 7674728341350577111096) (lf 99516339626117)) (node (lf 103915996881045) (lf 138554572636204) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509764628) (lf 882790749048438804) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 135805189939383) (lf 7231799293808627335180) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10671546511) (lf 16913399971) (lf 10671546511) (lf 10671546511)) (node (lf 1564843) (lf 1080980470881746996) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 936845489918836784) (lf 1810525) (lf 1810525)) (node (lf 3195173) (lf 7674521152677973508110) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543577607) (lf 3342697) (lf 8707908119275567382548) (lf 1543577607)) (node (lf 3154485291) (lf 1008900885134540830) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 138552155947084) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 8559919828922833928200) (lf 15638257831) (lf 15638257831))) (node (node (lf 5301854223) (lf 810742501865848876) (lf 7674728330355460833316) (lf 5301854223)) (node (lf 1450033) (lf 864790096044785708) (lf 1450033) (lf 1450033)) (node (lf 130306960629901) (lf 1130504670935449612) (lf 130306960629901) (lf 130306960629901)) (node (lf 131957436268718) (lf 9076680864566774104072) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 47832446984211) (lf 15033958467) (lf 8707755023276515573828) (lf 47832446984211)) (node (lf 34638307581975) (lf 131954281660462) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248672278) (lf 1130500273559961622) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 860217) (lf 8560036924712169029644) (lf 860217) (lf 860217))) (node (node (lf 352291) (lf 7379472334386467536924) (lf 352291) (lf 352291)) (node (lf 12953559197) (lf 7896107283534492270646) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 1062950677531951160) (lf 6376054815) (lf 6376054815)) (node (lf 3506479) (lf 7674593210272011567118) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208417415) (lf 3473791) (lf 6789194535126662774806) (lf 11208417415)) (node (lf 59926403915789) (lf 1135006072747491358) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035271) (lf 1080981572540874836) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145161) (lf 6051198663690790535176) (lf 16175145161) (lf 16175145161))) (node (node (lf 5436219407) (lf 138550009159724) (lf 7674638259462424887334) (lf 5436219407)) (node (lf 3557187603) (lf 918839888643194924) (lf 3557187603) (lf 3557187603)) (node (lf 44535523156041) (lf 1107970729880502284) (lf 44535523156041) (lf 44535523156041)) (node (lf 1085498367919390896) (lf 9003074032256896827400) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3825393685) (lf 131954817695811) (lf 9002947965552190685254) (lf 3825393685)) (node (lf 135801968418967) (lf 131956429144110) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101255893) (lf 792723704772952100) (lf 15101255893) (lf 15101255893)) (node (lf 3219847) (lf 7305793435686459179020) (lf 3219847) (lf 3219847))) (node (node (lf 12148056197) (lf 7822230220953321111580) (lf 12148056197) (lf 12148056197)) (node (lf 12953575607) (lf 1008923976489680950) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 1107993270875504708) (lf 1925349) (lf 1925349)) (node (lf 3440955) (lf 8707745986390446866446) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597579) (lf 3490125) (lf 7305649324896429572116) (lf 1597579)) (node (lf 8486322024707295297670) (lf 7822320292945868685340) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728707) (lf 117660629778510) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 1107999867945271376) (lf 7315693605) (lf 7315693605))) (node (node (lf 7453250302387237781643) (lf 131951864864796) (lf 9076734915458884042774) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 7822320294045380313118) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1053954476615417994) (lf 1130504670667014152) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 7231862342004387381256) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 123157382455348) (lf 7674737344151785357360) (lf 1220629)) (node (lf 101716973740197) (lf 954857684640317484) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 1062934733740933134) (lf 16309215443) (lf 16309215443)) (node (lf 1135041812513980628) (lf 7231790286609372577804) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10478164998020038606860) (lf 131955623100483) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499763) (lf 1080973873811882036) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 1130533259983028262) (lf 1810635) (lf 1810635)) (node (lf 3391773) (lf 5534689832924518449166) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3539287) (lf 8560172037099036901396) (lf 10000343173)) (node (lf 15637717129) (lf 1080980469271134236) (lf 15637717129) (lf 15637717129)) (node (lf 8412670172895966150788) (lf 1135019269705793608) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986815079) (lf 1130538762373087342) (lf 7986815079) (lf 7986815079))) (node (node (lf 918828891447050372) (lf 86866653634590) (lf 7674638258362913259556) (lf 918828891447050372)) (node (lf 131403519221927) (lf 1080980469405351966) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082829) (lf 1130538755527983112) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298226494919463764140) (lf 7305739390291907379208) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954848892909928580) (lf 109964250579016) (lf 8560181064089500958776) (lf 954848892909928580)) (node (lf 9002857885867424759972) (lf 7379517380278345973806) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319253) (lf 936833944576983060) (lf 134704470319253) (lf 134704470319253)) (node (lf 1112522164304265398) (lf 9076473701182937939980) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14966579343) (lf 6715326497336932417564) (lf 14966579343) (lf 14966579343)) (node (lf 1466523) (lf 131956429193268) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 1062946279485440048) (lf 15101305045) (lf 15101305045)) (node (lf 3326245) (lf 6125057700878335901710) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617368583) (lf 3285391) (lf 9076870022348193775636) (lf 2617368583)) (node (lf 11745452171) (lf 783713201815928862) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453641) (lf 1135024767532449868) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 5460875831733246869512) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938911367) (lf 105564659540012) (lf 8707755005684329529380) (lf 96217938911367)) (node (lf 106114751783085) (lf 7822230229749414133804) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132620) (lf 1130512367516958732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192107217) (lf 8781541966586139164680) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118208171532435) (lf 16107724992) (lf 8707800059272789360708) (lf 118208171532435)) (node (lf 93696104703966975552176150) (lf 1008916279371300910) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134471) (lf 1130512368188047382) (lf 14430134471) (lf 14430134471)) (node (lf 2056427) (lf 7674638245168773726220) (lf 2056427) (lf 2056427))) (node (node (lf 1400995) (lf 7895981168451274506268) (lf 1400995) (lf 1400995)) (node (lf 16980091061) (lf 918834384776822838) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 1130538758749208632) (lf 15101321431) (lf 15101321431)) (node (lf 3375413) (lf 7674638246268285353998) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 878296495806578716) (lf 7674674279463350894614) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 819741998834958366) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147913) (lf 138553499238486) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 7305577260705321746440) (lf 16040960235) (lf 16040960235))) (node (node (lf 5436219401) (lf 819750800632234030) (lf 8781587019075087368230) (lf 5436219401)) (node (lf 12282388627) (lf 123158188621868) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 1130485979371716622) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986913395) (lf 5534662810227242549260) (lf 7986913395) (lf 7986913395))) (node (node (lf 153935386165268) (lf 954875276826345539) (lf 9003056051943247773766) (lf 153935386165268)) (node (lf 9076653869361651925158) (lf 7527091336166825705524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159665344712) (lf 936838892849070116) (lf 123159665344712) (lf 123159665344712)) (node (lf 3449251) (lf 9076680866765797359628) (lf 3449251) (lf 3449251))) (node (node (lf 8412526040113556504708) (lf 864791194482688028) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 138553498976310) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 1044943975603830854) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 8560226076996030562318) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1106053) (lf 3342661) (lf 8781695092272004923406) (lf 1106053)) (node (lf 10847144912192639614982) (lf 1080963976596471836) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953559225) (lf 963880284305670216) (lf 12953559225) (lf 12953559225)) (node (lf 1925315) (lf 1130534361642156102) (lf 1925315) (lf 1925315))) (node (node (lf 13490004101) (lf 107215269888028) (lf 8560172038198548529174) (lf 13490004101)) (node (lf 130303739125925) (lf 1135007172259135518) (lf 130303739125925) (lf 130303739125925)) (node (lf 13490495625) (lf 1130481580922486792) (lf 13490495625) (lf 13490495625)) (node (lf 15772246187) (lf 6124994647185017716744) (lf 15772246187) (lf 15772246187))) (node (node (lf 1225023082331209736) (lf 918841538044854318) (lf 7305739412282139934768) (lf 1225023082331209736)) (node (lf 31339638579237) (lf 7822320301741961707564) (lf 31339638579237) (lf 31339638579237)) (node (lf 131955422757064) (lf 792718756098211854) (lf 131955422757064) (lf 131955422757064)) (node (lf 16577880243) (lf 7231763265011608305676) (lf 16577880243) (lf 16577880243))) (node (node (lf 253979) (lf 138552155930691) (lf 8781695128555888640080) (lf 253979)) (node (lf 1515577) (lf 900825490670551092) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 1130500274633703462) (lf 778333) (lf 778333)) (node (lf 3375377) (lf 9076689873965052117004) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3457359) (lf 7231916391796985692180) (lf 872488965)) (node (lf 12416589991) (lf 7822338307344378200092) (lf 12416589991) (lf 12416589991)) (node (lf 97926681079912863791333380) (lf 131955623985236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 1130534363923857512) (lf 16443580645) (lf 16443580645))) (node (node (lf 5167620109) (lf 774706001822973982) (lf 9076870023447705403414) (lf 5167620109)) (node (lf 1433647) (lf 918821190637289502) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 936833943771676680) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091597) (lf 7231871349203642138632) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5704425477) (lf 107215270101046) (lf 8707800048277673082928) (lf 5704425477)) (node (lf 134702322573461) (lf 1008922876306948140) (lf 134702322573461) (lf 134702322573461)) (node (lf 46734814781461) (lf 1130538755930636302) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041811574325428) (lf 8781316788803793485836) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 121506572181645) (lf 138552827732054) (lf 121506572181645) (lf 121506572181645)) (node (lf 11584834534455200006170) (lf 1080976072835170356) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826971) (lf 828759092217905179) (lf 1826971) (lf 1826971)) (node (lf 3359007) (lf 8559955861018387841038) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 7674737328758622568468) (lf 13221601413)) (node (lf 828759099600830600) (lf 138553498763292) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217821735768159698950) (lf 1080980472223924296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927719) (lf 6051162634893771505672) (lf 7449927719) (lf 7449927719))) (node (node (lf 2080497675) (lf 123155906060318) (lf 7231952429390097743908) (lf 2080497675)) (node (lf 131403384938639) (lf 138553498779678) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 698140415009931276) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449731119) (lf 9002839845076273135624) (lf 7449731119) (lf 7449731119))) (node (node (lf 1237015) (lf 12885540931) (lf 8781587028970692018232) (lf 1237015)) (node (lf 1499191) (lf 1135007173332877358) (lf 1499191) (lf 1499191)) (node (lf 16443416725) (lf 1071941933398343700) (lf 16443416725) (lf 16443416725)) (node (lf 7986913337) (lf 7674584201973245181964) (lf 7986913337) (lf 7986913337))) (node (node (lf 15101075613) (lf 7895918118056491204636) (lf 15101075613) (lf 15101075613)) (node (lf 9224227824150015983770) (lf 954868686333313078) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353237) (lf 1107982275759226928) (lf 16980353237) (lf 16980353237)) (node (lf 3326247) (lf 7674584203072756809742) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 7231862349700968775702) (lf 9597689991)) (node (lf 59926672416811) (lf 6715425577628246376478) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874249) (lf 131955623100494) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621353597059760200) (lf 7305550239107557474312) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95668115988614) (lf 94568939372588) (lf 8781587017975575740452) (lf 95668115988614)) (node (lf 12953460909) (lf 7379517379178834346028) (lf 12953460909) (lf 12953460909)) (node (lf 61028331806735) (lf 1130531059214909452) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057856721) (lf 8781587002582412951560) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 819742003734659206) (lf 918844288233209928) (lf 8781695121958818873412) (lf 819742003734659206)) (node (lf 105015777091751) (lf 963865983540903982) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967038103) (lf 1062934734277804054) (lf 14967038103) (lf 14967038103)) (node (lf 1139548160517701820) (lf 7231952416195958210572) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10773132750418740527108) (lf 783712102304301084) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1564735) (lf 963870381587415094) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 1130531062973005892) (lf 1843421) (lf 1843421)) (node (lf 3522869) (lf 8560117990604973473806) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 9076870019049658892302) (lf 1597573)) (node (lf 15503581351) (lf 105563585888284) (lf 15503581351) (lf 15503581351)) (node (lf 565315) (lf 112163071574092) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 1044949473161969744) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 80396297311661228071944203) (lf 954852741669879836) (lf 8560181045397803286550) (lf 80396297311661228071944203)) (node (lf 103915728511117) (lf 954868684722700318) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035209) (lf 1130485978969063432) (lf 128107132035209) (lf 128107132035209)) (node (lf 1639370194860933164) (lf 7305586267904576503816) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10134659219) (lf 138550143377454) (lf 8781478938181588418608) (lf 10134659219)) (node (lf 64325255864341) (lf 1135017068803457068) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728595) (lf 882790748645785614) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 9002650696090946486284) (lf 7852433461) (lf 7852433461))) (node (node (lf 1302683) (lf 15033024579) (lf 9076897076931306881104) (lf 1302683)) (node (lf 466997) (lf 963875885453852724) (lf 466997) (lf 466997)) (node (lf 778323) (lf 891803996086911014) (lf 778323) (lf 778323)) (node (lf 3162391) (lf 9002947933666353479692) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 7231952420594004721684) (lf 1409392645)) (node (lf 15637880999) (lf 1135019266753003548) (lf 15637880999) (lf 15637880999)) (node (lf 112713432342661) (lf 138552827969622) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 1071986464089030764) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479093899) (lf 819744752982736926) (lf 7231871364596804927524) (lf 112710479093899)) (node (lf 61026184060943) (lf 1080976071358775326) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947140) (lf 1062934733338279944) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590573) (lf 6789194527430081380360) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339626131) (lf 123157516673078) (lf 9076843016143592292400) (lf 99516339626131)) (node (lf 101716973625493) (lf 1135024765384966188) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544200348022960848916) (lf 792718756500865044) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986667575) (lf 6124994649384040972300) (lf 7986667575) (lf 7986667575))) (node (node (lf 10551960965571011592206) (lf 16913268899) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548443) (lf 131953475567668) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 1130511270421233712) (lf 2056395) (lf 2056395)) (node (lf 3490079) (lf 6789077437138304417806) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7231862348606289805445) (lf 3178857) (lf 8781587009179482718228) (lf 7231862348606289805445)) (node (lf 1044936280432230536) (lf 7379472335485979164702) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 8486466154191170060422) (lf 138553499123784) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 7231754255613330292744) (lf 16040927463) (lf 16040927463))) (node (node (lf 3154239495) (lf 138549068849182) (lf 8707691955289546227748) (lf 3154239495)) (node (lf 8781442908838841073806) (lf 783720898397323308) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960629957) (lf 792710503452598284) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957436268774) (lf 8560172030501967134728) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 5838725143) (lf 117660630409302) (lf 9076870042139403075640) (lf 5838725143)) (node (lf 65424767508519) (lf 954868685796442158) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 1130493676490096662) (lf 65426780905495) (lf 65426780905495)) (node (lf 958569) (lf 6789149493632830849036) (lf 958569) (lf 958569))) (node (node (lf 15033958556) (lf 6641602571436743295004) (lf 15033958556) (lf 15033958556)) (node (lf 4094009373) (lf 138551351492662) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 1130512370469748792) (lf 16980353181) (lf 16980353181)) (node (lf 3506477) (lf 9002749776382260445198) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10134610055) (lf 3359103) (lf 9076536757075279380502) (lf 10134610055)) (node (lf 59926672416805) (lf 7896017198347805163550) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147973) (lf 16107962446) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388489) (lf 9002650693891923230728) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5435940877) (lf 123158389948460) (lf 9076861023945032040484) (lf 5435940877)) (node (lf 1080969475564880044) (lf 1080963977670213676) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100948774286038799349235726) (lf 1130534357749841932) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1085498367919587536) (lf 8781695088973470040072) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 963870386419851398) (lf 963880277192015939) (lf 8560226107782356140102) (lf 963870386419851398)) (node (lf 135802102669479) (lf 1008922876441165870) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 1130537656955863062) (lf 135804116164759) (lf 135804116164759)) (node (lf 3162371) (lf 8707691942095406694412) (lf 3162371) (lf 3162371))) (node (node (lf 12148121765) (lf 864790094971043868) (lf 12148121765) (lf 12148121765)) (node (lf 4228243487) (lf 1008922876978036790) (lf 4228243487) (lf 4228243487)) (node (lf 876647) (lf 1130534361507938372) (lf 876647) (lf 876647)) (node (lf 3506487) (lf 7305793436785970806798) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 8707538824106122330132) (lf 1597575)) (node (lf 100617059360903) (lf 138551351279644) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 131955087114316) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1071971070926241872) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 123156242333724) (lf 8560226081394077073430) (lf 11476787339)) (node (lf 130303739076749) (lf 138551351296030) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 792718755695558664) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873101) (lf 9076473698983914684424) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14161207443) (lf 105565196410932) (lf 7674728336952530599984) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 1008918478260371500) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 1130517865209397262) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461525) (lf 6124985642184786214924) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478020865789331144716) (lf 123159530725460) (lf 9076897092324469669996) (lf 10478020865789331144716)) (node (lf 12953526453) (lf 7527172400960118521908) (lf 12953526453) (lf 12953526453)) (node (lf 12765570287955020955674) (lf 1044926383417786406) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3490073) (lf 9076842996352382992396) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 9076626827968315326484) (lf 4630683653)) (node (lf 15637815461) (lf 131951864954908) (lf 15637815461) (lf 15637815461)) (node (lf 7822338331541218279556) (lf 7822338331533634011208) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 1108015261108060268) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552966797) (lf 900827138461597726) (lf 6789194542823244169252) (lf 112711552966797)) (node (lf 91277957943850287122169870) (lf 131951999172638) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939107644646129676) (lf 1098963530357309448) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007368016167084) (lf 8707655911099364409352) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117108525670533) (lf 109964048269347) (lf 8560172056890246201400) (lf 117108525670533)) (node (lf 134702859460757) (lf 1008905284254859310) (lf 134702859460757) (lf 134702859460757)) (node (lf 14295916741) (lf 1130511268542185492) (lf 14295916741) (lf 14295916741)) (node (lf 135805928259798) (lf 7305586270103599759372) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 12819095703) (lf 16913399875) (lf 12819095703) (lf 12819095703)) (node (lf 1564827) (lf 1135023666410192948) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 1130517867491098672) (lf 6241820749) (lf 6241820749)) (node (lf 3227941) (lf 8559964868217642598414) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 9003056024455457079316) (lf 2617319431)) (node (lf 11745468587) (lf 1080958479172468766) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 1008922878454431820) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 8707493781512778776584) (lf 16577847527) (lf 16577847527))) (node (node (lf 5301985295) (lf 810742495423397932) (lf 8560172045895129923620) (lf 5301985295)) (node (lf 3288719405) (lf 7379508371979579588652) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132676) (lf 882790748511567884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957436235950) (lf 7674737322161552801800) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 47832447049751) (lf 15033983168) (lf 9002902928456405270596) (lf 47832447049751)) (node (lf 65424633159703) (lf 138551351427118) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104419007622332438) (lf 1130504671606538262) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1693418338862825528) (lf 6789194529629104635916) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 417827) (lf 7527046286976412385308) (lf 417827) (lf 417827)) (node (lf 16980123837) (lf 1008916279908171830) (lf 16980123837) (lf 16980123837)) (node (lf 778319) (lf 1130533261190987832) (lf 778319) (lf 778319)) (node (lf 3522863) (lf 8560036925811680657422) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355901063) (lf 3506559) (lf 7674638250666331865110) (lf 13355901063)) (node (lf 90671650296583557193433100) (lf 864791194616905758) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912455614601) (lf 131956429455444) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110461640) (lf 6493920521460625080328) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3288440841) (lf 138550008373292) (lf 9076626837863919976486) (lf 3288440841)) (node (lf 12282405043) (lf 105564659630124) (lf 12282405043) (lf 12282405043)) (node (lf 5436465229) (lf 1130538755796418572) (lf 5436465229) (lf 5436465229)) (node (lf 1085498367650955440) (lf 9076861008551869251592) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3825393673) (lf 138551887462467) (lf 9076734941847163109446) (lf 3825393673)) (node (lf 105015642742935) (lf 138553498910766) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430150857) (lf 882795697320525860) (lf 14430150857) (lf 14430150857)) (node (lf 3293443) (lf 7674728317161321299980) (lf 3293443) (lf 3293443))) (node (node (lf 15369412773) (lf 1008905283046899740) (lf 15369412773) (lf 15369412773)) (node (lf 12953575599) (lf 1080981570527608886) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 1130538759554515012) (lf 1990885) (lf 1990885)) (node (lf 3473723) (lf 7674737325460087685134) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335443) (lf 3539277) (lf 7674584206371291693076) (lf 1335443)) (node (lf 11879637157) (lf 1008916278163341340) (lf 11879637157) (lf 11879637157)) (node (lf 1613893) (lf 15033958478) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1130538760359821392) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 138549405122588) (lf 8707908120375079010326) (lf 1155085)) (node (lf 8707655931444491223180) (lf 7896107270340352737310) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 882790748243132424) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 7305649318299359805448) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1946329107) (lf 123158390014004) (lf 8560181059691454447664) (lf 1946329107)) (node (lf 101716973740181) (lf 963864884029276204) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 1071941932995690510) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980596) (lf 7305577262904345001996) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 85837127663780156267462668) (lf 138552693514324) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499755) (lf 1135017069340327988) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 1071947981182058534) (lf 2056413) (lf 2056413)) (node (lf 3440925) (lf 6051198666989325418510) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 8707745989688981749780) (lf 11074084997)) (node (lf 12416589961) (lf 1135023664799580188) (lf 12416589961) (lf 12416589961)) (node (lf 1630279) (lf 963880277192065096) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 1130538762775740532) (lf 7047274567) (lf 7047274567))) (node (node (lf 918828892453707914) (lf 954849988058832926) (lf 8560081973902582349860) (lf 918828892453707914)) (node (lf 131403519221903) (lf 1135023664933797918) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886871749) (lf 698136016963354636) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007367613317292) (lf 7674674271766769500168) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087519248530) (lf 112163072270412) (lf 8781541992974418231352) (lf 954862087519248530)) (node (lf 9002857885867424759956) (lf 819750794927980590) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443482325) (lf 1130517865612050452) (lf 16443482325) (lf 16443482325)) (node (lf 135805122822326) (lf 6125057699778824273932) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 8191210140077751713934) (lf 7379409283991684235292) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056371) (lf 138553498959924) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 1071953478740197424) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 6493992582353198022670) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764852231) (lf 3342703) (lf 9076897043945958047764) (lf 4764852231)) (node (lf 15772016811) (lf 7822203200455068467230) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 131956429389900) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 5534662808028219293704) (lf 16577781927) (lf 16577781927))) (node (node (lf 783713206178758790) (lf 900814488306475052) (lf 8781541981979301953572) (lf 783713206178758790)) (node (lf 132503030849709) (lf 1008905284120641580) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854107422429315212) (lf 936833944040112140) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192107185) (lf 9002902895471056437256) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118209782145171) (lf 16913006755) (lf 8781587035567761784900) (lf 118209782145171)) (node (lf 93696104730989123407757334) (lf 1080973873409228846) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577650899) (lf 936833944711200790) (lf 16577650899) (lf 16577650899)) (node (lf 139104664527037) (lf 8560081960708442816524) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1466531) (lf 1008900885000323100) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 7896125297933001785398) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 891820488761327684) (lf 15101321375) (lf 15101321375)) (node (lf 3391797) (lf 8560081961807954444302) (lf 3391797) (lf 3391797)))) (node (node (node (lf 73735) (lf 878297595318222876) (lf 8707691947592964833302) (lf 73735)) (node (lf 90673421238057828838834188) (lf 7822239229252087496734) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027399365) (lf 138554572980310) (lf 14027399365) (lf 14027399365)) (node (lf 15906726091) (lf 7674512142180183867400) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225005487863463944) (lf 105564794544174) (lf 9002947947960004640806) (lf 1225005487863463944)) (node (lf 16308953267) (lf 131954281644076) (lf 16308953267) (lf 16308953267)) (node (lf 132505178579145) (lf 738668406630473742) (lf 132505178579145) (lf 132505178579145)) (node (lf 16577896691) (lf 6051171644292049518604) (lf 16577896691) (lf 16577896691))) (node (node (lf 153935386165256) (lf 963882476215304259) (lf 9076843028238220197958) (lf 153935386165256)) (node (lf 9076653869361651925142) (lf 7822239241346715402292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15034138836) (lf 1130517866685792292) (lf 15034138836) (lf 15034138836)) (node (lf 3482023) (lf 7674737324360576057356) (lf 3482023) (lf 3482023))) (node (node (lf 1368103) (lf 7379517370382741323804) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 138554572718134) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 1130531063107223622) (lf 1990887) (lf 1990887)) (node (lf 3178821) (lf 8707800029585975410702) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 1138821) (lf 3162439) (lf 9003056021156922195982) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 1135007172124917788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559217) (lf 123158725656648) (lf 12953559217) (lf 12953559217)) (node (lf 1925283) (lf 1130537660177088582) (lf 1925283) (lf 1925283))) (node (node (lf 109960357789828) (lf 918823944650850332) (lf 8707745990788493377558) (lf 109960357789828)) (node (lf 130303739125901) (lf 900825489194156062) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595131529) (lf 698139315229851656) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 6493929528659879837704) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 123156979802158) (lf 7674674293757002055728) (lf 1204243)) (node (lf 29140480991253) (lf 7896107278036934131756) (lf 29140480991253) (lf 29140480991253)) (node (lf 131956429430988) (lf 1130500273023090702) (lf 131956429430988) (lf 131956429430988)) (node (lf 16309182643) (lf 7674485122781442850828) (lf 16309182643) (lf 16309182643))) (node (node (lf 221203) (lf 138552156905548) (lf 9003056057440805912656) (lf 221203)) (node (lf 3825655861) (lf 918839889180065844) (lf 3825655861) (lf 3825655861)) (node (lf 761939) (lf 1130504672680280102) (lf 761939) (lf 761939)) (node (lf 3408145) (lf 8560226075896518934540) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409359877) (lf 3539279) (lf 7305703368091958116372) (lf 1409359877)) (node (lf 11879637129) (lf 7896125283639350624284) (lf 11879637129) (lf 11879637129)) (node (lf 97926681115941660810297348) (lf 138552693751892) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 1130537662458789992) (lf 15638241477) (lf 15638241477))) (node (node (lf 5167751181) (lf 878296495940796446) (lf 9076897045045469675542) (lf 5167751181)) (node (lf 26941189349415) (lf 7822338308443889827870) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 1130517864806744072) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091565) (lf 7305658325498614562824) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5704687637) (lf 900827140072210486) (lf 8781587024572645507120) (lf 5704687637)) (node (lf 103916265447589) (lf 1080980470344876076) (lf 103916265447589) (lf 103916265447589)) (node (lf 51132995510293) (lf 1130485979774369812) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 9002677717688710758412) (lf 2023543) (lf 2023543))) (node (node (lf 8117414155484147122316) (lf 138552827101251) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564861) (lf 1135019268363616308) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 828759098861748272) (lf 1728715) (lf 1728715)) (node (lf 3408159) (lf 8781316789903305113614) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 8560181044298291658772) (lf 11074183301)) (node (lf 1044936280432230564) (lf 138554572505116) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1035945575462789314) (lf 1135023667752370248) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 6124949611188743929864) (lf 7986798663) (lf 7986798663))) (node (node (lf 3154239499) (lf 123158389833758) (lf 7305739405685070168100) (lf 3154239499)) (node (lf 131404458745999) (lf 138554572521502) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724033677) (lf 738675560435449868) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503516619794991923246) (lf 9076626821371245559816) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3691175955) (lf 13087801422) (lf 9076734934150581715000) (lf 3691175955)) (node (lf 31339772796967) (lf 900825490267897902) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 1130537656821645332) (lf 134704470204565) (lf 134704470204565)) (node (lf 974953) (lf 8560027917512914272268) (lf 974953) (lf 974953))) (node (node (lf 12886196380) (lf 1008893188418813980) (lf 12886196380) (lf 12886196380)) (node (lf 1548349) (lf 963875885588070454) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 1130538758212337712) (lf 14832803997) (lf 14832803997)) (node (lf 3375405) (lf 8560027918612425900046) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 7305649325995941199894) (lf 10134560903)) (node (lf 24741897609229) (lf 864790095105261598) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101424440460528091144) (lf 138552692867150) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 132506789404873) (lf 7674485120582419595272) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 783713206178758790) (lf 107213927071788) (lf 9002947946860493013028) (lf 783713206178758790)) (node (lf 16174686381) (lf 7527091331768779194412) (lf 16174686381) (lf 16174686381)) (node (lf 61028197556295) (lf 1062934733606715404) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057856689) (lf 9002947931467330224136) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 963857191810515078) (lf 109962102161480) (lf 9003056050843736145988) (lf 963857191810515078)) (node (lf 105015777091735) (lf 123156979892270) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577650887) (lf 1130533258909286422) (lf 16577650887) (lf 16577650887)) (node (lf 9335178535360133824700) (lf 7305739392490930634764) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10773348923200854310916) (lf 1008901984511967260) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4228309039) (lf 123157516763190) (lf 4228309039) (lf 4228309039)) (node (lf 15101305041) (lf 1062957274601717828) (lf 15101305041) (lf 15101305041)) (node (lf 3359031) (lf 8781478919489890746382) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3408201) (lf 9076897040647423164430) (lf 1138823)) (node (lf 12282290311) (lf 954868684588482588) (lf 12282290311) (lf 12282290311)) (node (lf 581699) (lf 954875284074168396) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 1130531063778312272) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 954848888547205148) (lf 8707754997987748134934) (lf 9597722763)) (node (lf 130304007577741) (lf 963875883977457694) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012041) (lf 738675560167014408) (lf 15638012041) (lf 15638012041)) (node (lf 13429720636300764741676) (lf 7674521149379438624776) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12013707411) (lf 138551552753710) (lf 9002839867066505691184) (lf 12013707411)) (node (lf 64324987297813) (lf 918828887218683948) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 891797947900542990) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576213) (lf 9076437672385918910476) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269907) (lf 16107724878) (lf 9076861061328427384936) (lf 1269907)) (node (lf 106115288719541) (lf 123158188687412) (lf 106115288719541) (lf 106115288719541)) (node (lf 778315) (lf 1130512369261789222) (lf 778315) (lf 778315)) (node (lf 3375385) (lf 9076734909961325903884) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483134469) (lf 3473749) (lf 7674674278363839266836) (lf 2483134469)) (node (lf 15637733513) (lf 954848888547295260) (lf 15637733513) (lf 15637733513)) (node (lf 125908377247941) (lf 16107962560) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 1130534364192292972) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049477) (lf 105564056305694) (lf 7305658340891777351716) (lf 95118293049477)) (node (lf 61026049810471) (lf 1135019266887221278) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344237589254090412032012) (lf 1130533257969762312) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307497500845) (lf 7231916385199915925512) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117108525670547) (lf 123158390030390) (lf 9076861030542101807152) (lf 117108525670547)) (node (lf 134702591025317) (lf 131956429127724) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879316) (lf 1130500273425743892) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986667575) (lf 6493929530858903093260) (lf 7986667575) (lf 7986667575))) (node (node (lf 10551960982613777399830) (lf 16913268803) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056381) (lf 138550545334324) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 891809493645049904) (lf 1663131) (lf 1663131)) (node (lf 3522847) (lf 7231799294908138962958) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3211625) (lf 9002947938064399990804) (lf 1105927)) (node (lf 1044936280432214152) (lf 7527046288075924013086) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1035945575395639430) (lf 138554572865608) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 7305541231908302716936) (lf 16577798375) (lf 16577798375))) (node (node (lf 5301723143) (lf 783720904101576748) (lf 9076626836764408348708) (lf 5301723143)) (node (lf 8781505959783715651726) (lf 1008901985585709100) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121509793800333) (lf 792718755963994124) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080995317913796782) (lf 8707745983091911983112) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3691175943) (lf 117660629778499) (lf 7674737355146901635140) (lf 3691175943)) (node (lf 65424767508503) (lf 963875885051199534) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856248672326) (lf 1130494776001740822) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 958521) (lf 7231871351402665394188) (lf 958521) (lf 958521))) (node (node (lf 303139) (lf 6715389547731715719196) (lf 303139) (lf 303139)) (node (lf 12953559221) (lf 7527172402059630149686) (lf 12953559221) (lf 12953559221)) (node (lf 6376054863) (lf 1130517868027969592) (lf 6376054863) (lf 6376054863)) (node (lf 3359023) (lf 9076536752677232869390) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 7305658333195195957270) (lf 11208351879)) (node (lf 59926672416781) (lf 1008905283181117470) (lf 59926672416781) (lf 59926672416781)) (node (lf 110514274869385) (lf 16913268814) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145189) (lf 9076437670186895654920) (lf 16175145189) (lf 16175145189))) (node (node (lf 3288457225) (lf 131952938606636) (lf 6789194543922755797030) (lf 3288457225)) (node (lf 1466419) (lf 1135007173198659628) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 1098963530625744908) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1085498367919587504) (lf 9003056017858387312648) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7896026205551422750854) (lf 963880284506996808) (lf 8707800060372300988486) (lf 7896026205551422750854)) (node (lf 135802102669463) (lf 1080980470479093806) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 1130538756467507222) (lf 135804116066455) (lf 135804116066455)) (node (lf 3187075) (lf 9002839847275296391180) (lf 3187075) (lf 3187075))) (node (node (lf 11611185285) (lf 7379508363183486566428) (lf 11611185285) (lf 11611185285)) (node (lf 516143) (lf 1080980471015964726) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 1098986071620747332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359035) (lf 7674728318260832927758) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204363) (lf 3440973) (lf 9076473705580984451092) (lf 1204363)) (node (lf 127005875364007) (lf 7527172387765978988572) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 138552156880972) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 1130534362313244752) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 123155771842588) (lf 8707800033984021921814) (lf 13624270987)) (node (lf 130304812884109) (lf 7527172388865490616350) (lf 130304812884109) (lf 130304812884109)) (node (lf 15772262603) (lf 1130500272620437512) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 6125057697579801018376) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161436819) (lf 954862087988478004) (lf 8560172052492199690288) (lf 14161436819)) (node (lf 93091568007182266614972436) (lf 1080976072298299436) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16309199059) (lf 1044920335231418382) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461493) (lf 6493920523659648335884) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478164980977407000588) (lf 123159530078275) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105565532897460) (lf 7822320306140008218676) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827037) (lf 1130531060959739942) (lf 1827037) (lf 1827037)) (node (lf 3522841) (lf 9076861010750892507148) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 7305793440084505690132) (lf 4630814725)) (node (lf 12416491657) (lf 138548934721564) (lf 12416491657) (lf 12416491657)) (node (lf 8412634141899923931268) (lf 7896125307828606435400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1130538762238869612) (lf 1892455) (lf 1892455))) (node (node (lf 774704907278172292) (lf 918821190502998046) (lf 7231916400593078714404) (lf 774704907278172292)) (node (lf 97318524510351) (lf 138549068939294) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114897932) (lf 1130537656016338952) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8855504637150434525356) (lf 9002803816279254106120) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136348821) (lf 109964049014856) (lf 8707746009480191049784) (lf 117110136348821)) (node (lf 134702322458773) (lf 1135006073821233198) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416787) (lf 891797948303196180) (lf 16443416787) (lf 16443416787)) (node (lf 135805928259766) (lf 7674521151578461880332) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 14966579351) (lf 6346391615862070296604) (lf 14966579351) (lf 14966579351)) (node (lf 2056383) (lf 1080981570393391156) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 1044931880975925296) (lf 6241820701) (lf 6241820701)) (node (lf 3260709) (lf 9002686725987477143566) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764803079) (lf 3309933) (lf 9076843000750429503508) (lf 4764803079)) (node (lf 11611234443) (lf 864786796570329118) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 1080980472492359756) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 9002641686692668473352) (lf 16040911047) (lf 16040911047))) (node (node (lf 43433863667727) (lf 819749701120606252) (lf 7674737337554715590692) (lf 43433863667727)) (node (lf 167129056133164) (lf 7527082324569524437036) (lf 167129056133164) (lf 167129056133164)) (node (lf 8117504253868195217548) (lf 1130511268005314572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407344877742) (lf 8560181037701221892104) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84023517546408279781031942) (lf 16107700387) (lf 9076689904751377694788) (lf 84023517546408279781031942)) (node (lf 93696104730989123407855654) (lf 7527172397661583638574) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856248573974) (lf 882790749182656534) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072827) (lf 7231916387398939181068) (lf 2072827) (lf 2072827))) (node (node (lf 1351843) (lf 774704903049543708) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 1080973873946099766) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 1130534360702631992) (lf 6375989279) (lf 6375989279)) (node (lf 3178801) (lf 6789194530728616263694) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13356032135) (lf 711654507528044572) (lf 9076590800270807924758) (lf 13356032135)) (node (lf 90673421238059478307651620) (lf 7379517371482252951582) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012103) (lf 138553499222100) (lf 15638012103) (lf 15638012103)) (node (lf 1925227) (lf 6789068426640514777096) (lf 1925227) (lf 1925227))) (node (node (lf 5435924489) (lf 138551552737324) (lf 7674728331454972461094) (lf 5435924489)) (node (lf 12148170899) (lf 954868685662224428) (lf 12148170899) (lf 12148170899)) (node (lf 5436465225) (lf 698139315632504846) (lf 5436465225) (lf 5436465225)) (node (lf 1085497268139327664) (lf 9076870015751124008968) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3825377289) (lf 138551888470088) (lf 8707908146763358076998) (lf 3825377289)) (node (lf 135801968320663) (lf 138554572652590) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101255881) (lf 891802896575283236) (lf 15101255881) (lf 15101255881)) (node (lf 3326211) (lf 8560172032700990390284) (lf 3326211) (lf 3326211))) (node (node (lf 15369281669) (lf 1080962877084827676) (lf 15369281669) (lf 15369281669)) (node (lf 12953575583) (lf 1135024766056054838) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 936857584546742342) (lf 1876163) (lf 1876163)) (node (lf 3506491) (lf 8560181040999756775438) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597587) (lf 3359055) (lf 8560027921910960783380) (lf 1597587)) (node (lf 12416508069) (lf 1080973872201269276) (lf 12416508069) (lf 12416508069)) (node (lf 46734412161093) (lf 16107700302) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 1062977065811017832) (lf 7852564517) (lf 7852564517))) (node (node (lf 1946263563) (lf 138548934631452) (lf 9003056025554968707094) (lf 1946263563)) (node (lf 8707709976289488486540) (lf 1008916278297559070) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921925) (lf 1130511267736879112) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104396091621) (lf 7674584199774221926408) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3556941843) (lf 138550546030644) (lf 8707755012281399296048) (lf 3556941843)) (node (lf 134702591025331) (lf 123156845674540) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309182611) (lf 1130534357884059662) (lf 16309182611) (lf 16309182611)) (node (lf 1135041812513849524) (lf 7674512144379207122956) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10537312397) (lf 138552692867139) (lf 10537312397) (lf 10537312397)) (node (lf 516147) (lf 918833285265195060) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 1130534359494672422) (lf 1810587) (lf 1810587)) (node (lf 3473693) (lf 6493920524759159963662) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 8781532965983954173972) (lf 13221568645)) (node (lf 15637881009) (lf 1080981568782778396) (lf 15637881009) (lf 15637881009)) (node (lf 47834058006599) (lf 123158724722760) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274535) (lf 5239505895649074839560) (lf 7047274535) (lf 7047274535))) (node (node (lf 7527046286980775231620) (lf 963857187447791646) (lf 8781442902787499622436) (lf 7527046286980775231620)) (node (lf 96218744414351) (lf 1080981568916996126) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 666609712476880908) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 8560117987306438590472) (lf 1957999) (lf 1957999))) (node (node (lf 954862087049461892) (lf 112163071557699) (lf 9076689898154307928120) (lf 954862087049461892)) (node (lf 9002839869819446395028) (lf 7896026214343152943150) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832803989) (lf 1044920335634071572) (lf 14832803989) (lf 14832803989)) (node (lf 1112522164304265398) (lf 6493992581253686394892) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12953313437) (lf 7526983236581629083676) (lf 12953313437) (lf 12953313437)) (node (lf 1400987) (lf 138554572701748) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 1130534360165761072) (lf 16980386013) (lf 16980386013)) (node (lf 3211559) (lf 6789140487533087719438) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617434119) (lf 3482023) (lf 6125057705276382412822) (lf 2617434119)) (node (lf 8633859947400709554314) (lf 1008901984646184990) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 138553499156556) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 6493893499862860808200) (lf 15503777959) (lf 15503777959))) (node (node (lf 86871016292486) (lf 918828892922937388) (lf 9002902910864219226148) (lf 86871016292486)) (node (lf 12953460911) (lf 1080962878158569516) (lf 12953460911) (lf 12953460911)) (node (lf 8707854109071898083468) (lf 1130517865075179532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192074449) (lf 9076689871766028861448) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 100615985488007) (lf 16913006659) (lf 9002947964452679057476) (lf 100615985488007)) (node (lf 101717107957927) (lf 1135017068937674798) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134423) (lf 1130517865746268182) (lf 14430134423) (lf 14430134423)) (node (lf 1139548161054703836) (lf 8781442889593360089100) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1351717) (lf 1080958479038251036) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 1008918478931460150) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 1130512371275055172) (lf 14967038111) (lf 14967038111)) (node (lf 3424565) (lf 9076590795872761413646) (lf 3424565) (lf 3424565)))) (node (node (node (lf 73733) (lf 810737553593761820) (lf 9076626829067826954262) (lf 73733)) (node (lf 90673421238059478307602444) (lf 7896026205547059920926) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035269) (lf 16913400032) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 8559955857719852957704) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023080049508360) (lf 107215270035502) (lf 8707908129171172032550) (lf 1225023080049508360)) (node (lf 16308920467) (lf 138551351410732) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353741) (lf 738675560569667598) (lf 132506252353741) (lf 132506252353741)) (node (lf 16443662547) (lf 6124958620587021942796) (lf 16443662547) (lf 16443662547))) (node (node (lf 153935386148872) (lf 123158993141827) (lf 9076861042636729712710) (lf 153935386148872)) (node (lf 9076626847213796245654) (lf 7896026217641687826484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14363033800) (lf 1062939682415673380) (lf 14363033800) (lf 14363033800)) (node (lf 3514795) (lf 8560181039900245147660) (lf 3514795) (lf 3514795))) (node (node (lf 10846928735012479320070) (lf 7527091322972686172188) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 864796144030826654) (lf 918844288031883336) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892547) (lf 1062958374113345606) (lf 1892547) (lf 1892547)) (node (lf 3195205) (lf 8781587005880947834894) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p38424 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd54102532f8ca2105c23b844aa64b0124992532d83a2192c102473b8e764cae37e874f21cd4ca62918543084e434a993c0230056009c80e90d30a8610543139325890610e2991c23f21754c861548202a63f103c0e8864b040a110c1a2854b0e754c7615280e6a637202c97d8202a633067c02080c0a58f07449635317800a0054318854108714c560cf80050022150c09d5313a5fe4c463a690e6851b0a3414083c4a61f0dbc2b58738a61b1954985c74d261348648735307833e0732982d0e70a524072981c17520d14c063fc880ca5ff001400892fd8a8a0cc409f52fb908a1f0a97cc74721d14bde14784d101754bd632a873f25e7180c36b45658aca157c2d852f1a4ea2132977c2ab04054bb6301871aa5d742ec077929d1f894ba61818720a5cf01dc8fd52e58dfa18c430652e38c62150493f4849882a2122970c02b084a12740b880ef01ea40747e28f4525bf067c95152dd86aa4b3296dc409038d4b66323854d08850e0632d806b08990dfe1bf83b107014b5e01c873ca4cf073c93352d58e360be435e52cd83a24b32969c56908994b46004800502c94b3e0028166a59b18fc02f82048e4b105c223434380e2112a19fc34307520cfa0b6c567088d05a60b6801102d11c7e08681388d7b1c942fa871e8d731af42f986b8a59713ec2de84de8f97217c3e552c98e1a309a963c7bd100e080c06a9294a58b094c15a52c38c6a07ea960c37706de091a367c67b0d9d4afe04780b686c70da41b183c484370fec1fe821aa57b0fe41bc52bb821a059a95cc5f10be61b3a95bc81510d6208295ac0a714514ace192813883cf073c017827303cd4ac6086813ea55f1bdc956c67b0d754aae04780dc8e7b023c05d47398e7217f439e52a983b24a9e32e821a90e30d6443887eb90ca1faa952c29b0546095c05c52a3811e02e2950c191031602e294fc5170e114a7604780dea537076c12b8020a5330d341025297854a1b4294ac64b2527103c2205291881e018c221528f85ea0f12946c04902754a2e0ec86590c194a2607c80fb1cb11f6643087d8a50f199410192858da6213291fc011247d4a0e232845919454a0612a82c8905b2194416527f882a121401f8438a4fb18343ac87030b6149ee00187b110ce1db2431c1cf23b207aa3bdc77b10c549e620684249e3700bc01b8f1aa4ef1ec493ac867100d49ce2cf85af09ad49c60e781e6a4df019c043526d8c9a19d2934c75924d149ae206861508be1092934c6ff0b61499e1848617006607a2932c7190ec50306086813a817b02f400380c0a4c706141f4814b035d49860c283ed01ae06c225bc7150e1e1832258c4b10b1212da92fc5d3030a05340d6925d8aa6496e8ee87a88ecb17243b252598eae1d8c3b286fd0c5618320a1c2e30ddd04f609e80090285495e02484348ee7005c00885df01bd1dc600187730ee14956340849aa4a7024c25d80baa4a301d4928479390ca1e4a928c4170ade196c227524f8c4e10ca806c6390c764032926c61703cd484e20b9212a49715142be52498dc60392923c5670899491604a82bf01b9490e0d9924182ce48fe00b80dea47b072c2e081c6a4770bf41e252398b86136a91bc2f506f548c60d9923101b948d6024813ea46715a42275231802e059a917c3db07be07ea916c10d02d5112620b8448a457101c1e25229882a075c0258020a44f14542d845e78bce130c28152258c5a133421952239a3e34742d852218f66213a90fc635009610da401c845100548760d98165002e03723d9c8690f65486e0d980e2a4331bf439d44498ad211c4224521788e64856328920ca42715a4238844ca3ff043c1e247bb836647fa3bcc7790f75026e0c8809aa423025c06f520f882e1122906c4170895482e32b865f059547ee20b91faa4134744682520783de00820b7c01702dd48161fa840aa40713b4900c77d0f5547fe06f801702c947f633d86cca3f7197c22551f983b2086a8fbc3cf081547d60898164a3e704340b2413583260732097c135025e00828f8c385081547be32d91ed882e113a8f5c4170cbe113a8f4c1d90cbe086a8f3c5bd09f6135a42dc3d10815207e437881e8f17216c3c5485590c221528f2c6fd0e351f963f28c7f0d522cc23f2c6a50d622cba3c0c7810fc9478e2df91e187b6477e3ab8764906721a43ff482590de20ca3bec77d10491f2643587c89073211c41c51dd8ef620da3f6c839108e1fb28edc2df0815476640188450f71475e1e891baa3ab1f7c432879ca3a71ffc434884ea3a306340c880dea39f19ec35a51cd84aa0b2a8e5c64f0ce91abe12a86af03e20a6a8e4c5f10e6d471e2fe86030d9947162f885f30d99470e32a8736a3830fc453b51bf87360d628dec1db03ba0f128ddc255053d46e63de88670ff946de24c85b0a36b0eac16551b380da037a8d8c77d0f1204023cdc86b0f3546be0f683d705311f7643587dca35b106420d85b0a35712ec2d851a98a1e154a8d3c2f5234b09541eb83c4a3470bc41ac48498c6210e236ac7b10da7219c3de40e58da617ec36a40e381c6003c07247d58f021f523b7c76f109217ba8d0c2b510e61f4642f87d08f9f21bc3e7519f80ca037a3d2c86f0f491eb642387ac90db21bc436519d87ae0a6a3bfc77f0f41466e0c180a3033604048ccc79b10d61e1a8cbc49709a91a1e34383bf0b61) (ReplayFast.packedGroup 6 0x1ac225485da1923a7c0d1867700ea4c0a3ebc45102d919de0d1832908a2485487041a3a1c2218474f824321ae4c944308e9f00d242c432580651f8a019c834804f081e438486492410f8a1fe440681a30c9a193c87290e909d6153422241a38cee068c85d467790c23a7c12090e0834743240d1874921d1068e992804f21ae218474f806720d201a485892410f8a1fe442e80651f8a0aa432590e10346188c33790e326a613ac33c86c683474c944308e9f009e435c033906900d242c492087bd10ce1f5c3e287f910ba01947e282a90c96004c0028015001e4cac6be8d7b0c1a19dc97090e50d021cd42b1855d05ae03ac2d882611e8a068c05b4861a64a435c19490e108ae434c991901d02ee432443090bb02e24c848345325a1ae4c949a68861847e438242cc86110b14d36870824326991a3e137861909561a3a9a6ce9f21764d9c870832908ae434c9919347a68e4072992d0d721c24c949a682411d3d4d3686b90c90652438422b90d326464d329bbc5410afd4c8e3139322a6a7471487253518366059a992d32526a23a7c85d832908a24d4c9bb8fc4a6a74c949a88e9f26a60ca42288087000e4d7a9bbc0eb269e3d129a9d06921924c949a88e9f065211449bb535180f609129a6c17720394c9619490e1264a189c8698457045e3a7a992d0e121920ca41178e9f08ae434c0bb901d2647150c99247ef90de1fbc1d25301a0d24324963c1751d3d0ca68708329258e4c040388fc500d63a7c0779322a60301ac74f807526a14b1e19490e1258e090c9805327a69a49fc8695301a1c20ca474f92c726024c8c990c06d01de3f12982c1d126414c0674f9069264e05c480e935300f2435c858864b258e013c0028011047e4d5c85d90e90c9e03d47a29301033e4c5409c813b21a60e441ca9305039a4cb42b9857902a230129bfc0b502754df637e8734a6a708b4963d0d726fa01a4858864b00ca3f1403390692192103c02780050022003c6be8d7b02e640741209357258e42ec874886701d61ff47a29353033e434c09d80b90a464d3424e8420a6fb435c74f90c9009e4d44039806d21623f143259327081e05dc80e80e9258e3d1443393190ffa4ca29bdc6230cf61b6435b5329a69a4ca29bcc64309d64a4a920c34b26590ca687083291d3e4dd41948e9f21c2090c86b90c926f241a41178241216242ec92092fb891e021a920c64b00c60744003800900723d140758fc5036603740b29241054a0d1497d880aa6f3123c9bbc087007605cc80e5375882e194423d844aa6e715142c153718076021a9b7c3d105314db620a8438a5f74bec103536b87560b229a7c039010d1e36433878c86534384997832882df05bc06e533586960812323c415008a4d3a194d0d70c8e43241949322a5c313ac3634647a5c205d40bb9069203a04349a693191e8a03a499a8fc5216206cc32381670ad643a29a6c5430a8a4d3486953018c1e35f46bd9300a6bb0e540e3432981ea3d140778fc525c2183c6be8d7b0652432411690b126ba43a4980d35321a6187487386fd260240740b8906903664da62b5836f02d14c0619885450e410ca60ba817720d240740d98041033e043406081670ae6072218ec329063a0f1294cc1d12531191e02a834d26ae4cb483487c52602191a9b3c0f51e8a03bc9ad8fc48d1f19e43475365833e02e29b1c19f038d4b4e328841725a54d862f2853f0b054b4e23b92d2a6bf06cc06f533581ea08a485d52e1a5c24cbc86b52eb8bfe180401046478366191c02b9240a5c301fc97090e900ae4bac858935720d2074432393351e8a03a47e281b32482202c42287c3265a080c1a282a52439490620784430a9649029abc40f06aa4b649969349a5f6202a99ad2e121d24d7485d864700ae4cd47e292c710ce1ff4207935726914cd60e8864726694d760e8864700ae03bc07a8fc51e8a4cd69ae880b108a1f0c9968203068a0d54152921d20d14bae97090e90452076402b8d7d1af642ec07780f51f8a3d14047935d101221a43ff9335004600ac01390d3203a105496f8021099e12fc08885b103764baa99ac40f26ae4cd29aec40f25b241a49adc1b325394d3e2688436a66f133c25f85b0a5c34b8492390d68ee71dcc2d852e1a69e42c497090bb047e43240ba817720d240742b5933725763d140d980e91f894cde993840f00aa4d64996834506964cda9acc7bf10d21ffc9abc17502ee41a480e810d0082067c994813aa5c342c403d82d3048a03d47a280ef1f8a023c325805503a2193c6be8d7b264e4d4c86992e1260a080c9aac2a501c14c1607a8f45081e1efc3e288690ff21ffc4068425084e110c24e854b25be486498252e1881e01541a2836f265a41a43df88690ffe4b840b8804120394d4e20a86270906011421b8439099e12fc29a85b10ac617842c05247882e193c23b9246a6a34c0c86452df808203bc96f8fc4a69f08a485d80ef01ea3f147a2822d2192193c9958737011e082407042b7856e0a0c04a825ea69b1874873534b8e020f129a4c23f21911b3e36c86cea68f05c483453458a8e0cc43905343811e0382140c041033e024414080b6a533192494c53418cf61ada99fc40d0056109a99ec34502d54cee13086b6a6731bf439b5325882a4c9299bc17720d240742b5922ca66b08b486453338f361e9a998c1d10c92)) (q (ReplayFast.packedGroup 6 0x17ba2cac8410b291fde42185948feb20f42ca47f3907e16521d2c7f707491fc63f983a48f071fd41d2476d8fe20e92046c7830119000e3b680028eeb1dd400147778eee000a943c64b00c6138c94952618cae1c9292bc05d26f14956031932c8703105c1c04343882e0d0a10dc1d90435493e0eb92c2a4671d6494f41e78c36079a917c06325293c6e0198f1aa44b106492a47658eae1d9290fc5d724c1484e20a9256889301d422451e983ae48ba86bc415244942c620a924ea0d301d49094119831e0462384c7590e11097e0ed825e8937106424d41a78316069a0fdc1d703f510d620a84348877105421d47638eae1d8a3b0c7570ec11d7e3ab875e889b105c226430183ba0c02290c41b0a4106f60c681bc8ecf1d5c3b34437882a10da219c4150865218632d8860856f076c15b4fc580ee47a221cc415243d109e02e80631f750a8e26384368347068c86b842700c642c402e8fc508720a8c03390690f7643260b1820901c541a621c81a321ae109c02e8fc510560a8a0d1c1a3087140762b7865b06de48623e2c32507890a8e21c9069246601a494390c902e640749b890690872114423c87c500c2435a14ec29d07560a8a943c439045648ce83490b10872017c21381a383461dcc97c51fb80d6021a874c06b241943960cf88698272214e00b80b68f8b10e421381a3250e1dcc874863b0f8a439c87288692162149c42950e788f2434e03590bb8cae4832434c47900d647ea3e2c1a30872109c3b990e90e9643223b9c4790cef105c2b38380884f10e40d190d7084e19dc22a90d325c6439c3a887430ee6432233bd23321921f140d1867725f120de33d86b28cef4a1c91990c9084e068c86b863d087208ac2b5836f2162149c33b44278346435c21c8837084d1f1685d823d0871154e0d481ca884f41a42a9901d250e05cc8648439084e08ac85845538872435c0d1883720d24c2c8588869084f435c0d1863d081e154c3fc87c5265a0544213530ba4664c2c86446478c5a191a8d3c3f9234d1e863d083a5108e1fda985c22b08714c26181813ea58f06cc06e52878872068c309861521ce4b8c869483788aa20dc86952458ff21f12921c03b24dd3d1624c84da9d3f0d7c1e248698872068c3078615264d214e11e90ba906f4b8c988480780ca021a3ffc00701c1154e0d1863d10a61992293c1d105564a1a220d2850cc9109e2238442884b00d4207884f109a21a443387ff100e109421384430882149c29285cf092a165441b85529057019c9214447a5e2199221cce9f0346081423190d3082a117486b84511056150c02484390be218c487384470ace1d0c874482b9d3e068c102846321a6105422e90d708a220ac2b48075089a196c87493770e86439a415d3471d3d05b632d816c8cef4b1c872456390d620aa225d2690b6204542904205834608142b18676840b068c97c844b20d24c3410247bd881a109a225d245089642c474f82050cee05c480e865b034618fc7a2846b21a61854332884d10ce1ef4966874d068a4c227a2c41703464c4c226444ba61e08160d190c92616112c85d8e9f040a01540298051216241a47e282b9254d081633b865b1d3e068c0bb8175203a41a403a8861021a4aec235816b0366434c1a283771f8a103430a802b21623d140e8863f26b20812990c1d104091cee0e8863f266919de0d186770e7615ac97c473ba0d23a7c86b80570e76068c31e840f0cee152c221880b108a1f0c22590bb261e42c40e88205068a05c480e8409072e0cc498842b78cfe0ada98dc3db07894c3e2258225217519de33b9245a48a43a233bc73b0cee4c361b78738a60307449bc82b12635438615293428cef1cec8348e9f0346198c0b8901d0cee438424852c7a61a068a39dd0c903461cec96390690ad64c2a39dc1a30cc6092c86493010e764c2e3a590e89e8b03a47a2473b8cba0ddc39d52a780e607641bb92a6a607067c09c444f882e113a977c1d125dd4b86973837ea5bf150c2bf444f80ee113a969c54f0b2a20de41b8865108149163a381a2a48318fc98252338ea6068a8fac07123d947ae30a90e38c721992870d3110dfa18c49a24d7b882e197c919444b85a6068c331824f089641a41248d7b1d3d35f614383c49af70dac0398d7d1af603bc07a8fc51e8a06cc90e91f5248a0b0c1e281a1080a071a3b9d30f21d1112e16981a30cc6092422584cf0ac7159c97c44cf80ee47aa225ce9f02e24074029814505a6068c331824f0492112c2488563009210540ec8d7d1af603bc07a8fc51e8a01bc04792df0042133c25f81110ee521461ca81cc8ac7068c97c81a30cba0db4985444b8346435c22e863d081e4d8433b854b0886202c42288510896158c011802b21a610542a184390c1e19922b1c1a321ae18f4207845d0a96110c40488690ffe07646be8d7b2652160c07780f50bb63f147a291ad0ae201bc04780410a3a0082225c67726c235f46bd85630aba16c40d1863d081e117433b854b0886202c422885101ea3d1496f84c1089519de0d1857f0a8a4c42225d0e30653184433241a3a1c2068c32884170652114433b844b1d3d217603a92d28faf14e42d846778fae43a40d1885d0cee01d48348171203a4bfc3a090e690c3105c03a856f08991f5e87081a30ca2105c3eb832890bb068c87086510652114420b885d0897) (q (ReplayFast.packedGroup 6 0x1854986884d0da649d492a8443068a1cb491684251f39407e0d18421011611e4228901f215e138c02e863d252649d4426930d090a42b280fc1a308a218fc07990b9250e121493a90d1216d2f4e94292408117108422881a3047a022c5e98fc72166432c80f905f88f2436280fc4e327153efe0cf813c97a708f4083808b0842068c5e9823d0ea642aa5e9c23d08a218fc2428bd3218a11e487290c697a718fc02c84510e761f0c369880b109a4a1c23c90a8811708f40458fc7020f1d4c7df408b884211440d1810720d6417c31f808b20ce4a1c93a884d090a4c34832408b847a020c8f7808a820f08f4210808308a2068c5e9906321be436485990d5081e138c02e928703a24c049618809101a0d14922816b0406041c086901f006a031c3b850df834648bc85790ad09c6017431e90df252548be0d193010ea6431c86290e5a50e437e93a90d1909a4c32854d30d21a1418e2428420a0c316f426a4bd388f210860d1842117a601a41138fbd269e03e477e4bd3884208bc0d1932921ca10845e9805900d221bc1158227266a138c0799060826304c408c5061a17a42d431e934f25263cfc40488331f9a42dc971875121813f36018929e97a7089c8304421a65210845e98fa904863efc2bf81731f3a15143a78fcc987b0fcc20583a906f12f4e21090e52652068c5e98c3c9f9318743de4c3d848630f4271938d1f9203cc8544fc980ba49b49c590b4987b4de499a4bd38482108254ecc3d153a052c5e94c3d82a2053453b4421987a3eec8728fc720c63ef40d1863f1f9213d4993857f1f82148c30a930d23a61082861d3212692110a7e4d3811f8618fc91780f924ea3bf4426930d0cca3f0430886471f9142fe0a88442a0c730f47e3932921ca3ea47dd863f00be08f47df873b0da621340b98f9d00764c343328fc10c1e40662a1936c987b4e048729329034630f480c84e321b242bc85c863f24821b4c426930d0cca434430992e321bd406680c805901e642f485c90a90c7a212c9619287108242fc1a292752186213432a92192182406e3098664a033419c271938e987b4e048729329034608f48318059187a138c86c90af218e18fc39d86d3109a03b49898f42987b08f4872932903464be401c8087001e30f40a8814d17a240641fd81bd0bba30fa80cca9d02a24d140cf901b25864064855501ba18e05cc80d5345838e0b9405b52f981da4d147a1938b1e81418e11e81a320ce417c83184e307164b0a96cc6150a4d439699490e51f52068c96c9379268e4c8c7ce824302e63efa96cd2f91f8e4b641c092e31f9e1d0c7e65315874e0e0a972c627086d439687293810346090412180f3216a42e422990b725c61d3c860501982e64062830c0f320c143969c081a321ca08f407992e4a60318fc32590d8a1cb068c9c09295007e4ca404380ed272a4c049ab9295262a05cc87253959e8e11647a15393901605342225391807e47ea9c6c05d271a417a9c7d05f00b6419c9c6d26d20c14e2e1a592c2a7130bdc08c53878c9e4df29c2c2fb0231022e83590630e9641b2016c109005a022c3b853838a8e21229c0c06b241d4de6035886aa6cf0bfc08c53598932026a9abd06b08b2419a9a9c3b907054d363ba87c2a65b129c93c532980ce49bc994886b0072068c120932d269a138c77e80f91f794d367e1933581e642e2996d329045e49bc033800902d60d14996886b0072068c99a92c3268a3eea99ad3351f854cb6033932910d649bc01c803f03464d1c120932ca68f3f0c2298fc0a65b03cc0768f3ea65349bc01c803f0046019c0d19329265a4d1c7e38fc31dfa3f0431e932b253d4d1e99681a300ce49bc01f8039001205ac1a29329266a138c961934581e603b479f82271e794cd60768f42a65b019c907532ba3a64c32942d28526194ca69079295a52a436422f90d0a64f3f1c9bb93258e9a3f3298fd30d0c2a00d442788330f794c4e332930d0c22434432390daa62318f4949524180b64902987c63f04054c3630a8664a617195c2265301a196116486352f99f8e11647e152e5a172116485e52d99f8e117c7e052c3a45e4ace9a49254a53f129c935529588b2114c86a526d8c960aa48cdd19b245d48763168436a1bb48747e184e521b94996943864b0552466a926d1c70e6948c68e2926ca3fb19348fe521d89c613847e5519b901a491410150e5a03e116480d486f8cbe1132435c6510899219e031931e889746b42254865879a466a42fc04121c9149e31f85269097190c980484780da4872422c06d24611eee03687ba8d0f1d6c34342a3882a0a8a421c41525c921060319356907f103c96c483d821e4aca40dc1cf24991fee3ab92648333060c0cc41ab830a06aa0d8c185036107ae0e781ea83cb073c0f241e9839e07a20cdc183033506760c1819c832b060c0ca41978306065a210c40d0841108e20684228853103421441af830a06ba0d6c1850359081e0e8820683ff07440ff4443881e110a101c1d1040508060e882008d5f0b643574445881e11123d7c7fb0f5d1e8e3fd87a28f2f1fec3cb47f9908e206a3cac8470f291dde3fc87768eeb21143ba480b908a202a40cc85f1031204642f88108f13217c3c447df90ca1f7a3f9c86b0fe51db6435876c902b21ac40a47f590de1fd2046c86f01191f9e43787e68007219c00145ef9096) (ReplayFast.packedGroup 6 0x108c02190ed0c4242dc93c849d275942de02190ed000a023c3fe8805216e1de498091008847022477a90d1225e03ec8c580f51f2e4ea48b5802b271e485c8bf93452326190c02b934922020aac10187bf0f8620cc40584430a964eb424e84230a4617a42bd53ad8bd2140a9d5c62124f249c424e82610e794d260448ef5275245ac015921722fe4d14047806f044643b431093010f72200c93c849d01be4a8c0e08502a60318840448ef5005607a4938830304c2217c82c934926014ea6313847f05454e0e02493828547011415153a78f7a49e42da850f09664e9640c87f6a747187c9ab52ef8c8a4bba9c7d38f20154e76185939ca71f022477a90d123df03bc89750d181123bd48688f97047e452c9c791ef273703a4805539980ea48528f7c0891dea4e648bf9217231611848b5932310ba47bc82c539988a2022477a845b23161bac284538fa32608a48808645047e452c11a90ed01123bd48688f97004a4e3c9cd918b0dd603a480593990ffa05dc82c84890bd24c8c285916b093a4e863109278a7331b4c10193472731485e3289216a73f05dc8a5539d8c3e07a29cdc0891dea434407b8f96a65b18849965399854a4e5e90d90a2a72b0bd41be538f81123bd402a8229220143468c980891dea08fc114914b220201540ba8177266a428c82c900b10ba01048bf90d110954d160448ef521a2115c022916a8a1317a428452c780da4b1a99ac08f01123bd40ba8177214641640d98041033e4d12978c1b3214548be0d9806d2539466e152919aa16742cc851521788e60d0a870c0891dea05d40b8914b065a4162868c0891dea114422d845725e142ce0b8905881130224859917f00d611e49a750b3a42e452c859863d21a142ce90b914b21664346121918ea167022401c9217229648bc89793352166003c03480652202402c92087bf0da61ecc426924d2316122c11b90ed21a211548b584c7086a02ec2a1826120b200cc40d50d1a45e44bc99a90b300d24404032900b08824902859c0890072021c99a8089245e44bc228848b090a462c8b5924d21a2213488086d300c6219c10190e12015022690b914b245e44bc7cb90b3214608dc121822b21da463c880826b005e18fc02f881b0f621b4c982900b00ca4e3c2288479011245fa9c7d217229608ac880922f225e42cc851805f0486463c31f823721da3e5c017826b10361ec436993052016019410182a5271b1ffc043524d88b21992859cf97242e452c917912f046e090c11590ed231e440430b863f26ae1ec43699241201642cc07c918aa167122c8599219889245fa90bd22f225e485c8c5921901f23e5a90cd219091e00e493790a3249a45ac991817320b1493690c823b21da00dc310822f220249349a387bf0f6649c49a481e904c24164181885ea6ab114c4335217a432123c926922f225e4e3488085e9272a4e3c8058065242e45fc03182030f821f6416b929f1f2e09ac9aa538fa45e44bc90c938f23264e3488085e9091e493402d93050f8603ac4058f97269e1604035854b22fe13ac222538f8bd24864247938ea72b123c917912f0556464c9c7c6df0a114e3611792188f1b1e343d85375888e4a4a995d27923a7474c33250d188be419c7cb930d109a49d499590d125254936926918f0c7218f48c990e722fd4936926822f22014936247864b24994d5e017826b24e14d5611d90eca69300d418481e8a167018c033922f225e021c0038023007a00e48768f9704d649c485987b0a68f017c1a59320a67b15a49c053358c2a184c8b592e32329434602e90d0a65718f427190d1a016434411090ec8b2b20b42ca53298be24832993c7b3109e1992992c8050ef207a2989c0630c964bba984c84d24ea054c2a58442a60308b48a552f9833e0722978d18b22d6189c151529f80ca4d3a942c03d010d49b69788442a4cb01ac9ba524da2fe01ac90a522f847a09048a592198ea6463a8f7c173214543962a2813ea1bf005c09f50d9807243562458086a1a300dc30b8665109e20cc3d9927924e2127413092d6a197131c28550c7a25e431615e934297a700dc3de81e90a464c2226fc63f17a5136626c859b09bd054e36990b724aa005c99e40898c96018c0e8840f0da649d485b9255088602240a98002a17b192c03182ab09c2466a85bc64b00c642ce3699355040542be16290a98cb247e2833d32b1f99417e1fd837c8faf147c38281188a7f18f4427884d106649d493584f52525108629f87d6820f0c0c09e408b8842041c0454fc78cba417a083c22f1f8e08ac083505f86ee4862210c08b045e022c115906703461084228905f090a42a407990bc850f0a1c856c67f1f9d42ae1f9840aa1530174271863d252649d4426930d0ea64312835c2f50671419e21084790116068c1139334a0cb0bf4919506384ba183282fc2270115151e2a3843aa03f1a0c7e7c09104bd3f2e1e983cf0e3d3f0e32a924c9f83071c91e81a69f7b12949354fbb8b7e1d7a7cec067257533f632b91ec86c30d840b5473b80be1cea213c7f50f31022e210848f084211440d1808b084e3f1c85990bd20be219e02d9264884f022c2108451084e407c7dd8fbd00be18fc23c8fc310823f3c2428fc10c2a4c34293884d1f961b4c93a865510ce1bf499244278842020c2288479203e33f47d48fbb1f8618fc21384851f82)))) (q (q (ReplayFast.packedGroup 6 0x1324008806d214643840b8930320b11326140808f008638dc71a935f01be428c8d590e120b2067c264811102710c8614080891dea08c410e914b220205d40bb90a320b201b41904267a31e0a0404481df04ce01bc125828100da428c0448ef502e2416497f874d2329099e0448ef5231e09c48bf845d0c7a015c14087831f2e03d441e910104ce1ec4369927524aa110c2a5815102a6428a41ec0891dea03d48978281014242bc1628225229605d485190c910891e0e04481df0502028404790c504920b14070427181420a04371883d08e2462a133d18f01123bd4014881b04ce09c430b81e901420a0406186bf1c6618fc220863f00aa4c3c99082f107ce0ad43e88782907b0a0403880a101123bd407b80fb218e3e5a371c0712175101e2948fc88643043432580891dea015414081b326a247cc2a5834521850bb63f787db06290aee30187208503402c0448ef501d23e5c15d80ef225e0a040cf804101e2462c37182ed22d600ac71b8e350bd207240e683f7080e0f14087883d027604e48ca852306060c8430e87bd264a43b2371c0891dea0bb48b58463231e11848c580a10dbe114428442eda0160bb47cb80a101123bd407780f1225e462c2f486e321951a0e3f787c704f50bb6044939b1de90aee82c80891dea4e7c82c9193231e1a0c89780891dea009c15d91012016014405080e901e23e5c8c584090bd21b8c0e690cb22d6141c30a8463093a02d493c82ed0ffa0a94369930ea19711f486544258c6a10928f7c56923d91a0e04486831de9464e0448ef5201608fc8f74bd38c422f4a871c3c521671c04180501988d6406215dc0891dea0aec897868381de402a2bdc61726ad130e31a804b087512e604992248847097c1e243758d06097a15dd00b01420aec32c80891dea38dc71a80e91f2e03c48c586e326ca428c039822523f2452c1ba837102ee0a3482c82ed050248aa199c1110a410ae630185f30e41028685980a1214612e41998f972326108c8c7863901123bd4074900b00da15ec0448ef506663e5c25c80e9201621348c98423231e130c87690e3057244ba871c6170c724c9c9ab50b3a32612e4211918f098643b430b90e28987028485184b906663e5c8c98423231e18e40448ef50986013c2bdc05500ae44048bf857b2316419c8b5871f8ad211ac437457b8cbe41a2261c0891dea0ccc7cb80f701d203d48c5900b225e0ae442684c28573028485191930846463c31c86d30f76486c1a282b926424402050c0891dea0ccc7cb80a121da05d407a9344898712e48c98423231e18e4332930d0c1e184c8b5919508fa1504212c04b26d902860448ef509720ccc7cb91930846463c31c861701ee462c212917f0cca103c0e78053004a213c42687b324ea206c221814901421dc2212c423231e185c25c80891dea0ccc7cb8025232618e4238842522d617a4281849d265512e626184b92145130e211918f01123bd4232918b08ba486225cc4510846463c0448ef508ca462c22e917f08c645ac71b8e3502e241642a185e9242615ec25c84c30ac1179e003849a8ac315842ad85b0884b022477a8e371c6a03a480580710bd2483c2f385030ac2156c25c85b08667108c8c780891dea0ccc228846508ba118c8c5917f22d6011426390d1086a17c42a1906921650cce19980891dea013c029805121464d6c80543338846463c19990ed0c2e10948bf919301123bd438f912f01de03ec293900b23164404038865f25e311c4906471f8846463c19990ed0c2e4d24212917f232618e40448ef50e3e462c07886652016213c42680710f661b4c40d81e904c20c0c42f905902ee46ac8a592ab044a4c0238fc423231e0ccc8768617269210948bf91930c724d9485192f121a245ac38f905908e217a42b4857b0a464c7a38fc041033e4c6438f852306064c943de536581123bd40b8817520b2452c0cf85e908120732978c5f120d10cce0448ef506664164978900b02ee03bc9a2d14b046244ba978c33320b210948bf8071253a46ae0448ef502e24bc2199c42522fe0ccc8058043082e075c038808f0042044471b8e35268a462c94e84c9811e4d940dd84c923550cce9c78333225d4e3e04480ef1de90cce71b8e350512067c140885f06660c8487083c52146100c0da81c6a6eb0ac49875349884a45fc0448ef5004600a4015802721da45ac82c863521a2462c9a2c0891dea03c407d900b225e067c14492bea1a311a4151442581123bd402b91930846463c31c8e3321a20114020916b20b218542125301854a4c3c88050d181123bd402b91930846463c868900b1096495c88088090f664c04077912f043a43b430b81e9071a08948a55301a016022477a930101e2462a99ac615274d4c060448ef5005200ac876916b242f18d423e82a2a1a3023c0448ef521a200a4015802721da45ac82c819f26ca4afc2638289231603ec89750d1a1a245ac980921723154c060448ef500ae464c211918f23a6185c07d90ed225e08c499a914aa42f11f42f484c70a05474e31c84e126e943468c98423231e18e430a91d3011e108c8c7861524f212749b290590846463c30a80891dea015c8c986391c6610960b884250cc9108e0448ef521a244bc07d918b0912108a85bc06d26bd108e0448ef521a244bc07d918b01ea3e5c9d4916b00564e3c90b917f268a) (q (ReplayFast.packedGroup 6 0x37468d48a7a78e06440c680e7031e064447181d90042105445348e591ca4f14673469188fe11b41d683bf053e16bc0c783b50b3e064426e841500420764165888b11c64f1c472869119cd2396135826f1afd238e47182ad05523672471c5af0b4a167c2d58d010556488a445c191031a039a23fc46d075a0efc14f85af031e0ed42cf8191031a36ec6678dbd1ae611fc13984dd082a00840ec82cb1b064f1c15884a381ce3412236c3ad077e0a7c2d7818f0b3e06440c684a31b76333c4108d7304e611fc26e84150042076430088a31b0611b40f38daf0f62192c03186d304060a9407388e501ae341223fcd7304e6063c0c888df095212ac6d98dab082a00840ec85f908fe10da410cccf1b760eb41df829f0b5e063c0c5859f0322075c914802109ba36ac25588e30146222a348ccc9197a331c154826d278d128e25183ad077e0a7c478818f03221a44136826f198e075c4108020921f19cc248482184de474466483bf075a0ed42cf82c9197a0aa48ef890e8d230eb41df829f11e2128c348859f0b5e13748e8882091bf063c0c888df11c60082473c8e70952129466a48e799ba12ac6f04821877e063c1da8191031a0b249e388a700422394451882111bd229e0c688e711c6229c410c0d71a1a12ac65e4691875a0efc14f88f10b5e063c0c5859f03221054914802111ca21e4348847f09b6237c27a80a519b91a461d683bf053e06440c784150042128c47883b51ae21a4466491d1276e208465e4d718322063c9148d7123a206440c78415004248a41da93b719fe208615493c68d2306440c78415004217e421b849d0c36079c3da88550d2115ee8e882c889470eb41df829f11e216bc0c7859f0322339c6cc84a30042075c2fc86010c0e35fc135931d1bce11b46ff93cd086e136c41087bf0f6615ec70f86df0d994f360eb8ce7075a0efc14f85af0b3e4f3446f84db08ff11fc2408248a79b062c052887888db4834237846d04914c761d683bf053e075c6bf8ce704d6062c43c85af0b3e107426e88d1814a237a410c191031a192c031882089470eb41df829f11e2366467386bf0322063420a84171bce37fc018864b00c6128c6bf826b0c4249c446887b08947128c70f823b279d23463698821a60a4c72251cd99082e37fc031864b082a379c01883bf0302062c1da84550c2a4f34401880b0f7a49e47e69293088616d4251850f0b9e1fcc41084ef01860aa4164887d015223429e6c0630c9606440c687c324824c76101931d1a3523c62d7818f0b3e06440ec8021082a13744788ce7279a35fc9e9c221279f03d465653cd831609ac9e748f18b3e16bc20a84dd082e4f2c136861b11c64f3466a8cd9006e23c4671863d08aa4f46993881a91e3167c2d7841509ba09b447193cd19aa12944788cdca79b062c13693cc91e31b7c47853cb882e10540c593cb04de4f3e47193cd814a21ea9e5c18f0316335466c8cc70c32087c110822319a23204671802b08c618f4332884f10661ef42918177027633029e4cceb19ce18441d683bf053e333c0c783b50322332416582ab278e09b466381d72452008466a841719b2018c22a8526a78f063c0c888d1119e00829e2c26d198d4f0e01e8047190233040bb821f19a14f060a681ac8ff717141ed87faa77f02a40cd53bd8d2a1a8430653bb841a19829dcc75b0d0216c29dbc1db03b20b229dac15b02c200829d9c21104914ec619b9356a75f096c16753ad882a106426a53a98d3e1a4c30653a78e221c5c306539f8bfa17c4390439d8c624e0c9b6827f8162069a13cc27f073a09e29bcc2e126f14e6e1e680a303354e5e8ac8ee108ae45b29a0c6db26814e3e22984611d754de610482cca6cb19f424d535f87c21d8a9adc50f0a5d464e2e69192a6af18cc0fd42d18b26127c29642cd85a20ecc16653498d12477a9a2c50f0fe94c7e39491a8a6371b1415a530390321eaa980c70d188d4bfe2df91dea3431b148d0876a84ef077c13b522b8a3a0462912c3d523bd4866430886f06f51f5615a87d509dd484e3b191df057718ac15d86b6a403098c18847d3856a1eb43e951ab84120b2a8cac6330c5e1d9a8c9c3e123bd463e1d182630625462e24a84b2a2ff18ac9a0516b8d461a5c306514b83da0bdc19c50c787be431a897c62d26d944061078378a1db169c26d50e18b7e1d8a865c495095943261ac87eb0f51431e2df90ae8f0320c43c08318a18b1e8c41850c383da0cea857c6a723bd428e19886bca0df20542595059a40213ba805c3ef07e229627e4c6550e693e5e93487209deb04840cc4e3787660a6a2c7c58f096538d629b85b09c6705441ac482785e21fba0cec12903391f563ea8826907b20643cf4839907221d2284c49b0b6111ee3cd87908643082416442818efa13b2138c075241d099e3c487aa80a7014c133806300c23a12133c0531d4e017c746405380a6015402b906e834b11ec9bc40a1808205040c581a50b610226050827104ce022477a8281225e03ec284428184ce0a0419080a08a13462c36f85088f07192c10144c98e421c6c17a931a84e3099c050828104e244bc190c2bd047e452c14080891dea05d49cb427184ce022477a80fb0912462a133c26704e245fa133c0891dea463c22e8267064243b20b7c1b300da05ba190c28101123bd4190912f01ea03ec7cb918b0086) (ReplayFast.packedGroup 6 0x120c696936d0a8237041a0830f10fe028c46942d7831e064497541eb8bf61aea0f3cccf077e0ed40f3864d0ca60b2c0f58c9510f60b5a0f5c191031a03a425141e7823a333c0f5803b03cd07ae0f5811d0c46186436c867b08da12242479273009a07bc35b4619823a333c30c803d03cf32540f386418c461b9424486748c3307ac08e8623009a123c33a81eb009a047466786e505af36cc1df83b50322063411782cb01ba03b468241eb823a333c1df83ad009600fc0248299192a07ac16b81e688db188c222c6d90ce90b5e24183ad0b3e1b9426288590ec61ae20f5cd2d192a0efc1da8191031a18dc32686530ca236f46c182cb1b5e01540b88d5103d6152c968834524aa1f0c405844509d6128a0f5c18f031a059a08ec3ad077e0a7c23682d71b76333c0f58dab00960124696803f192a008c30c811d03cf03dc6d9411d9b6e35cc0f387b904e6073c64a818b08fa190423f8daf081e015c22e89d3023a027c3ba447fa0d211fa320cc95031e06340b893b302ca354230cc04b1ae636ec66781e70f621b4c0248d2d007e3254005800d075a0efc14f818d0d0e18643208daf0ca6360c92a8171068a4b446a846878906333c6dd8d7304e634b41d683bf053e16bc2cf83bb09b636cc85884a90a8237041a0830f15ad190624186271ae636ec0f387b104e6186c0e78d2d075a167c1dd86191b5e190436f88590ece37041a0830f15c119062078dbb0b5e16942cf85ab0d0e36f430686790c86190230cc85d08ff05c46a841eb85ae333c6dd846d0c3212ac0f582731ae600f464a802308fe49e43fe86d3008e34b401e8c95031e06340b881771aa2369c9688167043e0d142b48d8324aa36ba23fc45108c6115c43e8db683d7167c2d7841d09ba0b5c6678dbb095611b41d683bf053e07ac01e8047192a34b423f81771b4d11fe23f8d2d065e1be456b447f9a5a10742cf85ab1b82152436341eb8b3e16bc20e84dd05ae333c6dd84ab0c3211b401183ad077e0a7c6b981eb009a229c23f83310ece2c62453cc951ae612ac30c81e70f72093c401927908a2115c43ed2151b5d11fe2558619031604f42918429100a1de40f341eb9ae6062c4ea8023007634b4090818b03d61ee4401847f08511f664e980a516010b5e16b8ce701d6474468d448d90f6384223fc12313a90c362298ca085af0eb41df829f08da0b5c3ec830d08fe47440758c82861b11fc186848d10f7062c0c68856891b00fc07c8de0861b167c2d7803f09ba00ec01e826f0956123418680f91a750c36255859f0b5e13741d683bb091642ec5808d3708aa34fc32686df10b20d04121830c90af17a40e4448d8316275401d803d075a0eec0c6812115ae4d7419c447f804616bc1d6859f0776320401f803d0076137466a88e5198e215c671847f091a239c1218cd106720e3456b448d8c9a123436f885888ff33046638cd5075a167c1dd85ab19de0d042a4847e90b3189433a48578c32206c3dc87b31006213c7de8cdd091642ec66c84550c7a1992410c0f501f633723ecc0f523a203bc65e47c18956118c93c471f8cae4bc2073cd0f01ce363237cc18b02422752186c59f0b5e13741d68767163212ac4738dc91bde34cc36f830d15bd1b1e2948b108d2306440c680e7858a039a320c6f90edd11fe294830f15b50b5e1df83b505ae4744167444986d64b4216bc44905ae06440c680eb08fe0374641447f81ea112616b83ad077e0a7c236844908fe23942cf85a50b5e16ac3438023198e320430d92710f621b4c3208cc90d1f015497746418cf2331c30d802324e21ecc42787b1039e002c00683ad07761a3c6718653045a33443488cd5081a19043b786f90c1a18943378cef06760c2c56f46418c82190c679924719b11a466688cc7039e002c00683ad077601243138cc10672183418486f911aa2b24361876e8d1f18e4332846308ba335466c80490e3e33040b88cc485af0eb41df829f08da112423f88e50d1e331c30d802324e21ed43ec888b197a0ab416b468f8b3e16bc236803f09ba0eb41df829f089211fc4728191031a1a440f387b510aa1a3c07580dd1a191a4601f8191031a35d42558acb055a037467f447f91ca360430d8ceb03ce1ee44018691007e11fa348cceb004616bc0c5859f09ba37ac25589d5085203d4658803b02463512224c46d007a1124675847f81ea32c2224c59f0b5e06440c7922909ba11b41d683bf053e011c01e8191031e48a401181f3089211fc07a8c9c88ff09bc0c584ab0c321a3c56589d515ae215c155880324f210a40948d29190e088c2318d3e889319e4023803d1902330422493c3199111260c8818d0556191402a82030f82216436380e7197a13ac2728cd902e233742248cc488db0eb41df829f0b5e063c1da859f032211b423f81d703be48a4410802109ba105c348887b04de4f2c6758cd519b233249e482cb0556338c485823b0ce6320422b890090f7167c2d784dd077e062c1da8ce71c5a4f4c1658d9905562414054887c8d230eb41df829f08fe06440c781d70042167c2d7922909ba062c46f887b1ae20eb41df829f0b3e16bc0c8818f08fe48a426e81d7004220840ef846d076a4f2c16588a688ff11b41d683bf053e063c1da859f032211fc34888e511e20b2c0ec802123be23da6b8c0a519cd23c64728191031a4f1c4538e2d055a))) (q (ReplayFast.packedGroup 6 0x33e2073d1d11a1d01460c8818d00ae015402880e69bdf062c05e4181830236ba6bbc49d099613446d9926b1b5521f615e8261052a206c6b9453f831606446f7418180ae0af40c581911bde0af40c58191030202e468d80b7093a13446d98261052a36ac9358d73100a13a63bc881a830318f404e818103160114021887d1b5635cc27480bd04c2206c3d887b924ea200c949844324f212542e784f5266913a60228dab0c7a0af42658db30a7e4c32273c64100f60af42748daf1b7a015c6bb802309cd35de6de818b032202e468d80b709a2332424886a91881139e31e809d057a06040c58045008621f46d58d7323a636cc26580bd04c2206c3d887b924ea200c27344e9857a16bc2d2859f0b5603bc07d8d7709d2488c70a8de71a35387e40d9277252513a631e82bd031613a46ff92a1017a008c022804304c235d430b93d089d318f402b809d030200ac8f5884f109a20cc93a84e7a526110c27484e7266935de15e818b1c0637dc2658d1b098e02f401180431bba09846bb91eb2442206a708d2a11bff132c2688de09bdf008c01580291b5635cc2688295017d379e00291d09ba71b4c93a90bf24a936ee30a92789b330a9436b4d818c8a4bbc10182b11a0911a62348d809b1b19ec32b86db0da1360626284389acb062c0c8828f016d34a606988209a37132c9504cf3831e06443028607004133be32a86d099cf00ec09d4cd9831a062c96d4cc58daa49c2656c037091b4e84402877924e10af615e848c898f011426392a091730efc1d6818b032202e405e8043053520362a08720857b063c0c88cd919ce0af468d8cad082a01146948d811bfe138c679880d117200844b3824119dd22e66948cf31172090470f48b99a52019c6b280691b3233cc15e8d1b1b0237fc2718459271608f46e9480d9a5232b440680831989203622882bd1a3636046ff84e300ba34a465684871c3e18f4949880d248a06340ec88b91b3203441014cf389e233646738cf3077e0eb469f4d81995a336467380451a5211bc03582d7241934a615e8d289aff063c0c881d900ee00826b8c0390171351602080be995b13c42cf85af09aa0af468d8cd919ce4a8401c80f119590af66b891d100de36646a28dbb031a35fc15e80e29aff37fc325806323a20194656845b031a38b4270919b01c535c666c8ce709e235146dd8d370322063403882d901b935166798cd919ce13c41df83ad05a634fe14d8d378b5e062c2cf8191017a02dc02284d499e7336467384f10b5e063c2cf8191008633cc66c8ce71a6e346c69f80f31b7534fe021818b032234fa69bccd919ce010c0c581911a6e36ec69fc289016d34de03280fb195934a665680f11a3533ce91484d52541336666c80f7195933660768cd91a3533be22c8e1e99d717640d84ce380e2222a66cc06523a1335616580e299a336cc70a92ef1b2133266d984e11b5d32f668b84591a1d320641084e509c6380a46fc8df190203a40768ca4990332040788cdc91bf320c65e80f71a2520862d785a50b3e16ac689922309c2343a37cc18b031a071a222c6230c9a1112320c6f90c82237c640887b1041237e37c86410316063407c80f510ae329237cc641023a019443d86f9197a03e468946f981d603cc66e4641823a333c3208d0501da237a320c0650df104760c5818d039217a408e44818c5a00fc2408640998f11bc3714cc5831e064420a803f00410476663811d23a233140798cbc998b331466349f3877e0ed44f94cc799ba047407591d11a25331607c811c95c347449114acb9b2211846c44ac99c2a11846f549f38596222a4bcc025005633524b2c3950279128e1d6859f0945241602393b09207328422a8c9c91ef23dc23184651bc123de652845f193923c624e933a91cb1c7c6ee447f8c5a11fa46acd3302e223546ab48a7a3a233fa363c6030d7511fe262934088db19ec94541e79b5636cc3168640823b079c6db846d0d8e04741df83ad0b3e229c22888e5192a118c232845d1b5636cc6d7804b0092131414c8d2d0866150423f85fb0ec61aea472c03f1b56117c46fc87b1b6523560c7818d0ad2059a453c1e71b6e11b443e8023199e16bc0c5859f114e00fc01e803b10f636ac6b98d2d1b66135c7e684a7100a1de40f48121010a285a453c6f9199d21f630a86171b56012c6b946c788da333c08e83bf075a18b4317862b05321b1c37ccc950316063407b88571b651b1e6e08d731b560eb40c5859f077616ac01d8d2d0a920d04294830f13e6028c56d446d90f611b235cc5e90b051a1e316847d0c83131421b446d83ce36dc667818f032236cc236802103ae07642fc8d731b0600bc30b863f0d0e1ae4332884f0f6607a4363927f0c811b1e2a185411a5a0c3c6e046b98bf21144232845926da32546d785410ee637043a18dc48d0f36cc6678dab0c33117c833446d9b66079c6db8ccf082a105c6d58daf1f9a20cc427863d08be4c320f3cccf0b5e063c2cf819103ce11b40108415082e36ac6d786191b66135c253845312ca123c320c0f7192918660f382d70c820472236c1e705ae047431183bf075a167c0eb8607053211b437284890d6a128e42c876288db0eb41df81d70532181c0ec81e7023a188c66785af076a167c6d9846d1b56135c25386b70db236f416589030d8a25e2236c1d71ae60eb40c583bb2646) (q (ReplayFast.packedGroup 6 0xc2c5c842d7857a37bc32082d7000a062c0c884e704c202da273c2bd05ae001402886230c86139c02786cf1a36191c03288e392f20af40c58191016e0a5447149798b5e16942cf85ab1b3a37ac70a8e0326aa488a471c6d10dca128c3d886d325de33440798d008dcb37840798d0c8da3068c0798cfe8d9f014415e818b032219046588c910c8e4bbc64e853f0f7e132c3d980bf04c20a5464784a3806e188493842d780a20af4311864309ce047432382d7007234cc29f42d7857a047432386430c46014467982d709461acc26586d089cf0efc1da82cb192a36bc6c184e70d9e047401c82d70ce91b3e6d780631b7a063403280671a0a36046a884eb05621f0c9c98a5a8c870af436c86e500a2190c08e86470da211cc01c86ce8da327cc3688daf1b6636f46c18dab1a0a018c229884a8da304749a7853e8d9f0eb41da8ca1194a32c464e84e108a608b42058c008c870af400284730c8114fe6508ca5196232746488453217911ce0c58191016e060635480b880a30af40c0805108a221ec6c686470c8108162758df680a3190402881e780e213a2028c2bd082e11cc6bf8051077e0ed41648205030211440289399082e11cc6bf81e711c60ed41df82c90302114415e8647077614fc5658ac902da0e0c32184611a1a355c6f984e506aa2cf2321c7691c3514fe15e84731a35060623981811aee19020c0c18103ce14fc07d8df68a7f190432184e90a7e079a321c1e700e214fa102c6510d9d06060288205004a009c0c08979264633020c0c2bd08e60814014802b0c8606046ba4643857a11cc285c18b0322039a102c473057a190468d82050c82079c285853f031a149e037929c8a170efc1da818d0596038c29f42058c82079c15e80510c4619ec36c850b0d661ad42658295040a0af4265864d0db219ec36882a50a4e0b1429fc0fb19ed149e15e84cb093a015c07d8d911bfe1e0c8dc93a0840b01ec07d82048a170af432084730316064405c86b1016d139e321864b1b39079e02882bd09ce079c2228dbc891b0af40c58191017202dc24e8261052a35cc310848c83cf0af429384e70a1636cc2398ae11b5e079c02b818b0322190c66480f72526333c07888090c8e02dc68288330f6636ac14a93ab1ae5149e012853f199d139e2858db3057a11cc5708daf03ce0144273864f1a5a0b5a273c64100a2120c6d5802b057a11cc5708daf03ce0efc1da818d09ce34742938d0500de33540098015057a188c1d6859f0cf61b6430692590dfa1acc35a8dc1093a098414a861d091a35ca68ec6410a163472273c50b1b660af42398ae11b5e079c2738d2d9b8a03c4682806f00da360c4208d508a17014424482bd0a16132c320450b857a0144372850a83cf114422b845b03cd2b8669680711a0a149e23982bd01d2333c0788d1b1b6511ce02882bd000a047402285271b562b8422b84611b5e11cc6d94ae18a4e2b846d780051a5b047402882bd08e634766d980f109d23412570c005023a01042938d2d057a014402b81771b4e08b46f78d831b7a27cc4258d048a4f01442938d1d045a37240bb8005023a01045704dc981de342268ec00509d20472285c5e90a15149e29382bd00a237bc00289f301de3402293c527057a01446e48d331a3a37be36c91fc9a3b07f400289f301de343c68990bd1a3934ce002811d091234ca6e4c005023a01142288d331b1b363422b84611bed36366ee845b1bc134ce37284cb0a09239631183ad07761bf4390873707220ce2293c52700a1235624e82610179229e00292148a4f001499744738ca2188c37284730ce9014603d82bd0c82014422886470a4e117423188f71bba35dc002804111a91a460eb80430041014602885278c82149c6db457b852a010c05b4527831a149c00280ef253a345a293c2bd01f6346c7064449808a060626892a080a3060402886410d22229c224857b114e105c21e8d7f008a23946f044498c82014434884170a4e35fc022804100861122293c64100a2060434888a7057a063c0c88d8d245234cc0d18e151b66364430b85269b1b47446d580ef1a1934ce31690d0914f0af46ff800525411a460c080510c820af4348800500e2346c69946918d22060402888a70af736342bd91d119ed15ee15e83bf076a15ea6c6c2bd077e0ed46d9857b8af63632453c6910c2a0604320807b114e36cc6bb8043049135de68d82bc914f47440778d01114e149e02a85268d23060402884170c8235fc021869100ee01ec1df818b076a06348e882cf1f8a093c1c981c68d2301dc348871f1a6736cc67bc0ef1a252b8669680ef19ed229e2d785a50b3e16ac5704449831a35d469986171bd618e4332884f0f66499c0b88dc90892355a43ec12703d113a60c6929c8303060400280fb09cf03c490441818302190427382bd0316064407d80b710fa47646bb44e7a54219020c0c051082e190403d82bd004600ac01480271afe06042358646830335d4699862f052a07ec196824c80a31904273818100a2008c01580fb1c220af2028c07b057a062c0c8805101f602e468d80b7114e098414a880509d20812453c49d1b7637fa073c295016d014615e80050082039c6f7849d00a220cc6dd80fb1bfd039e0218041000a098402887b3103603bc453405180a2063c0c6880901de039c31e84430a9647440b38cf702e2) (ReplayFast.packedGroup 6 0x2f9c06a8b409a0b19cc37b4d0183da092267fc2f9078933e606881b099ef28e42668c5499730f5c65c4cf399e62d9c0698a5e99e7034406a8ab299df011421d4ce3802e05aa66ac6d503d13346381860c999f10ac26a4cc98a2e1522660c09504bd32f606985d7036132e614d831b86360f12658c137034d32b627a918a9943029c0804c9987ba02d414f4c9583be091a648c3fb0789323e2e981ae9917169c26a4c8784aa46725e9cb5917a5320e17a905e990307b412741f987ae0b740fc825505352f4e17086ee96b31b24365860c8a7f0fd429f45898c7e0ca2168c58905a12b861e4918e959711648e94ac98c7a49321cec63107391a4616e869085af187c16b4a9989e2320252dc5d3278127ce1e58ef4931f0f5c861497980da4d424b3c05526e9256e017932c86c3044c1b04903808a4bda47bc05b260902360c4808c91e30f3442548e5806e4e823c1c0630f05101e01a840691c715ac7e3483f809240620b6c41702d91316030883e891b18bc2624325864a1232220c631088123561ea92fe914f17349af486f80ee21ba433c04b249d212e2dc93be8dcb083c03282488da3082495e439d8866172c1ce46cf8b6e4e6a266c5b909991a76348860d0eb20be48d24691841a1b2c8e64643a4ba06ba2bdc1b104ce040a2a3c5d3029a06ba29fc2e3236a102a285c3eb23810c861fc832089d328240528bfe89cf01bc95444df8d621d92266c0a50335131e0f682e7049d1316021829503f50d7625e84cd0b610d6e1ae839f06b5123608790b288e70154987444590661ecc5e944418092151a1dac06724590c2e0c781910d210b5e18781e883cf08c419e40e78882080a050c4c50d6501463108cac805b0144016806b08f20b5a028c02d082e014415e818b0c820284228847108ee11ac6528ca9193a18540738d7f004601040218c87191e131c65a862b03ce213c8f58665196218ec33d928b0dfa32e20f3c8330f6649ac46a84a281cf11ac64e8477195232542288c910c7e137c9868c83109a01c436980e70cae338c8f682a50ad2080c02f8c8a81cf01c44f940a18142014432082bd0c8e00b40738ca910f623da073c6410c46194445384730ce902860288641005a0af40508ca903ce229c641887b194a325420b83bf076a35fc64882c90552111465884e516b1028602882bd0c82191c64e802d0cc6028430a800509d2213c8f58665196218ec9858567197102863208417057a35fc273402d90f600b402880e706160af432086471206327430a8ca10c7a0284652924d109e213493a848d09d31ecc41986150046010402187bd190e21f4647448d80a2190415e848d009e4a4c2718c8300de139e2858248891b123427184e9190500b6073802d05ad12360c7819112ce25a4010402d90f60c2c0738065091a00b46fb80f31a1d00b6073830b10f612341da8069077e019416485a50b5e019c15e859f0b5600b46898d0119f2116485e88412446348c33d84898caa1b5a016c0e7061621ec246806900ce013c24482bd03160644016864101e6191c05b80b90a163784130849d03461854656402d881e0af422a84591bc236446ae862d24fe191c0e892410a8633743df802d1a7512361da8069077e0194164818d1b5e36cc682845909c62d640688a98861721ec0508dfb00a232a46db80e71c1a0b5c032848d01e632f216bd34f0239039e050845105ae0c2c242848b0912039c6db8dfb1c1a12348e880f31a2d123603480651b2a219c68b4489800a00e408e40e7891a0af40c5819101ce1222246c48908a20af41df818b0b4a0ed42d58191016e02e4130849d0d3a1234273804f00d2019403388e3059233bc2b8808b0c2e32b46ee8de11b12219c68644e78316064405c849d016e09842738615195a474436844e7a3a21b92246cd731b5600dc246444980c6212a185c0a100a20af43208ca119520c2c2248490861718f4028864108a211f41858c9c898f101c18793248617185415e84cb0316346c05e804304c2323c99384a285af11440508051057a0b5c1858641192a32846548c9100c6139c26386db193a4b6465844e78616028432082bd09220114239430b86161226041811c86170c2c15e42d7857a0b5c034811d061700e423942d788a2028402882bd031619046508ca90c7a0b5c26384cb08e6327405e8043261a0984647884f0f66128a16bcca9194218f40ec8451057a063c0c581910922329420a862d008a1344010843b017e013c037854304c20a546418c87191e138c0198e1e81430b5c339805105ae123c2418c9d194232542448451057a188c1858c910a7e19ec32680a10472323c01b84e70f621ff425188f12741139e32580630da64a5c10140a18c9a0af433d8051091e120c64e864108a2062c0c884e70af60282273c6410c4609140eb8295008607ec35a84e7274d0c2e02882d7091e120c64e8489194a32843208451057a188c0c5819103b2194c111822d19320c2c05086fd0c8632c4270898f0c1a1b3c38d88e50d321a6c6a246cf8aea15147e38c8702e6322a321c6fd0cf64a2c273c3ad076a102c4ad40a19932323c01b8621078616bc0c783ad0b4a0eec2d5833b196a4e743dc88030f7a101c29180a1190d0c2e116848f00a232e43a48c9885af01441d683b50776190c16b865304462164117822d067632d46478c990816))))) (q (q (q (ReplayFast.packedGroup 6 0x46d4395838b0f521e4c3f5877b02fa0d6c3aa807b03fa198c201824c9e973d2c63f531d8f5a0e927a5c0c7037e2b147a580c707b24c74175840b07ca2dd41298cf90f561f440668c6ea34317548d053b185aa2dd29d5c8750ed54e2e123824f00d247e298ecb75249a0b54598531b8f4a4a9e1f88cbc9bef099c07e40c7839a031c52182eb1bee0f6c708c40b07ee0722679c2d515f5031e0e6924d1c224a9c6fb83db018e1fec3b087630d1217246798b2ea54f2dcc708cdf707b6031c3fd87611c061a2470892a719e70f3405182d504a633cc6cecd9d04f54a9e70880c71bee0f6c3b185b30ec21a24701924d07de4a9c3d38b2523154a9e9268b15014a2054927ccad163d38460638df707b61d8c2d987610d12380c3fd924d159e2d8c0518cf30f3e20646568b669bef29140e68b75079e060c063924d16624dd41e682d504a638441778df7249e2196598825310c937de1e687990f8e06546fb82749c230f3419d833d03be046c70850bf8ca647e2708d38b032937de08d8df699ef011495f4c638bbe06f2592c3f7069121961f387ee868f493457d40c7818e0732066c3ef01aa4c6a063ccf7068e031c5928a42818f33dc1a383f70e320f3c385924d06064a9c06380cd0692384405183cd04a60b543cf879d0f121f2c416810101fa09ec13a80290102186c0f487b91006219463a81798b6e05e2432c4a511c905e60918532819b0d2459740c7879e493418180c3019a0354063886505aa094c63680a3079a0fdc7018cf30f3e1e743e58793105a09ec13a86890c36477c2cb85b3037a051463181cf024605e4297807f0826144c85f52a799ee0d1c1fb83cf24f70d245b9524f85ea2fea8fbc79d0f2605e267bccf718fd42fe93d81e89e9749345984cf785d633da6e2c5df02c606f267bc1c907ee47da592c3f7079e0d22432c0d5163d127e27a8864868f127c5928719079e49341f783471586290c67c87a70f3638421a3ce03068e0d26175840a868f0fbc12982d5068e271c6e28a2919f2029c3d587890fa2040407e82b309f201ec0fe82eb049a19cc50e434787e602f41f7825305aa060c1e680a30a4a0d2467987990f9e0acc9278a81068e1fba679c3cd0d9e33da1a4c18307de034454090bf0e561e643f782eb068e0d247a58f63254e3cba592c49f0e322db44f386cf0f321e9452f83f119e514962018f54893f4934597924d13ba0f3c70180bd249a0f3c7018b15014a1c6459285b7159e294c1f680d103061c442ec8cf90f4e1eac3d487ad0f361e243f58875099a4c941cd811b05d6102c1d883f306722bac261872b0ed64c7415581011eae127c292531d95d61cac05283570ea64eac98e84e704463e5298ec0a5263a3d4c3398b08a7573c3c77f93a18cba1cda9c9c2d5165d4e2e6ce8274a6ff18ac31286eca6eb2cc40518a44a6bb03dc730524f8f4a33e26d5c0ab051e36ac010524da49a30bc9278ef526b94d7e27a80d502014d7692681cca6ab143c321c5d30c854d4612a82d9053511ee23d817e8fe716dc3f95341a32607323f9c1230331149629287f2a49b0f5c1728395081607b41ca82e507ae0ec41d983f724994cee71b840a9afb1d5c1eb85cd114e464c198831f1afa069a99ac12326b54cbe1fa82db08154cb62ff86050d994c9e006801f02754c960528196a5e34bc43d4531d814a107c7a7530f8e5e054474a4bf38e522fca982c4551da94bfe1ca840aa5f30bd41bc52f78f520204978c79302f906060c08298a5d7397c78080f71fb5392672f8e4901da3aca96dc6690c194b660a5838b25533f5c4239072a38307b41eb803b00724702950c5210b614a5e862935aa4ef1b1463652738ac64d6a935c1b30135499e033816aa49f30c41ca924ea4bb085c165524f98620f5c172840b07ee07b461882e507ae102c1d883b3249b0ce497c91aea15301a4854524780760cfa916c21106f544060af9100a4131f9c3c741f98d4607e28fec0af053147660a58358a3a701ec04082490ce631328e0d1af07720ce2658c5c7196146d62ec9262820713dc08151b182a21cbc1ad51a581a6175c2bd519b87720d028c7c6690491462e5298cf9159d434637986730a05430e1ed8e02a17f294c3678ab8a0cf1c9c35f876aa0c71a2413d505f85ce07b480cc6a905393f1e27a8c6c9deb1a9c8c94e2da666133270fd1ad24b1386e0f983389c232cbc3678c749c071a943b24dff8d520a6a6fbc1df067d37ce0ee8d369bd712ac8994ddd87620ce26e4c6a9254509663ad8259078933ce6798cea99f3176467c4d779aee2dca68ec0b51a3937164e380d113cd36f68d887aa8ab336f421f85930ab1370622e91409b7b13dc21f84ec9b6f0e8c15783569b670fb40d84d5181b635426d7c13304fd36ae1238069049d369e03780e09b3b1f2c3cf4d9593ce13345b14d91a556001439e4d898e360cf26c1c12d026600826c0c5d724c535fe21584d89aef03445614d7582a205ea6b9c04126fd357612883c49a1f0ee41d583bf1a1d355e1dc83ab0675354606c80209a8b0be438449ab935226ac3064d3b89ba11f426d4d3785ee00822f3c5e70b6134ce1eb91a5237a0be430647d3a43e0fb43e94d239a461e62696c0c301f9348e3d281b09a3b172c0d34d1b8416036c1664d17892e126412f4d138b3e16bc69b84da9a1f46f483183c49a1b) (ReplayFast.packedGroup 6 0x31c9eb93bf05a63d7c2058bbb18ba2fe41c2884b05e21e7409087df062a1c2c38687630b8a31d29dfc865054e4f5c05e80a305be4efa9ebc3f507aa028c1e680c70b921d8c38593d705a63d7c2058bbb17f20e141f593dd02422b849f4d1d503294f5e0638bbb01460f349e883d50b921d8c38587650d12028c1e6879f0f3a1f2c3ef827b07460b7c1fa840b070a4f5a9a4c3d50ec50a9e15381c89ebf0fcc6e2c393081533360948b258e1a0c52341c6510c19127e00280e0854f0a9c0e6430587f63712157c0d5093d0a9e43283d507ee06343ab80c7060a277456e8acf03060f2c1f78b2f05d6380c2058375162a02f41c28393099a2bac3cc82f10e561f9c3f7835704a20abc15383c51ebe3d8c38291c2860b21941ea83f7018e0c147019101017a2c944fa89e705d60f2416a825307de102c6668393140624ac1788f630d061a2491287610b8a2db637e939f0e6d2c9643283d5060a380c05e80c7079a2c941c293e926922cd46ca83930f3a04845a087df05e20c54385870d0ec617145b65349879a44041ea80c705aa094c9f593ef1746048c4258bb126921e7a9f7c0c707aa440416a825327db04849f5c3cd032a3c5c3cf813d26931f2c2e2934904f54fa62048b24a7cf17143904b2590ca0f5459283048fe31f7c3f8430594860c145b993e50146031c5dd8253079a4f729f2c3ef07d62d029eec18317f2048417893e0860b21941ea83f70726102c18283ef16e50c1616980c717760e4c5b980a3079a060c063825327a20f543cc879f0fde1f2c182827b04ea1a241838765244a02f42e2813d1e314dd61838274a69b018c9a68782a0cf0fc42ec82df07ea08241c993750f5a21d420583a907560dec83382caa6eb0e4c16f83f10bb233ac0d780c3028a33ce6798320a403034c52d4cf387721b42432c86503913256679879c90d30104434486590ca073204ac2c1012921969ba8a45192a2fec4328c7e9a5b1f7c900486585d6031c5de838905e20f2c0c18b3107ee04840ca87990f3e1e743f387890fbe0c440ef886516ea1cac1f583570fde07f412882630592474c6964865818e2ef41788864992b031c522937518fe0bac1c98bbd27ba3254090838d279d4f8e18882630fdd4f863d08194a7bf00f49ab53dd87ee4f72182c3a3060a09d29eec2df08160ea41d586d103660c829edc07b01fd4f6613183a4a7af048418a437186e20b229eac0e301ca31b43628fe6a7a718a414e53d1824206526bfc4fd1afd4f3e7aa885f20454f361e585b7025206629e5c5f10e394f261719204a78f189438e524d84a21fba8edd1d506292fce00c800b01711c5e0218041067108663958bf283cf3da475e80e91fc504ce0f38340818f4934063821923b64f1c0e58c2f114e1c5c38883db2326380c4aa82e103160f6c3ab83fd237a17349d48b59041a19a409982cd034e4b5c39e81f304914f1e0e691db872a476a9e2d29d00e2019424853c3800a04ea8edc0c707ea08641ed91daa7830b24167932d25154efe2838f5b1f8f3f1c62e53b7801e001405d53b187ea476a9c9c01b001a02da981c5d907e206ba675c3f119d54b6622888e48433086496c80c705c230ba975c25b015a4d6296cc21905be031a8cfc62b0d75086661883950431462e16582cd04b6467a10cd18b186104ce96c8133025a35449d782cd0432008296cc1db03b20b2a95ed10b216a09cc7aa4527859e149c16552b580ca4a72954c62f0d6949ee10682cca44f1cbc3b551c9857e4af20afc15f02b200828c5c0c7079e4812886d10d1ee21d447ca510d8e8a1d0c7b54cff8eb233fa724c04100860cfa495c72b140521462e19226888b117c9868445109d0dd688089dd014a2c5204ac09506e90d1e72492eb01d203c47ad40c7a21a0d1c12980c710a20f6c9268c2f1c060d244954347818e0d1a886cb51018f0e54063510181464ad26d7c5cb07b236ba428c851220206fc6185101818e0e540e5485190a2031a856c6fd23921c6a719c72d1c65386e1ec81331c353d2e3d48cf38f2605ea650c70b02364d6a64ad3b1166132469818cac987f0ce4319833c918713d427c8c3e818f031c4614277836e112a063c277185e09dc92680c706922d4457d825307b2380c495cc130faa3072461c27718611f561f780d50d8a175427a84950fa914961fd910086b70bd4648434999e62d42159c4f5194109de06381bf06922b0c926927b06924e4c7a580c7114e1c4438591930c561a242e687fb0eae0f640df818b165e0d6c8de827705ea1324856867f04be069c007801b0c1a084497c837b0e664aea13bc3ef04a6034467c8bf90f4e1eac3d487c90fa21e4c3f5877b056607f41c5814b04a61cac3aa835902fa198c1cd807b04ee092a1adc0d107e62fe420192d88693031c1ec81bf24f63d2c453871123261fec3ab818b249a380c1ad834905aa464c1f9892b1186231c5558a810e564ea4053838b0a4a364420191111fae470c886911105621974877492b87e6094c16a83ef2326034467c87a70f561f243e882b303fa100c06882d50d124b64497892b17be4ea40538669192a09e21adc3ef0c56294c8c587ab0f521eb43e887eb10ea0d6c1f984c90816094416980cd163d0d6e2ec80d115d6052c395838b0ed60d6c15582eb255149ee7a580c7114e1c2c1ec81bf14be49ec1f98b410296)) (q (ReplayFast.packedGroup 6 0x6761e585b7033934761ee8d1c9a1b0fac6864cf987de33e2495c12112554fbe022873ca7db146c2d853eba76e4d3a93ec65b24f94f963988570a7c720942a853df807a49ba082c4f90209141e2f88506a7bb46d439591d98f521fac8ec53d584a60f243b6538b8d5232628ecc2f1070e4762979c48b26e135de03d817c98ff1b144324c2f8be218bc9c54b2f8bfa4bca0a1cc7f185e050c0e54ac3920a092a0a1c14307c22cbc1728f5f018e2eec1c68ac2965f0f846bb8b2f07ea0b7c20583851587031c5dd8ac317f246d417883f121931cac0a590c8965f2cbc6bbc3e107263d7c16f80c716e635dc5dd838d27a94c761c38314a1bf001c86f4b2f818e2eec5fc82f1018e2cbc5b98d7717762b0c1e4825307de33ac0c2931c985f050c0df8c2ea7af471441b4e2d9c5a32f29e0c3df07894d3608a85b0a5b707c414e52a58c621c8293bc66f25b5489e14c867b0c5e1aca80ec3cb203a4f328edc019002603728eac0970935474e00b801101c1434624b85b0a09b0e1c1ac4fc78e1a4d6a63bc70d18ed209e1f388269f4f0f2c0c187f09b6f47544f947a185e21e826cac2fd06f531b616c820907f2473262ac51f0e1121c61f58d0d0e5e0544438414382860732521c017001202e2153c0170171050e0e4814307a20a9c1fa8255018e063462a8a450eae0f146368a4298ab0a9c0a183d1031a0fd412a80c71b6e1d5c1e28c6d1776031c0a182a71b6e0f440c683f504aa1d5c1e28c6d21a20f2c62a84cd18b931560638143054e36dc8688c5498db0f443538fa698ab1e743ef82d907a20fd46ca838d031a09543ab83c505de3e9c344869b0d5a3f1c35381df053231546364fc7879604841884c558f3a1f7c3cf8819071a0f2c177809d1f8e1d8c2d985c5195a04845928c549f8f1c0485993c100124a8a7d3d3510ec2477c0f8870127cd36de0638bbd1b6e0f446ca838d1f4e1e743ef879f10320f2c16c8255024231bc5fd82f10622077c9a882990d1202749ba8c5e9f4f0f2c2668c5e9b6f031c5de83d105b236dc7d3809d23761aa463f4fa787964f426dbc3d10f3a1f7c63f86a926a2077c6ca838d0796048418882f117f536561e882d91ebd35761c383109a1b174491342a7854e0722495c1271471137e1ef84de854f0a9c0e6487383ae076412345078be61b5a153c143054e141c47580c717020e2c4fa82e507a2137c5d185b9014a2eec35392250ec216642e28bb1273e048c99c81970f3a15f42c187930ce605ec0a285970dee11c42b8450782860f441538d5d27ca141c4f3892b1466035436285d50ed621cc3be886509be28a2432c49509ea13ba283c14305ca35741fb82a7031a474c1e8838d0796141c5a08d9505e204843ce8b730fbe1a9c18a870b0ec1141e1e5838d0eae0f4406385070d4e48943b085b30b8a1c2c09e939f024227cc3ce87df062a0c6417782f103be09641e28be71a1a4a9436b82570d8a127c7d3450787964f9406380e51f8e141c6db812117f241341788c5d10ca02947c551d3828643461e884dea03b04a48ed40b383de02cc14e4db7a4ee2dca153c0c7054e2ef26aec14311d70b94474c3d11ebd21960c1809d0082065409c8799021e35743f742a7948a050c17283d11ebe0fdc205838518fe0f2c9f28b7517f6048417882a70f321f6c26681950622317c04e81df20310a9e3f3886d05e204841e581830e561fbc1ab8db703fa1dac2c289f30f3a1e4c3ef831103be474c0bf4143828607320a3c6a50ebd050e063814315ba2194153901d15d60f541c389dd05e20b7c1fa83cb11d623a439590d1163e17545978e0306ea2c549e8849509ea051a868c0c715ba2bac1c389dd02420bc41e58b2f1c060dd405e93d123aa4f5a80ec2df07aa3d7a63ac40f269922563df81fe9097006400580b6874313f46824313848e4f7c1264143839a0a9c1fa886507aa031c0a18899112a27d416f8f5f0792102c501838505e2290c701892b06ea02f45148a330baa13d424a83a10d121a4c34f884b18ea0c54189812703be28e42e287630e1e12dc5ac8669041a1bd4124850308ea15d439c866098eb1c2c38687630b8a28e2425c3eb0fb61f8443687e710321dac1ab84b30d7e07f42c5924d05950e8649589f507aa48943b085c514724e7c09e812726723ca20a3c3eb0f321e7c43687e70f121dac1ab83590d7e07f402f8147059a0b2c97780c304a21efc07f808d00fe1dc20a1c1c901460f3443283d5054e031c63a82e31c060e8480e8ba31ebe212c2dc8b810f321e7c39583eb10da20645d585d5195a1dac34486bf21a2050a80ec3d527920e1470182e301460f349e8879f0f3a20643ef8f5f27c6048405183cd203a0fac9ee53e385c60f547af83cd0146380c9e8879d0fbe1e7c40c879927920e1409080a3079a060c80e93dd05e24f8a9eecbdf17ce4dd62dc8caca03b1a2413687610e160c621d0c86507aa31d470180bd054e4f2417180a3079a0fd406383a117463d7c42585b917021e643cf872b07d621b43c488191ec61ce42ef8bab0baa32b4159876b0d12030c2758761037a40747ac43a187aa0b8c05183cd018e4f449ba83a127d94dd61ea93c9070a0b8c05183cd018e1e743ef9375074604849ebc3151e2e1c2c09e93bf8b8a1d8a9bac79f0f961e641e6818327d64dd43f74c75879a0a9c1fa886507aa) (q (ReplayFast.packedGroup 6 0xd144234b3b87821d641db82a50596080432a83450ad61cfa000c221046e11d40008233217a1ceca42884f10660f041db8b3b05961954a458d8b1b761954a458d8b1b1e017468180670eb61d640eb81b3253a037c3668ccb00362d64255862f1b352cee6c7805d2436340a23ac221046608dc85e873b0da611d459d8d071b1e01746814d07a482018c6884b3b877a0edc59d447588ea331e1de83b7044208dc59dc37b0f7511d659d8221046608dc85e873b0da600f423a92411a4a0d3468544759a0603cc6c9847524dd2cee1de83b7044208dc1bd8001046642f439d86d30eb60f0466382c91676341c92082ab1b0a347a683c75b1a060ab46c28d9e9677080459d8d0308ea03cc6c94cc7882e0ef41db8221046e0dec11990bd0e76521442788330da61d6c1e0875903ae341c10088470596195c3718cc70c1a11d46c5862f1b263ef46cd4d858cae1b5a683c2a5077a0edc110823706f6211a39dc6d31b0a36a439d8d531a0e371c1a692551b6236fe23c933c9a0f1b4c6d4873b1aa61b4c3b9856b1b621e0c92a82a5068a4bd46df844902a6341a85ec237046608ec3ab87fd217a36e46d487511b8618cc3a58dc725c636b48f286150a461ef42a280351a5d42f642682370466088411d803d076e0ef4a428dd11b2e521c6fe8063217a1c9c420834d25320dec6b192c30f86202c948854b02d206cc68c84e31c1e122c93750bd847608841198237109a52146cb94871bfa192c03181d71c56523c10187c310164a442a590bd0caa524ca4b50bd9b2e37441e083b7077a0b2c7128449217a346470780e303660de46b1834b09162ceaa4bc75b0eb20edc1de873f0c1a0de41e083af076e102c47f949590560b22a49c23b044208cc11b884d290a365ca438dfd0c96018ca4782030f86202c948854b1c561d64a48c5f10e69523e11d8e2b0442365c3ad82a505561224712548b8eb61d640eb84150c6a1832a43c23b290e1dcc7155487847608841198237082e37443ad8759076e0ef40eb872706f6521c30686330e8a389aa43cd97069a0f041db8657059638941558479167552163ad85ad0786168c2ce81d7290a105ca45863524fa521aa45d48b1b0e372c31f930ca917105c3ad85ad0eb20f0c2d1859d03ae522c93e860d0cae523c3a58df4a91f47ac3a58e3aa91718bc31983290c7e1d446d0432986521d447185485807a5214a45948d0ea64c346e5548d8c7a18fc6c7548b8eb61d640eb84150c6a183432a9487a90e376c97194898e863762a43c75125c61d2c71e548587820edc16594851b9a38148f587511bbe4b8c7035485a90a1d4c6eb54858c7a47ac332860f0c2652143a98dcaa90b521403190bd05564bbc3e1880b2522152c24292e3086e2d7470c84ff0b0112066ea84811b9d52169718da0a90749d436992411b3e495c6c754819bfa379422b8caaa8ff18543098df0a8fb192c47b947b8daa128a938c26d24e151e6007849aa8ef193432c824881cf18fc07354758bb20fbc90f86c50f5a4eaa1b8c3b906e132560918c950fe5218e3108862a523192c9484861874e0ea4430886f06f151ce1e794470815218e4318428a78700449e1533b87a24ceaa38c3d50ec151be2e081a6a8db27cc9998546a8d70f5470154698ca21c92992c5b926490b5e01982d698ab0bfc62a5467877e00b434483ad053d519601481a2a42716fc909415380da054a90cc075243137ce1ec8d831be60d02a31c3eb167151862b4944ea877105c0ec943aa8bf005c09d545d8cb64df2a2dc3cd033551661d3837ca8af0f3457f54438c4e510aa2ad1151d66115c88d545380e64aea6d9c0d11b6551461a380ef01d603cc7284e3f81f603e471f544f80ea1132a26c00f000a02daa25c65f0c1933be2688ceea8930f340cc544787620e9c19d5445802e002405d544183ae5102658c5cd0ecd1c4e1ec8cb08263146409842f985f21c4a1adc18d06b5510e022936ca883076c14d543f8c5e1aeaa1ec689005950ee32f93bc9f1309b41358f88a87319a48fc52ed8c564bb435d54378c4e4db2a1ac1f300920cfaa19c3f307ea3f12a18c72b140150be7258ead01f23af2950ce511dc612ac76542f785ee4a82363c5f50d8d50b634f86a508754a861de82f9254150ae1ec8df3067a0cec0eb8d82a853075c0ec824aa847075ca115427814a26da098c2f7026107ae2f881eaa84b00fc21b47138e2648ca71ac007000a037229ec53d1c6937ae6f59142a847076412248e791ce0af2a10c62d086533be3168cee937f0ec41d38340864f029c05189be86370c9c18d541f8c621c6aa0ec3b907560d02a0dc5fd0a415066036806f25f1505e05289d0a82b0b545a7541387b2062c69bd1bd1a6e0f12a08c5fd0be21c6aa07c33d0dfa362661f8d8899c7003c671540d8c1217dc390517f914e45fc8c9540b8b8a12dc3b1540982f61e3c3c887e70f360d641cd87f2a80f05347a58546a03b1c3480e54058f321f6c1e5812113e60c542d9870b0ec50d7e1e2835f059150060c59400a80705349784dc587a63712a00c5cd1c3d47661f491d8a39f188c8e753ff8c661c7263bcc7717794ff61c9839506014fee31781faa7f3400c7f1834d1fa547f60f791fca7ef0dbc1cb53f580724a8a24fc007093d4fce003800501bd4fc600b801101b933468d68cd10b6131fe2ea80d518fd) (ReplayFast.packedGroup 6 0x1a0a1a7cd870402000464d834b1bb619241de83b706f6105c231834f0cae375c9868055076b2134369820312ce0a94665434f8eb61d640eb860d03ea1f021a5c7590ade196c39a420180021d641db83bd06f2080411a834b1936361c6e88d550c7e0d3c6ed8925124e372c9868929076a3732494c63f00aa24a2493c001193608d46e889250c7e01543ad85ad0786168c2ce81d7082a18d493e8dcd124e24a66e9884c924f000464d82351ba224943ac87571252376449381ed27fd24a631f901a924f219c1d78757077a24142a0940e924b118c22e8dcb1b9a196ca45434f80020d2c64d8d55040208d46e8834f0e86376448281711a611f063ac87570e864ffc6ec434f840208d41a58dd11b0e355496e87bf1066000464d828b05123754669834f1b961f0447bc451084a1504a4447c18c22361c6aa92dd0da6213439dc63f0cc90d3e01286110f810d2e100823506960d3c39d84809013150438d473b8e960d2a1a7c23500021d2c655434b840208d41de83b706f200043ac834b069e32ec1dac65b07690d3e39d865b069d1cee20b875b0eb2075c306863309020ed4245c7511c7912060ba8d62876b159c39f434b877a0edc1bc800106961d641da873719750ed60ba87590e6e35ba1a5c0010696324c0ba8d4e869700041a5865519760d3e0ba8d6e869700040298201046a0ef41db83790cc20d3c1a58c8d1ac61ce46ad845d0be218dc3ac87570a96110c40488330ea235b438d85410a46356430a933e869f18dc11a800126421f0c40587390a960d3c000844308a20ed422e8d63290205cc21285431a810ed622880011956323422a8173193e32242a18424869f356c0ba8ca284030ef41db837900020f042d187570b52093410083b50cd2193432882cb0ae20d3c6ed8da31b8e35bc71d834b05562d121a7c3b7077a0de4240834f07820edc1658db11b1e38141a682ab11ed0d3e1e083b705961cec6a7834f09151cee1a6873b1ad223dc1558d5291ef1ca459f473b869a122e2a68bf489030f041db82cb077a0de46d48d871aaa37346eb83550a9a23da1dac1d7077a0edc1bc8001049a18a4100875b0eb2522c306824d0b4616a420b8571077a0edc1bc8481076a122c39d88419976382c22b8df48e771cec1a683551aa9122e6498d8f08ae362a240c417077a0edc1bc83af08a219cc240840b0916353c6d1834f1249122e2d185a9082e15c4245834d0e771ca4494448b9ade0d2c49844819b0e35546e688411bb50ed62d185a9082e15c41de83b706f2249c4b7872f1bb6368c1a58d6e84031d643278736800308841198237000208041da848b08a200f41d783bd0ee62dfc31a842525c6150c19e81fb0902373459c8d5a89031dcc5bf854325c611441e083af08b2331c2408dcf0d121cea663c7511a8e05cc6b64b7f877a0edc1bc8b7f08aa35646e587590eae1d4439b8df10be21c6c0b985451a692dfe1de83b706f21d643ab8dcd1ab605cc69c87510e6e381c2f885450e35122e1da82010002114411b822109162dfc6638cfb0e96373267dc4550e96372a663ce0b08aa37d25bfc5a30b5215c401e83af077a18d4212843725c6150c19e81fb1a3a2dfc6ed8d6f02e6352a5bfc3af077a0cf41db83790e96361c6aa8dcd1a620d542a68b7f0242280259cc1731a7123de1558b3e8e770a8c14f42018002080411d82211b2e08dc6e88d6306960edc1e08233007a000422883bd06f2201c1648db91a320aa41d7840b1671122e000806b08a24a1223ac75b1b090ed6000820188a24f7a000c23b000208041da8dfc8403000411d90bd0da608dc6e882211b2e08cc6dc82011ac649d4031864b0f06495494892ef11ee0a941a2848b0a964bd471243b5800208ec85e86d3046e37441108d97046636e41008d630eb20ed468c82a900b623dc0ff92990c6e0d146928e2a876b08ec1108233046e00046dc90bd0da637446cb82011ac6494466342018eb6017c9a3834b25de18dc0ff8d991c49000685e92750da608dc1198221076e0ef439d800106f20ed4920863f08ea355467d8d031ade0d3492a82011ab60aac23c86e31ad1340e3b98d5b00c61e0c94892ef054a152c97a8d6888eb18fc3ad805f268e4b7410192ef1bae376c1528488876b08841de83b7046e00041bc8233217a1cec93a803d0eb2353c1da948d1b1e018426284432526368c2a5873f0caa520c6cf8d0309c2019486a8d92876b00f40358479010d00061108233046e42f439d9485109e20cc00086370c7e11d4a464001844208cc11b90bd0e761b4c3ac8001076a49041019321054a0d142458d070cb634962b7873e9a0f49d436992ef26420d1410182a5248216b43ac85a30b3a16a4683873f0caa211c9114d078a96110c4238d1089170d1411b848b1997211c685448ba17a1b4c94c88471a490ed60008221046608dc85e873b24ea0edc1de8dbf1b1e110c2a5848b19960dec1da4ccb8eb60f041db8655292a1b5a245d4831056340a1dac221076a34ac11b8233217a1ceca42884f106600f467193df090a122c6c58d93006a3f347de8dbb1996366c24e829501752cee2b4827088eb0ef41db8221046e1dcc1bd84170eb61d640eb948b0c1a362c3198da1080e34ac2b483b4800311d43b98475044208cc11b90bd0e761b4c3ad800100c6341c59d92c30556122470252c38402)))) (q (q (ReplayFast.packedGroup 6 0x5dc0ba8d2711c61d2c6a5447f8a1e14bc24a85cf0b2911ce3ac875727fd11a63ac865d06ee1cfa100c75902a7197439a40a182a6080405088410e9a36821a6c75b0dad0286000815301420804420874d196d02860a9884104020284369884d069a1174493820102a608c4391890b02a6080405087c30da621341a6845d0e46202c948854b01ea16241008153046211a4a45843d0402054c11c839103da215c39c86130e861984564808908fe3872234c2a308d22b243098cf1091a38c2234ce13091a337a1e1c61508c64cfa1a6c0a10da62134100863f02a608e411881d7108211a420a804b0c6a522c23983c3054611f43438395108e168c1a686551c0e1d0c70545a387820edc16586ef124a0aac5a944758e860222239c6110c26370c7038e3101ea11ac3238cf087870f0c232866487871d6c2d683c30b4616746fc8e1924fa1d0c70e446982a6210405086d3109a0804a3f84690e7611942318de288d3054c42080a10da621343df8833040208c43ad875708d211442388db11bbe03d42c4802b1b76336c700849d0c5e0a5435d4469a8fe11a4231933f0a461ae2234c74d1be1028602a820102a608c4050845108ca118c22e884108ea07d42348dad1bbe4bbc239446980aa24a46da924125de11a2494c41500aa075c90b884725de24941a680f519b524963ad85ad0786168c2ce8e391c0a49f43a18e3a908f1d6c2d683c30b4616746d88dc324fa1d0c6e3447588ea36b41518db488eb490497784690546377c239c34d1bd90a8e151886688d3385c6fc86e31a290a8e02583c1075e0a8a050c1530eb21d5c234805502a608c410080a1124a4bbc920863f26420d1423982a5124e24c471c8d2108ea381c42389291ad924c63a68200924f51fc39d49259082242e3a68dc290831d643ab8468814308040a9823101421d346e187238c6a1d643ab832f0a821c8a050c05525de028442080fb1c2d210605082012916054c3ac87570caa03d448588410b121d0c42b8925091a4ffc67849258eb21d5c9ff8e3090af18d43ad8757065e07b47188cf109a21aea420c2010c7e015499080a12916195442b890b109a49d4420490b81f6387242bd48b0cae03ec6fc4469865e4ffa050c05525de0804920948b08e60a9407a84690cae19540508d111c16336c96e808f258e356a050d48b040218fc02a92ef0142213407a84690caa49d49909291242e1cbc67a4469a42e33b2050c05525de522c025820102a608e42c480a10caa1a1c71740a18b12015497786350eb61d5c234874701121b6c0504469a91619842348e2e8403054c11c8001195608c46dc820101de3462100c1530472000465582311b72080407a922f19c908060a98239000232ac1188db9040203d4672420182a608e44858857000232ac49282011ac5249611c87590eae0e4c1ca91c327fe38ac3a08e269217215c0a98239000232ac1188db907820edc16580f519ca010c0778d19011e038c90d80e11ac600440b882011a820e540df813890af054c11c8001195608c46dc80fb1c1d210639792908917067c42b434d8eb60f041db86570dc60b2436b42a3a42e1a1c14f420182e235042f4930682a72104245815304021d6c3ac81d705460d3420b860d0c66389c485856f0e69242e3a28e2a869b210424582a32916365c0008dfd2902242c3ac87350e6e152c1a2893085470d3424588411b2e08042ff85f11216196c32a856b0e720a8c67280e91a3206cc224d23f12f10a8e7128dfd0002249468c844908a2116ca4082a31c1d249602181d700da023c010815f247d242e245884102a61d24715484182a6000411a890b0cd2193c3358841075e0edc2058c089083075c3148683108210942a087490e9e38f2420c7491081242e0eb86290d0608d41a6815304021d6c3ac948b0c1a242c49287491c15242e4938457124a1d241e083b71b8e368c49d8673265a0b2c71d82ab121524ee3ab8976924b1d644924931a5664a42493c7590e9224946fa434d8916054c1008001195608d44938c93192e0f041db83bd0cd2193c326837b19760b2c659834d05562d0a493c7590e9232ec492c56b0e692406205893a8d071d6c3ac84170d0523de3a58cba89171d4c0a943b58e96122c31a87590eae1504391833702ee352a1a7c751196d0d2e0bb8d3882a7080400083b7077a326c6c3834f1b96054c6e6834b06f6376ca4586571bae19446e8863700aa0ed447b47c18eae1d0c3e048f7a91619446e888f71201054e1a78dcb2916054c6e8864f0c9a376c3b48dd682a70d3c6e5948b0c6e000464d8d8700aa0804331845d049a054c6e78901109a1b4c93a8203250e0a94685806d268603dc6694901a91618dc3ab86650c261f066ec85412821054e22e875b0eae054c2c48dd505161ba4954415388ba015442686d324ea080c22182a50a9649246eb844902a6342a1a7cd870002326c100834f1b9a192c22b87c1049a37444808dd70892342c986806d08ae192c02a9308920318540008c9b08ae192c01580550cca039c427884d054a20cc93a8dbb262213d49248dce8f83000464d834f1b9a115c6c383c1076e075c11a86291b521f04334866b0c9a0b2c6eb82ab16b91f066d48d870eb60f043ac83b70c1a1f041658dd705562404339890a8f831d5c996867312ed0d3e3ad875903ae105c1a78dd10c52) (q (ReplayFast.packedGroup 6 0x211e0919324908300041e083af05b60a6a405c3d50815200606988648b3b0b6c2ce47f188ba3b2a3e9c7f3024611ea3e1c3df23bd1f060a6908a8f43115c7fa47518ce6021a3a5c5c30a911cfe090817a8e7b0fa49ee473b8f4a36ca391c40107891c7e24786748d73377420544078d4a464a0ccc5b71f8d007e20383031362050c00f800d003606642e683e12326229c70186a7017643940d34199913206644aa468b87be1a9c3b0460987be42ba2ffd3cd218a14ba26ec4dd0dd2135a176c25301ae1f4a0ccc6090bee17fc30289ab0d16064c00f800d02720664345891d072624bc17882ec8d0f171420dc6a724490bb60cc83850d1624741e5868705da106c18a461384a23e9a176c7e30efe1a2c48e82ed13e626c42d9922485db0bb435389b085db06641c286b912121a2c48e83cb0326060c343801f001a23b41298393027224bc17883e705da106e20a841b0e161c344d8861313311bee3f883108333050c17589b107aa1ae4484868b123a0f2c343871f02861a9c91285b30df6066238fc8ed0e3e18242fb85ff0c0a26aa38fc6b91212094c4d883d50d1624741e5818328d6102c4c083e507e623c43d0892e8df71e643d2840b07ee33e446346b993620fd4345891d0796064c0c186870bfe007c304875707aa0b7c7af840b125e0c0439b83850d720bc41f5872b1a920f1492694048d73007c00681388d170c0c20346878d161a1c44c468b823617dc30484150836101c06381271332171c2a4871d07c2069c4aa8143001a006ca358ef501751a1e09084068c6b0f840d3461b871e42aa2f7c3cf0bdd184e2e285488c231d5c0c585cd235917be17a838f067917b617a838f07e60de22b7c5bf0eae106420d856e8bd70b6c8eb456f831a15ba2d1d11f217209cc7ac459d87ea4a022c4c26d28f915be2ee85b0898b1efc977448b806e218a240c5bd275911f6231930488e70f5c0f6919b235d11a600a800d010d111e3ce882d0a59101e063891c878714a4214436586ca3a7a1dac5f10bf61ada1a7c6170cc90d3601f88488697186c93843298b7e4d22151c4e309c2347a109c4e51a21081e32c86d684030174271931083ef207c63f41f5801200141b5816a82df4a0c653845d1bf102860e88c7480ef074437d83550bde49141034061a5ce0e0a000c0a100ee1144973807700c202841118001194637f423284631bf20a8c6ef407780ee0184050821d044637f410f8dcd000205bc64087590eae1d449ff8e0682df01dc030816f014208746d880f519b6010c0778d11043e373495f819f069501de0eb80a1069e18cc10f821d044601dc6dc8da90ea2370a03bc1d701420d3c0fb81f10c6601dc32f820103ea05bc10f91ef04260ca40508223043e05bc32f807723de12046e8432980ee0ca42d191eb0e3e375a194c75102ea35b2109cdcf02ea357a100c20103ea05bc03080a1043e377c6f18dcb0cbe05d48348d58840307d403080a103ae18d41a782a31bf107d60eb80a103ea18cc1a78061043a36c407d816e83eb05bc050821f043a088c0eb820103ea084c32f834f2916183c19483b50cca213c419834d1b9605d46ac43b581f636e2194c0771af5084e0fa8689040205bc03080a1043e088c6e68dfd0652213c41981751ab605dc69c82131bbe0d360158fbc842716b42ce85430986109498c8d3a83eb05bc03080a1043e0f042d681d703ea1054025863529160d3c10882131b9a05d46ad81771a72150c060810d23e64c6491a926b285507d61a6820102de028410f83b50c5e07dc0fa8dd51bd238c4194884f10660f0c20381750a46350c9588d66876b0d3403080a1043e075c1a78dcd0ea2381a1a7c75b0eb2105ca25434d80c20284111875b0eb2075c6fe8e21082e197c1a7420182de0184050821f04461d6c3ac81d70c6e522c1a682011bfa388420b834f8c5e1832100c0a10446087410f806102de18dca45800103ae0d34278875b0eb20ebc1db863b040218bc306841709222402100cdd5011205d41008d66869b0d346e58de51bbe18ec6fa81751ab215bc234434d8bd617b401584a524f2200442a868a82df0184050821f044600043ad875903ae32ac64d8ca3082e197c1a7860c80c311cc050822300020ed4655863d08fa327c30a844703ae1d643ad848b000202841da8223195611cc0308c8d098a05bc306801f003601cc85b816b190a082492b834d196505be10682110cb232cc92b816f1909131631e875b0eb2152c221805d190a131430682110f75131600d90b680c3122c23980a1044600041da8cab0c7a087410f875b0eb20ebc1db81d700c2131498884431976152c32e873f0c1a102c104834d11fe1b14659448b8142088c00083b51956087c64d834f8c660d3a23ec0a1044600041da8cab043e326ca45865d11ed0a8e050821f043a0ebc1de847d054511ce050822300020ed4655843d043e08741d783bd08a211549418c9f194e0a8e21285410a860cf415143b5876a028410e82231b72087c6e880fb01ea03bc0bb81751c1e339468c8d411ac606cc24543b5814211cca45865d076a0284239948b0cba087c3e08dda88e7117431e80a1043e08743a685891b52372c6ec847303e607b498685a38056213c4198dbb093a03d40778cd30e7a342a2c4c74d014216240ba8d6d0e9638f4100c56b040116260508473066e) (ReplayFast.packedGroup 6 0xf96139895111b2002c00c81c1016e22041b4c0a31246180400580130c161cdc3958f630bd215e47c7808725110ad606e863504e60e5a06ec63507221db413988d9002600643ee83e507f60da41fc88af01ba23f40688cf905aa094c7ef87ab0fa21da415a47dd84e632dc4ae476d84e6244c46c8ce503b2002c0ed801d03ba075c00c80b71102071c09c80a30242330c1fd8f131e2e0f14136895705aa0f8c79188fd0eba0b2c79386d90e9a3c823b2c87f111a245a31ad42319da21ca1aac5cd0c6909ce1398395284609cc676876484e709cc1fb876d07ea22a445187e911560fcc00e801302ca0b541fb83f3115a0e1c0ec840121de1804839910f06aa4ce4888476d8fd209cc1fa87dd0eda233a3eec01d04e60fcc00983f702ca0fd400c80dd07ca180430587370fba235c48882d501a20e342008fd68fbb076406887dd05aa4f7446947dd9fa23f7c1aa8faa8edb0fcc1fa88fb11f206141fb8013003a05940a5876d0f4e4c0a3b6c3f307ea23ec1c382f107920f943ee876d15c2100483947e98fd209cc3858329074e1c2c48c870d277e26523f4c27307ea0fcc1fb83e511e6267448f88cb12662434178818527aa1fa464b89ad0ae62692425c4fd199d09ce139884b0eae26b2425cce9109609cc005801919b2071405b8757123e2274661c0a30242330a674c2730eae23ca425c273075e4bfa3b2c39510e509ce00581db0026077400c827307aa32dc1e2802d023a1a243b280be84e709cc0ed801303ba1014425427391e609cc681484b878a062c425811c84e70f4c1e78ce9109617e430581d70e3a341c1398d0f04da1d3c7a04d0f8d12075c3a792bc84e7075c139826f0e9e42d2683cd0704e609bc8604d079e9209b47b04d0383b6077467283c4933b247c386899c99f7117c9954cf1a19a442c1358f6c99d300b48de8cf119d133d60798d2299e333b4202887299db002c00992fa99d31014a114ce58016004c00c818b016e047266ec1db03ba0f44a20943d078906061e8800b03b6075c00c82e903025102446c1211119336e359944099b3002c00e81c50271335e0c98cd38352071a665c601002614049064cc78e5e32aa662c70b062921fe091812710fd32ee65d8cc5208a118481b4cc588ae116c81c4cbb9cf639e42298e7c910f002c00c90c71c0602ea43cc879014e221a5f9c00b003202dc26f8bf2996f062c3ab83e1237932ce1d3837899570bc48264ca3841248da1a3c34728a238fc73380f51e0d327e64f8e8f20f605dc8094c9f993e39f40ba902e993f05cc0b88ebc993b0b3c23682c89933003c00280b8992f05541c4872d07d2468a358c6b11931324e2dc812310ae107c3cf879d103220b425785930a592fe65fc8bca991b18948f24c89810205fa5fcc1c517f13216386852e98eb499c004926e967f4d6c59f854697a73d2c0d74b7f87b61d8a2ffc5b7025217fa5acc14d26a92cfe41687a8852700a402a8cc526410a16142829307892ce632a91df0cf6249a566c071241d2b2633d86570c19066e07e919903352a660228cef087629263188766936319f4049849a801b00346f949ab801a34da4ccc00d28252646006940a930f00346c1415f801a057a4c0c00d1b5525de0068d5092df00346994969801a343a34ec00d0d390c2e006830a88db00342364967801a45aa4b0c00d16b125560068bd2928f00349da4941801a4ea249dc00d277924c600693a6825f0034097492f801a4a6a494c00d251512de00684b6924f003492c460d801a1832010c00d00411ae61e786b8924b00fc21a491d801a508c93b490b810e00ec0d349018562016c07348098eb21d5c318880882df05bc7078cab08b637f2476cacd01a62922473c63d069d22d632c88a1858a1b5a102c2051c2522169808b9c90af048c0cb4821801a0a7c14d808f240d18461dc83ab0671181694a81a28bef3aec75f84591d7915be006830b023911a600492ce803f20b440b400d803e11a42b7800d0bc218440e344818a8a229a234c00d12c110561f9841488330e3c91b441785d63d7a006c00d003d10561c79394861b0fc42a342a385d61bd2109c27304d64492102c001034609b46da401b8782215a006c5e50bc2003200ac45908ca3b22006c5e900362354344832907aa15bc3ab81c5002a00348d683bb061a00b48e88cd90af23594993940d067208cc46f401b8bd210640e180150036178406f8205235a264410982a31c2e13ac68a42138832105c70282131bf1081600d801501be264420c8417153220841028e14861b006c00a80df0832105c234830d116a34a44b4430d882e10546c68ca5061a327220cc01f0832071400f841912c217843084419803e4cb420c84150bee13fc2de848109ae1aa49c945f7920224744c388a11202221400f932d0c0a17dc0068415003617942f080b912161aec47391ad014a10544768ce9094a335a485c2e9121524762f4801e914324044504885801a006c4a088850172029400f894709ea23b2485c015023a46b4484c3af0782000414c4901803e17842f2932d002a003400d8757218e46b405f83ad023a1b748ef48ff891e15fa47bc4a71f210b46287812305a21fd2476c5e919ba337c2f285e12359238e160831c918f0ec46c448999e22129c8084865a246445422a911a8c370f3c30d486385ca320242bc0010535))) (q (ReplayFast.packedGroup 6 0x21de4af842790ee251443b85d512b2246445884130822431c2bc88db0382252c44185b70d9e060c21348779232103446a81c30d1222ec49e90c728d6229445b80a709ea12c440e81c50f4623c443b4941904a20a249ec1c31232232249dc1c3038a21da0d8c40f0822175c90181b08aa315442a347f7a74a12ba396c5d90ed515463d491dd0aa10a0614087f687d31cb41f481550c85247e091852c91370714444946b113524662bb8579123e158c48c89378ba61544499c83b0f5e0c32498c1c5111d24664c989a71262246248fc5790aee20d448f85850aa2264c498c5b7112207144a7491f8af215dc48f89278bae174c4c54923838a224248fc835030a104c20885511326269c2ca8919881a104c295852d0e16048c45388908aa3104c207814d0aa114ce1e7928e8a6314c42c385328e2717e40de41318e2604dc17a83d90722386c19c800106b6024448c815f0261246617a83911c361494010491784aa0ea417d829b115a010c01049138d320142488c07110d524362df876691fb511c97c42139f12084a153c041054e04ea46fc2d9064121ce162808f1b4d210e35485ea8fab094c16a87d49043031c5cc480d901a04840938a1a901b27bc0918b968017002c564476580162ce238fc00b10411a0e0058682801b002c006469d80163342306c00b1321182e00589868c0f002c406415f8016057a300c00b10e517e60058976896f002c34e41f9801607e21a8c00b12cd0bb6005896084e7002c4aa41dd8016251a0edc00b12810766005893a83af002c498412f801604ba0c0c00b1085037600584b6816b002c493405180161832010c00b0041007602f933080334d2c3b140138d8a0bb2005c2730026237c06e800b12ba07140c0400b91be037413086010bf20764005801d0c16075c0ed80b500a20914124867508a2077438e801883bb07640eb88df00a20774122405191be03740ed80b50e3e01440eec39512ad02d646f86070bf20f7405a8cda80a317e4305871d11be076c1a884510e3e0374130800b003a006600c80b9027212742de895707a21004a2081dd09a216a42a4805083b7076c4ae471f91be18042fc81d903ae1c7c1234273802626b2028c5f90c161c74005801d0272075c3b2899d2042014482041db91be076c0eb936f04e523ee373919291f30f6c39048f387ba0732473c1c505d6050a46fc01313660bac009895c91b307c49a848d78dea19ec37b48d3849a00f412348d188a6256a467c32f0919232e17d922a915f117447348ad85ba46ea455c3e1196122a631286230ebd228e004800502d5212e1fc83b905fa3272109c2131eb5170e2e1884a850b000414248578b6e215a0ccc12903310f0e01a83c288fb117c23e437187620dc244ec6d9239d22361e8932e88330fcc20c420188b208021e0c3b30781221e5fc8a04910313044d8401b875e006a43fc0011af121e60008d4c90e702bc4c0469d8eae387a0fcc1f90d3920363ab940086bf0fe41af45598b9e15621ddc3d524250bde1dd82f68fd3188c61747dd871638ca39bc38b1ae91c660c58d7c8c8b0fbc8d0431b80020c6a2f1c3f31b890f061e089688b930bf4384444584aa4e2a150c7572781077666e8272802707741ef801303b6075c0a186a70542464c5f941dd801600640ee80b7017606840098e0302850f9617080e083bb0374009800b003a07740638139196e100c4a841dd81ba004c1aa89a905d607320a0c3cb0999004e00983e10b7e229c8c9814103ba0f9486388871c061b7437386e911b2069c49e81c10882029c17088af03b2002c00e81d711fa476c0688f0b1dfa3c2477f8f051e0e191422243e583ba255a158c331072d07760e280128283004c0e2801307c21c6400983e103b6075c14c80dc8027004c0a08956802705045f985c9101a077430085f90016004c39b84fb0cea021ca1441dd83b61d5c1ea81dd17e6172420183c50b5e0ca40e181410b7e1cdc16f84d723b64b8c46f414197e6050417585c88283431c5f987e90fba0f942fc800b003a182c440891305621c840a0894902521c3479342b190f20eb44408bf30fd21f7449e90c711b223c43cf88190f1216e41f285bf0eae181c300860b003221cc4a1849b10fe332c28085e3126e16c428a8735129a1ca4158487f89ea075c0d1826d1eb64d7c17088fc90f322045f987e90fba24f486388d911e21e7c40c85b907ca16fc8ef868910e51fa68638bf30b7e07740eb83db0ff6477c701868907ca1fa419c880d11b2220449e85b911e21e7c40c8873995a250a406c4090b911fa6005801d02750f961f288788fbb16fc2fc860b0d4a13fc26c880d0ebd1db605193d08e6f181c2fc88d505ca1ada31ac6db0dd20b322e4c1db03ae0f5414c827287cb028c46843698722328a158c43f1f09051e2e48146855b0ac415690f286a7028c0ca43518c0217e40ec800b0026075c043867504910ad61ec946e81bb18d415a80dd04e6248c4a888d90016007400c835106a622bc0e080b711020da409d435382360e140a5817b0f1e1e948da435184e6248c4a888d9070a076400581d700320f944a48737038202dc4408183079a028c0918c950d9e3c4c78a8f1706a60d443bf93d88e6f09cc2fc860b03ba075c91e81c707b2069c1a0871b0e33221c4ab43e584e607740eb83e5038e0f641a0871912b9) (q (ReplayFast.packedGroup 6 0xf241c6817f063201ec0ef82e104120922057c0af00412376093817a8e071c0c08a852091931ab434d8050918b1cac5e348bd87f246aa44fd41515f121de64c929c835716c43838520832f1cac5ee41038206029c05289da82072c4c0518a26802731ec0cb8013185a31f40818b7109fe07140e18a41158231ac95387a70f3622f459683cd01460654090906717722fdc0b48739072a052c395838b20fd040e63e84ff05a60b546168b2d03860f443548f5f15821bdc5fb83ed01a219cc0a58c4b03560e2c97b4013985a31ec009819718fa0b8c27f81c3158231ac1f885d901a64a9c3d587ad0f1221d40818c4b10ee1afc3b5872b20ce2fda43bc6730de9004e5b8819718f630b444f8ac101a233e43d5878918fa13fc635801302062cb462586a905d234120cbcc2d18b6232444f8ac1118a290405285b9032e2dc443b8b2d27361e643d29067236a2fda43bc3f1111a31ac71683cb10ed236e95b8cac832f0b4c1f680d105aa2cb41e88f5f17ee052c0d587a70f36065c4f9811b17720e54466c1ed0d71232662d889f1582231452080a518d6222627a80d3111123160e28c7a8ec31d6491d41038102040a03bc76126d9007e00f80768eef007c3bb4003803e000a3b7c01f0edd1dd600f87748ee3007c3b848bf8e562f92429c85302cd22f617183d10d52223412a86f704720a6a45dc2df07263d7c1d486d0916f0f441748f5e9163094c16a827a913f070c63d489b87fa06f244bc0a509f2324a082c081020922466028501121d223e675826701fd22266de8cea8b1f034408087850f0e1e9440a858f1b65111616e844490c70e54431488385ca4cea43bc395177120ee3958a7e8dd31ba48c94419882a514c20c480f86a2245a3fbc5cd0835035e24a921f01ae1b1482c47f5a3b2498a3b0c0090a41044e089807302d51ac612a82d90d6119b61ef84df08665084318876088cf18c4219441387aa1832208c66d0ded06c62e280dd0ebd007e00f8953003e06c420885b9135e119c4bf44118822104c0d881830fee1fd43cc81b1003e031c40747f7803e1fda41ac51b1a8920be33e91de90230bc41c4901c901f27cc48d47af81260082257c5df03ba06f21cec3e1095e0e743d78354816302b405880208ac7189431188aa895f01249c1912f115512b62d8840f9102464a0d8c563081e06c2206c21100a106c600f89a1003e254c00f84af118a06c44cb84ad081906c600f84af118a007c1f88575131a25c427b81b088cf51ac0a1440d803e10344d784670bb2007c41487a524c624b467c9067120d1fde2ea898c8f5f33bc45544af803e12ba3b6c51d02b604b49c44563803e225a207c01f112e174400f8413081e1ca42a78953107606fc3d7830d1189119e23385308aa30f842e68a9906aa0124220843b0c5a22aa256c127095912d6235848509063b5a257c1bf12a512b648d801f018d119e38588a68503049c4aa401f803e119c0e28281127624dc4484281850216dc0c184ad081a104c20887f51052247a256c01f124e119c0e1801f0ba222fa233c281003e253c206841308ce220c0c185b7024614b44148413082217443fa4467803e253c0e089371161109e0908cba85030a0400f8413081e109c4a788830ba2070425788b0884f0a0449d83f108ce0a04213855088cf0a0400f8922884f007c2e885d9112206fc45f42818826103c14084270ba21ca4233894b127e153c4af88350f36256470190c70ff60f1c46d876d1229119e2138281038612b439485d10826103c2a7883b0f5e24dc466946b08cd12be39489330a9d12b63948413116e0fc40a6864288cf0c3446444278502007c4be801f129e269ca3589a28503060c2dc84270502060c2dc81c3003e253c213c413081e10442e8872925a50a0600f842712da1fdc45f401f927215cc140801f096a12b44bd8467101e158c43b889a895b12d400f89390ae612b4233880f102a24c42068411014a16e425744ad803e24e42568811105e071443b889e902312d400f8810896b007c1408573084e258c4b58975095b16d449c840d0826104446a83290d121c2c256401f8502109c00f897309f2260a00fc4270ae60a044478939003e13e44c281c5218e22244708877218a1b3a00fc2811272109c20684130822258c4ba88dd0b6a235419480a70d121c2c00f84b491370714444488f928625ea140c573084e226c4b5828109ee2622140c5731136266c2b9889b127251ac0e181c5117a223c0c288bb0502262244dc89b10ee20c43d188ef279a1b3c42b89b5124223d404e905e91df20c43d1889b127251ac26f86cf11dd21de2db8876913724f424e89391136227a49ec1c51273109c49c893d09ee251249ec9450ae6252c4ab88b1084e24e420684130382220c2db812308ce24f429642818826103c20880d30bae0a023fbc4f90bb216e420684130822060c05287f692bb125c028495b84961024124495787e206c24aac70d0a612546022884890232044233494d8e4a483c2f88005086d252621a8433000a4ca20d8c0d30361119e206840f0102119a4a3c8a72326151429e888106a9250e27c896a927b158c407491988665084318875e8b2b165429648dd884e25cc4ba90c711b912b6256801f803e14aa2ffc70d0bfd22ee2db899e914b43143f94877881a104c48f44279232109c43b81c31199) (ReplayFast.packedGroup 6 0x333e77a81cc97a70ca446a862b07aa16fc3ab83f505b6095444688b9054200640e18bd31939332e10881d68ecf34041cb46ad87be1ab43128766998f2b3466148cf84aa0fe44674cc38cae4b9c1664a7982a2053453c4cbba88a4edc0b34ba1974227c40938a24974304840918ba095332a643cc4ae781462b9a2cac8f1164d12861688857094e12842ca4a99904a46a2168c79905a21e72305ca991419069e30581a69973038c7d94a7582a2053453a4cb782a21cbc8d442d1905a060c16848dda4122372508c521002e0044a228a1099630fcc8f84ca38756102a055c2dd07f60f740c68255015532863d29200992f0e4497c4917871e41aa456c399099909761f0832117e60974306433d85ea0e440f683391942263a10ac3b907560cf2055c0ab0ec21a8c1a882ed24b902ae16e825507f60f740c588ad0536006c0558215078a0b2406d891699270e146bb4c8b8dba464a46ec38711b92c961c583c905e2049c5924c7d83e6093a5bcc95316f2126a62dc67d0d6d30be0238248985318b4318947097ef0f3c1ca93b097e70b84365927a97a748fc9fe4bc780ca4b5c12d812f06a92e661fc928e972f029c4e746678d96199a5bcc25d05952dc61048b6ba6a60c825a7c001042925c6433824886cb0954420946712e200041b2477787aa105a046c08d0eee20125a5c14b07162f4a59cc8f101523672596c3cd0fa51dbe3b78664855b029ca1342ab80e60592154c2a9055a3f6c1558fd28d0b1a1424d4b13926e021a333c6670de91cfe1c6873e8d0b1a141e24af9946a1b144f442a9a24e43ec1548ffe92db24bc4b6401f80be007a1d0c2e7074125a61e5896895c30f5c8a5453387e614ca560c3eb1581247e1ef891e88df11bc9c848df84aa237a1b4c3f906d10f0e30e83c295930e5435e46498c2a33ea00fc649003d180614a860083f30b840fc4ac182a2331a303c3e10c0d2a664788af4951f0f6c0eb876294c7029c16a935e94af048c5c54a41813a215a513cb5305aa2bf250dc93723f52846305835483f707ec023804306a924de01c893692d725ac5c94a05807e09224dac247250a093210ac255042922e601688b928cd26ce01f843a93634ac42b849af8ac619d21d0c6a9074126b6042842d092126a6759907502e240a24d3c66f00a1269681c81712105268e00d83d11972102a407d3e70d151dd60528f7481970fcc3b040c5819603143ba46d58daa0d2a10ac215101e15bc1e2495f85b609541e8895e934300b432088b98d1222e2407c2fd042e203a4cfc70d1579267631193d293373f8c0758f68932f146c1ae4995812e4d924c9cfe3220e03bc75e49918e660dfa4c6c1ed0c2246ba2e4c51b0b91232e973898c82bb0574465498d92c2194412645c98e6217224b0c24d12c209124c5c24928ee47e24afc5eb12be0a6a4c4c2e51c21261e00b800923a612ba4c2c06f00ca09324c1c1b3039126060c791fe8d6719f4359497f99324d3a4bec065271925ee37a88d70dad25de0cf8c9e92eb1ecc0f24973a7e238d409f4971853e18bc14c496d804202bc04d496b879628524b4c2f102424c724b3cbc51786107c5e0496392ce258c545496781a6035452b482f8b32322a25bc82f096d258e0688b4a92c318a433a495f80864a8a4acc121170d255e7c78ee901d2400a4aac2ff2455254e34091d4928b0e2c4a2494f83da0b9c8ce494b96d6034c5314945871a2de24a1d2c9172524fe1ee818b078a096412a86d6927b146c37e85708fe34e5c23e87f1229d24ee1f794628e270ff4389492384aa0b644914939a5ce1b8c8e649278bbe036449385f8926f00ec1aa4933827e008405583548fff227c3ff813e9263146c384492d802e249e28e850892470f748fe40af815602ba490c6ad0e41247e35388ac919f0bec150484184aa0b7414c47cf86a22102276c3cb1c590d961b2876105da0b2a209d24b06a90c4e00980cd09da229c2e692250f9e0f5418993c9119e0b8ca35841b288a1a4c0e2818b0eae3d7c4708091017600e4171857d0b02104c339891b841a0922189c0cd002613b4a3585cd08361f3ca2293b7244a229c0e2818b050e0c4a48acf9f1f5605c472f431387aa1d5c1758f5f06262386200839521c50c4e17586930afa16043fd84130ce61234189824f0cb2436437a489f8022001409f47cf802603341aa81c52496229a276c0cd038a050a211c017021e108a082c2ed0de503360098c290b7e30ac08286a50ebe13fc86380cd05a6227c37b86f311520bb4339870f0afd03360098c291856033408242af85c21b5a066c5bf0d4a1d7c3858e0307b60f1c20390c715f2284460d8b8d014604840ca87990f3a1f3c3c987df071a322418a8c0507460bc433980cd178e23845a7410589da004c6148c2b020a431c08185bf18222be45088c1b079a16e4478879f0f3a20643ef8cad0d1209b43af91df0e160f6c5c68121071a0c62082cc29002630ac86384ed017a040c6088af91422306c15788f109ea1e7c3c48105180a14041708f5a920f3e2c3b48f8e91233e347ba85291e3d0abe44f8c1115f228445a78c1b0b720aba276c013185230ac8c98689218e304457c80a71836125427a81c1151e175c06992a7111e1e9c3d5807b102a1df425884ed083a10f422b88908edf1dbc426411382260b2247ad269254923be17d838291c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c40c185b7024611fc2eb81230b6e0fc459f8c5916962fd430d82d3014a222223fcabf08fe2ab2298c1c30a6207144e4453199f6071451f452b83862aec6328c730e5214ac0e28a3a8a57315c18694750f4e2dbc3cd8bd30b2913ce1ed87630e16477c34487570bb615dc29581c3038a14c455d8c65188a315c51d80d309e60204052888e8a6314c45508c41143e30e495385b7014a3242298c531155a28ac62880d30bae13dc04083f1024615ec5a582d30c362f82298c531112e28d2298c41f0b6a13cc8658813102e1e94416853102464a9c4e4452b8d121414a108c1f184a305460485b509e6107c8658de1102e20b429581790a621434509811b0b62220415a46919776156453881c3172115661f8869113ee2eb465e87a70f362b7c0918bb30ab215cc5dd45598d2227dc1f88bad197a1e9c3cd8adf02462ecc3d491dd0f561df40698bbb176e053439485590af22e6a56fd325177e2e9426f8adf1adf0f341a94691977607145c845f980ea019c2484291884e12420f7c2d905221a446368dbd03de0f741e8946704aa46bc2fc88de927f17842d845f9875e254c10481c7037603642fc815f1a220574210813c83df31b414882d90d2207bc9eb829c906f3d3c07c90f082bb19543eb815d0e691b7e81c904908aa4112348c2d90522519c12a8c6d11be08241fc86910d920b741768daf05fa1d8449f83d1106e1b7a50cca19142e13dc5114a1989f213d450c483792a636bc0d981cd037634442f2869c8dbf0fe416c829128ce095463682dd05da1d841e886911b5e0bf449f81c6884f15e426142dd8d464b6a148c2d911be023c148818b07ba109c6df88d905b9109e1488d6f18650a46148883707a230ca148cc6d106e0a441eb83d111be023c16c8209254635c4022804104921b7c33986e3142a2e4c2138c0a906f237c04782d904aa20dc6df829b008602e26dfc6890d4600b416e483785b231b446f820904aa023c64c8a43254635c438f81ef106e188c1244dbd84aa489c8dd44a1824616dc28785d3030a1282167c2ed07820b3a6ddcb59167e1d14a034db98f5a17649d54db58b7202940cd4db18c4620da6d7c7590eb6014246dc8db18fd02ce17386a9016536b6035844c929f0b9c4a78dc9235d33c61698cf104da09bc7a0499f933e29ca6d5c093017536a627e849a9b4f3ab488380f71ea9368e0788fd69b43264c07980fb1cc124be1ee892f015e0a626cfc6d726fd36762e68d9a9b2f17340c588a723264e7c4408d969b3718240a14d99818e2e3a6cbd26903b5364e16a8af29b1f16d465646c58d8a31c26b3c0830491347e68f8b52969f037483242dd84aa0fe43b082ed05ba09541fc87611ace085c5a78351053532261c68c889b1b23249a84d8b822204fa6c3ca750199252e4a580d501a22ada6c1c65306fd35f6a0b8af299870b842e28cc30ebe140c38a870f0ce609ca4c2ccf3130a26d26bdd3e30f1d35e639494309aef51349a74267829a3eaa0d6c0d30202099c0d64d7580ce059a6b7c2e50bc535b62f181c89ad31d840ed49ff95ce27fa6b3c2dd239934ce3378d329acb0ea4a2c4d2b8e1e076a52bca57141f04840938a0e8b4334ac5304129879604a225bc5a1096d358e2db93349abf174498f4d2587aa4f2248fd46b123d233e0c788ce924f045c69248e1831a249a2cdc40511c112de2cd84b6925b063c4964423831e108a00cc7590031084e10981a29ab350e41274c29841e092a5cbd46b185210ca4ffcb9713fd3556315871c9aa7118476e4d5181462bda6a7d18322b212ac7c34d4d9e3e0c3c7c6460b8c1630326a5c689005a0d72527c5cd23261a4c547432785ea1b42156c2ad064e293a6a4c53506b9351e3d293028f8b44e42a69146866b0cd43e24ae7814a2b9a6a2c3cd1b3a516a6a1c02903d112ee25d84c10dd9350617682cf17e60f0269ac35d0ded1a5e69a802083f309544a7869703f116662cc90ec9a7707cc92344118cd2246a082c4fd0cce07642088104933336bc4cc40798416020c03c4277831a09da089c3b9022534de97389b49a6b096c9ac476d87fa1db46d785f925d612ba699c6a10ded34c616a92c49a571b1455a4d298dae193437b415382a64be2693c5fd2795349638383009a4742fc1224ad7814a028c56b48d3849a234c9374d21848e234c9fd4a9995321fca208c4fd0821347e3628c1e918b1ca44624d1980724afa37dc1d9085d0f9e17883e70df525761c68314885f136491c842f12b9345675e8ebf08be3ae2688c3a92629343e267824a9a1b04349464839996e20e46864d078caa0142681c1230b6e4a5a65bc5d1196d340634986f28a9f143c2a74cfb87e21ca45ac4ced8d0224a2661c5c50ebe1bcc38a870f05d932ce661920c96730ea465948dd879a2ce23c0cac102a2237206bc5d901ad066637192150de904a6094870d0f020662666c76505992dc61fc8b7083f70f842e6919503f52b0e1e58ccc833b0674862819883ab143c2ff41d383a607543f747cf8b9e4d1219dc39106750d9697e8ac286bf19344d740cb85d222e412a83f507a20d9406588770a4e0d7c36587ce99d34ccc6d94ce599224a9a66ec6a30ded336e2808d0499b34fcc4034cd18e22076a663ccc70e49257ea1090b10ded247e12a82e907a21d5c3fb841b0d4e247c34593c90b3e257c521835f11c1) (ReplayFast.packedGroup 6 0x61c52f8fcf04a60b5445883c50f8e10042018da5104d061e4e391930d12062ca358aab07920bc41ea875707ea0f14128825b07d602ec0118937030e1f1c3e687ef0ff2162c6568ab2830f0b8c4e391930d261a2446083c907aa09ec395814f0fb62c9455c84110c19053e1f5838705e221b43f387ef19560d5c2c881870312053c3b587710989039e4e388a70e16464c344818b07920e1c178814307aa1d5c1aa811b064a0c543ed87e10fc61f9c3e587951162297c1fa83c504a20fac644872b04fa1fbc54f8cab06ae078c339814f01ce3382131c14328d6064c05e83d504c62f7c5c08aeb15ce05042dc812107961e7c3ce878910321f7c5f38cad14c61a242d28b4128e23844661870b070a04f418c826d1e2d098e0c9814328d6098c56e8b15028227342dc879f0f3a20643ef89690e1651c4344924e84c7050ca358193017a098ca358ba311e21e7c40c87890b72064c8808b6b02462ec42e292250d122dba5b5d46b174644045d58cad14c61a2459a947119862db409e872b1e51098e1e6814328d6064c88080bd03060f541788387024216ac0ca879d0efe1f7c18a870b0ec6171409e8f1908123c5c13183eb0749154e0a1855316d62dcc063946b16fe1cf43958b3528ea2eaa5bfcbdf168233e43d5877d16ef31fc5f34b739a4a0e5448f81a9039207ec8c986930d120b8c1fa946b07aa2dcc30686cb17e6083433482cb178e256a5b9cb7317be2bac5f680a70b6a33945f34b738bb2498c39e87a717462b745d88815014e16d45b7ccad17552dae5fd80c70e7a2ef23b7c6150edd2d3e1dc91c893070a942d283f90726260c1d4840a9307260c1c986d08137096c9d7809b059247148e38cec94f729ec7f884531fed29ee22f84591fd927464e8845f08b2420253cc14d02a229ea4e7c9cf14f22f7259fc70d14792c5e090812714792b7e2fa949095a31c3463c4aad8e522ee2554ccf125792a764988c5502cd29c61fc8b6a942f09844e680a3142d298633d81eb0dad29263ab8c3289d327346be80a314150a861d583a907b60a8409e80bd09d23c7c279ca57141e27b2274c9cd09d22bcc5c38c0f14160e3427948898d2204844444a2b8866508452444e7872a0ce21b6c249049e0db427349a78cd2269a4f0c9e11456462422991689457116422a916093c345d48ab845f22f9277e8bd917308be45524eec74321f9276e899913908ae3af24ecc4f9112d275e81c81732105275605e813d128a0e5c8118f55124327345d047d78ec6477c00c892083bb146c2ef81dd00421f5c2b849d382462ec24e6c0a5014e1aba489cb0905aa2d6a355c6ab12251fc623c93808d5b116c6e0447d8b7e1ab200ac9cd0fe211f400a49d1a12a42342299084894f44dc8a184a71ed9109e2138438939f29e40a58aa8921b2d341f68a8c8c6318c448649cd8fe2273423084531dad2736766845b22a1272e5a78050936f12a42528f76912f318462e8c15136e0f3c2df81c3065248943fd8aad038a1c2c3448c5707e21764515812316962f840628896936f305462e89b7028a070c556814d029631645f083f318c216fc19492250c5615cc39086fd0e020df24dbc691182a31740e181c5155a28ac1f8930302420f2c3d3879b0fe6315c1c694070ae631624c3c38d280d22fe4a091a8912f2c5c172861a91131a440938a3a867b0f5c19e487b8a2a147409f437d87260df23fac5bf16fd1f3e39488be8d5f274435789b703862772357c9d10d5e277a38ec5d907e24bc40d7432787220c9a357c1a90d5e1c743e746af838e26dc4ed86af13c20bac2e983d50ff63d7c4e689cf0e521fd2357c9db13ba1abc67d89d88f9f27844e5946b13aa33e43d5877d18fe275a38ec87b0e3a1f3a43dc5e913b91f3e0d489dd0ae6276417189d5017a15dc4af89d30102107c27c8ecb1eea44540758cd91fdd1c76a3589e08d5f070c4db45ab82424fa43e745a585be0bac5b982df05d60b945688b6916ee07140e189e914c20f3405192a70f4e1e6c367819516de04842cfc7fb0d21135684a914102e641221dfc3bf202a41f40bb8e92877f0efc81881711d810efe0ba81731d0104a616f864107ea0efc16f8191031e379c010806f05960194038806d005a1a241d6818b0b4a16ac0c6944d19320a6c35781df03da072446a8987072608e44ae81290ae2471c8e14129870a004c016868912ba16bc0c5859f031a471c38e888910f613540408897153a05340a8842b14fa26ec0948a6493ef05340a88a82930f0eb4902495d89fe1bda44bcd6b0e9a3582444cca90e9a32d22b7c06f01bd047608e856f077e0eb401686891a7d20a61de800106711ffe1fd8305130e1ffa412c3d105d237fa3e7c2f1024235722cac38d1b3114c6313862d0ded121e7678ee308a63b621a7c46108ae43e213cd1891f2a129c8b441d3890e00fc9b6410ba4da0d3a062c3f1030a0f342db81230d9e1e643cf879d0f4a074c3e587df105a4a9c675930302f214bc08580c505a603bc3e98cb117d1031605183cd1a8a09e41d18621006e03143dc895d03d114ae17a83f3071e1ccc91644f381022cb223fc3db0ec61c2c8ef868909e611fc60f8c25182a30ac2da84950a5620946af87cf029a060c54981c1142514ae2da881310524d6c6b1811b14260d5404e8cac88ff070c295847f156a33ec634447f8386)) (q (ReplayFast.packedGroup 6 0x29c603838d0e7a09f42ba8355276e06a441083c90f9209841f881850726419c5ad89132556034412993d504ea0c1c7d045758f3623c414d849d0aa62084603873d04fa0e34053819f0a06230c1c98f688aa71e6c478829b038a1e6c478829b0a961fec13081fb0f922e141e4873d014e09f4453919318121c3c344869303b622c45a38bf305c2269c3728b132765152e62681c51815142e1868573062514265ca93cd186913160e2880c8823071414d440f824647dc3f94401998a0ca21fbc9cd13e10f9e0ed8fba874b40fc3b49042870f273451280a316210d6644c9012862f0c5c36f43579256274c4fa4317862e411c229903a862f116418b432593a24254841845521150c5e22f90368603285c3ec42e3a32651c47dd81cc859f30ec5518e2d18850a7e7d680f320f50a6e50f829b137a0a7c13e8a090eee288214fca1d1442431c357829f07e21cac39e838b236a052c4f787a70f52282486187c90fd6235450b83590d120e8c1cd827a853f288450e8a0907aa287c86386af05aa278c20b8bf704fa1cf44f7429b943a070c504427d97822f545ec829b13fa070c53b850b053e2b941e68bd728d609f45e7429f97aa2f648638bd685372f040e28bd484fb38b45e842698ae610d2132ceb108c2446a131c3fd1a81094620b805883ef0f3c48b418980e233f205cd31b0f310176568869080b3062405c855300b2017412885cd1b3607da12bcfd7036641ca0fbc1431b320c0c0fd8bc9070e2a4457d83e10b9a062c1cb872b04ae2d441fe82e11fae444406d81f7057e00649d0425797921cac12986451839094605c81cc80bb062405c8553028607346ce80c7080e229c8c98a9106920ff43498bc907c217340c582d30eae07ec5c7805d019a177c128892d01b22384859849b126e0f1493482bf231e076a02ec2f1070e1e044388c230d7e037468d8397041a07da02dd07f206a05c47634059831202e40a18ccf031202e40e680590396050c64586e9018e07ec47d8595072e017410c8739219e45248a3861701e23b1c11390f500b645344808acb08a2286c89f405d8286229c0c587570bbe01741aa82570b06103c29e425786aa177c06385751b2d086e24d856080bb229c063885f0bbe0e5c2ca81fb11f617340c580c30eae01743938545113e0ae486f939f26e6095c13180490436318c2b485651b52124210dc21b0495098e3ab887b256204fc2b8892d08d611c435284d884af24dc23c887b136106de04c83c480bb151444f8b6d1ee203a40768ec725e6451a02cc1cb00b20734066818d0eae1734063805d01e603bc075859504321ce41cb8f71228e3b1c49b92531792054483f81b7269a499a02ec0c71792033439785950e720e5c8884059839a050c06182510bbe063406381fb00ba0164002826280b3031c0fd834902860164085c00f0b9a1d5c8c984070d264edc24d835510f616c202cc54b028616541cb81f7216a095c8398fc523f2021c1178059220a18dc228810b221101760fd83490a96050c0b082650b2a0e5c0fb90b504ae3f148fc8087045e441431b845122120174085426583f6098e49b839704af35640fb42518bbe06343ab83fd17e6318c0ad81cd018e17341f081fb072e09442578937049e158c16786030a3616c4701849a84a30f842e6875704b60f1400c830083ef091412389370ea1062605c8c30830749bc1a340e7996e1fb48d840b98aa602e45fd8ac50286031c5de82f1037e29141e5812103060fac0738b7503120e943bf8195264a02740518c5f10862cc20c4c0c7177a039c2d281bf148a09440c480a303ee0f445984189977a0f2c09081950f321e743f387930fbe2b044b48c7b177a31dc64485751899039e1f5838705e206fc52283cb0242050c0738b3105d20f440c4825103ee06542d5879903be207c4128c5f18fe31ba0fbcb31013a029414f87e518bd06261e582f107d6039c5988183074a0f9c3bf81df032a4c9404e901918bd039e0c180a304a64f8205cc0c70286154c07387f70d16106c38585b3031202e44e381e314dd02e63fb81f7030e0bc451986870fee061c495891f13ce51ac51483d505d238441c2841b0b2e1a2c38586a70172208c63f40b987ee0ba43c987df062e077c14d829d04ae02e424f81bd028a05ea0fbc41b0b661a2c385891f0d0e51ac0f18ba317622cd40528857175607dc3cc41e39b6e25a20c4c14301ce1fdca35891f17be2e045018b4102821e6440f8b7681cf154c131814f01ce2a040df8a02829f294c0df86ae81cf154c1318187028651ac0a780e6830f29bc0df89f4829f440405381bf1555039e1c382f104c6050c2a9946b07aa1d5c073818d037e0fdc51480bd029e094412983c50b4a279c4938a3309ea12540c38189244a1d8c00c86930d3e42cc64e8017037614220c4c3c90b661714259813d1256205c6968f16830f1a24134826528e23cfc859800926ad053e0df83c9070e0bc40a7868928e2489438585c5027a24ac65f8315030e1f6a0a7c1bf11260f241ea8189116209ec13e85a513ce077c0f0872b029e1e143ed8b251472171491287630d261a7c387860d05da19a45f9820d0dea030c4ad84f127b50626a3581bf14520f2417887c70f9a1fe45198cad0b16061e1f587ee81cf0f241c3814328d60f543ab89c70316464c45381fb0d121a4c07394452166) (q (ReplayFast.packedGroup 6 0x114c7ac42ef81d603cc7be8f8708aa3dd2174ca7b1fde3fd422a8ffa85370d1c0228015045a0b3444e829b059f0b3c07780fb0f423fba167d45501e211847ec429b890e0a8414d82bf9d623acc2298eae8543399473384531cc50a6e07981a31d963b542c48ea884fb441c756845b2209085e298936c80eb01d467e412f839a04bc170827c83c3129c7b284a51ed104be170869f07c201641fd818d0eae04bc0f0884b04120f1431a825b068e24dc0af412f87c201641fd818d036604bc15f82171ad109f60e6805904fa058c104812e84fb073420988aa825f078406c80db00b20fec0c680c70eae173420381fb06aa2de40dd812f0b6204440108937114e49a439085630491078602c83fb037a07342cb83e10412333453840158922005403041a7883e01820bcc5570b1a15520aac397048d02e61ec81a6811b119422d913a80c3018405c8b85011a1fec60540c58a6a20ba05cc0b90e160184603808d0b760c1c14d8121181643843af83df0d122bc40518d6f0f3e2064600937517fe051c60440b9811a02e40308573180d02e60308c0500c2301c0468c0b060e0a6c3fd8b8502420e342f48307053601840468c0b0ff62e141e587290ba2301c1678c09014635bc3cc879f0f3a21b43e587df0ef60c543aa83a3073e198c3b586bf0dea1bb41699062811b15fc0308c07018a02e45438c03059e3024046815518010236183829b024616dc9cd879d105a1f7c3cc80a3079a018449a849d2186051c5c2870b102217fc140838d04fa164c2898ac306321f4c18283a303c2239403e80c301190556183829b00c2300c2db939b0f3e20640518c070b7e02e4543818d17fe32b43ea84f50d122d1c8ef83fd0bd20a82065d1e1027903160308c0a817301841838cd280c30f240e183c901720554062817900c2137c2b982e880c30c1c14d8061018a0f2405c88d50d12032c177815516162b54a35814116010bbe1e680a3273622c42c2873b0f8d05e61e480b902aa0184183829b098a4c946b781790a11032e1e480b902aa0184183829b019613146b782ef02f3137c58293cd15a9032e05c8155018a0c1c14d817905de04840658b9485df01841e4830705364c946b78b5717a62c02174c30705360fc40658b95186e077e090898682f302e40aa80c500c20c1c14d946b09be05e41f881df02422e6a0efc307053635bc56a8987160d02e603083c9060e0a6c17483cb279a04841c68c47032a02746b78b0d07a20c045af83f505b609542f586410532077c14282ef06221f8c3ca857301710c06030830705360ba49e68c47071a048406283c907da501c28542e9973a05560aa80c505d20fc42ec83c906521c4446a8061060e0a6c20081230d9e215c67d8b4b04fa0c0426f86ab0a562c1a180c61b060e0b94180440187920184183829b080230d44788b05218e3112200d46b18890ba60aa80c5188e0184183829b0fe61b3c586812305d209f41cc85d916950ba630d82e9189d05560aa87fb079e105c6274155818a09f40bc81690ff6004c0aa827d0e5e1ce41c5839520fd05e62b983c8818b2a8c03083070536031453487fb1536048c3678a4d09be4c9454b40c580c20c1c14d83cb13e604842dc8195152e137c0518a4c80c30f2403080c5038629a41e48401018a070c45983290e160f543ce877b105a1e64436830705361fec54d81230b6e14bc0bc858d0a222fdc52c900b0a9609f420b8aa08a971cac1c5876b0eaa1b0c360876e818b10042a587990f4a4c0c0a280c5236a09f2062c3c906521c443fd870b11aa1a241ea830705360d142f684150cba076c4648c45018a2c2a2a5c40107aa01843cc87a5236a09f420b86908803100403087990f4a2e745518bf719f22d7a200c1c307910e2617281ed28e502e61e483070536312c39f814d080101861e481c300c22a8403080b9188101861c483c906061e743c983070a96131409e80610d7a0e3444283932065018618183c9098a2354194869f273e1c8417e86ff071a15fc1e483d511aa16fc34980b507e6176c0bd814500c215c22a5c3890eee152a2a9c0990935152e1e487990f4a070c55183c9061a142a200c1c315450e2613e82f1060e0a6c1e583030f3a1f7c1e483891022152c2628401188d152e13e83c90f3a1f7c3c98307053604844b487370e160ca4285c573189510460529374879301640a1841707aa3132183c3c9060d09fe2e59357120a09fa183c3071812101c605430787920c1c604841115e2431c6054411879230041838bff0b82029c2088a87254e1e9c40a8c0b07c2477c06586891b1e300a208c1c1060d0f260e28307980e050c1758c0707a63d7c02c42758d5225720c2c1850e821d3482b4185a0aa1d1c82e40cb830a17641f88275060e032c3fd84110792142c14d84ed1605142e13a81c5060d0f2624e8bd3218e2d746d987a70f360f22208cad5218e1562065c30704ea06146278411093a0fc40d48b0d16be0f440e293c918860a6c1c280cb1c5a4a9c13e839b219110462ec8db30f561df463f8c4287930504208430784ea0614167cc0b15e2431c6044275830a2c2462685c51b3506162ec81850f4e09d46d98c0716b6419c02c4275835209d414d83cd093a0fc416781850f4e0c348da827d0ae603343bb8c4884eb06143d3850a830b12743cd88f10536152c13085531042) (ReplayFast.packedGroup 6 0x8a411a89af065618dc9cf8261051e0a0c16c946f066a27641ff8ea91daa068c765834500c6188414941618bd20c5c2a8806103ae058418b88a723260f842df88a90bc20d3c39082b9059e49a46cb849b21be51ba1a7c5bf0e2211fc349891c864b437c24d41d7862e229c2bf919303820f840e285e10bd216fc3ab8243064a0cac349866903ae269c30383970a361c04934857106ce154c1e2432b876a26ba192c22d047201842a888a704c2431c4d7939f07221c641ff82a5010227647658ea91daa068ca3d8782862f229c8c983e10bc21d5c2a2853d062b2204a374311807e0a8209cc01702710c1e2bc92e30a8a01849c0831686034e7c90642e98cbe194c00a42d782c20182167c38d0d210b2e1f89406857f12a46f5429385264c84a3d8eca8543487431884368197464c065429b8c5a49fa13ec4cf23ea0b22137c43f00c109961fc82cb059a096c85b8b4e84a3260c1904135818e04d45de83d5048b09440a142038b0e4e6a0f2c12100c20f2c0ca879d0f2632220eec12102462b6a0ccc531087503660ee911080a7014c2ee805880a7066406c84d10d52014c03084fd03ca01641fe81c1289a017c8f681bd1a32243a0f2c2e10ccd066606c84c109a61a840298061031a177c170819880ef1a8403b81d8833313f433380770209056e33391ec81b3014c03084fd05c2341203bcdaf27d9017e67188a3016d014e1fe818d08a2056c06d807700b216f427f81c3072e07e4029920f0e7215fc0e082f900be0764217934f257e011400a9197134d017e36586692775014e02c807709fe070c1fe8397218606340fc85dd05c2056c06d8451093a15cc3b6819900be090c11c866f0cd236bc0298cf7040603640f282450b4609947a1826d1f010996135826f21b5091627b8af483cb3b5488d81bb81ea3df206cc18d00b2177403b84ff03860ff402f86690cde36bc24e815b05c20e5c86185730eda114406d819900a6080c9b6802303f233dc11c822d04860c0c15280d9034606ec10981e50f621b4c3c190f301ea3d42101c99703b106ee7548eb31ca21e0c13589750f7d036603b805909fe070c02f866f08a215cc24e815b05c217741cb90c30eda036c0cc8053264608e411683850406116c0e183fd031a507416582ed19fe0f1c04640538cd219bc11c822d04860e5c18183fd031a07e406c82a5040606ec0298265048a116c15f8e9b1d4a187c3c187bf0f6607a49d18023016e3932122cecb0346519487b861f0489099630e845308ae068c7548037048b33543c14053848606ec6d7830307fa0634122861d04ca014c1a784610056068c0f487b10f721b4c401868f078645c4471904480a718746d7830307fa06347538e9d006e07a43d887b90da6200c1e18e7b063a02541e08edb106a4bbc2b58052848b444c76480fb229d080e856871b0dfe1eec2b841bb840606ec768845b22bd080e8b98d5322a906ee22984571dcd017e1fe845102b6036c170805909fe066403b81c3072e1db40c681f9093a0a940dd86cb058a0b0418d82491a32021c9b8803f062e136430281d919fe06cc195832500be277c101845308aa461a101d15f08b2459a02fc2d70f621ee436988030786091402f82030f0618fc8a84245906e43da0ddc2e100b213fc37a418393e6048423d407780ee01640e1894521860e2c5e6407780b20b840ad80db08a201dc90a8d3680ef16f40c181c30bba01dc03d82e102b6036c22881b30382021c9b8934f007e00f426c84d70d4a169c0dd9105220e114c88141bb83761ce446281dd9ee203e48a341bb8ae615c4856833f12d6023661387d3142901de0c182e102b606ec0ee81c1011a01dc13e408d81b611440cc407781b6114404680fb0432373c03b819902c1023606d845119363af407c8e4b00ee058490a8d1480ef036406d845107fa0634022933719ee008449c851d0a32147c046862700ed086607d80f51ed10776170818308a2056c14d827d03ba1ce410c914701f63b1a0eec15b01b60b840c181bb0542114414d808d0c4e06cc06c818d048a194c6d793230b061454218933706ba077421742458c4e031c1fe824510ce48a499191cd12aa0bb214dc0db05350a86228816105374854131d2e70499060e27f8058811b17dc356808d2271056e0ad8183038611442c0418382b611441fe818d05c2098c2ca894503f2060a131c15b08a20b841fe818d04c60e5c0fc80c70307177427f81c1037a338c45180b70305098e0ad845105c2331c1fe80590bba13fc0de8c7505d1056e170815a83e703c40768e4a82df101c618416193b64e3c75c845b2261056e1fe85df18c6051402c84ff0b7a070c14d8bf302c21144659815b031a0c044a281f3068e05bc33782631b5e146c2d8933709320b3c01082a11c924ce415f80f30e923ba20f9c3fd18c6051402c81c302c21144659829b09fe0c044a28bf32486021c0f9803f1a76184499c82c9045e1d244f0430188a20ba49a7825784ae0bbe4cd80f301f23c0a12bd1071eaa03b412b42e99b4209f214dc29b072e070c02c429b87fa318c0b08451196606340fc80c709fe430c14d416f89fe00540b7855f1a690a6e1fe8c6302c2114414d82e9010d0a6e1fe876d018e16f4631818d068e0a6c05b849904b60b24116816f0ac90a6e0f9829a85d300e401f824305d20bbc43280ed1eae)))) (q (q (ReplayFast.packedGroup 6 0x4834a3c85608c2719c43378609048608fc255847d133a127428285f10b8216ec64c920d0c8a19c4337849d0a0a189431382430be208fc4ce8c99241a129c31486090346098425187b10da608b431185cb257223641eb805c8b97172c76a8ea926263b922e5c41f0b961a3c87c44ab8c52127428281a30c4618942f8861f1f7612ac24e8505034e18c430980bd0c8209b4322ceb3083e446a320c5c1093a14145918b290ae60c5413780811da918c61a1920d276e0d1a30fd1251dc618741a180ef1ff918768b7841f1dc5184e728841f1ef9184633781428c1319bc31186250ce218160a18fbb08b231c22ffc5ff080210fc76745ffa2a6115c76c45f78dea062400a45eb981e16dc50545e39cfe10bc73d45d58bc6175422b84551d7d178e8998ebd00c245022eaceb907ee44d22e6d09508ae42122e5c41f08ae45c22e2c70b06e1129e25391731dce107c8af45b3a306115c77545ab88aa018477145a3967e27e20dbc1b70b610ed62fe85f1076a0c5a289c1a328ca00dc76544a7894e455421f8ed0894f115c28942bf89e604f44a1903283c3129c15f81e08b373b0c8a2843f2279165e0918127137116565da812313f107760ee86ae8b230e4411d833e8b1b41ac1d3822f246d162e09081348b1309bc0bc45598ab207322bac08102f9158e8a09133082644e22acc0590aaf050c20b83d51489154e3b8889486af1af41ab813d18ee40ca2a5c5b70a0514dea1e8d128a0f1bf4952450399d24e6a280c3a726d513f627084e31fcd0dd606d8502829f0dd40e48059018e06a40c383cb024206543cf87890eee2dd42838b3081b714040a780db03990c9626b932081b7140427e80db029e19cc192450798be298c6374325818e0164618826504120b848c981fb0c69099660e8c1315f61f545a841fb83f6072c12492d7025d053e17585590bc6053c17580db09fa02f428083750ce63d742ac83930ea63d5206dc0db07a2105c2ac40db8a02016428088f309fa140413280db064a141c5978537018e203c30445378a0230c2192c2e70ce6140437786a71861036e1738c6d04aa07bc46f86db119e036c38f42658a02072a0a7c50105a6155c2ac86730dde053c35388b71861053e16985570ce61bbc34485590a0213f429b8b1f162a0c940d48afb0bc609940a78375159e16e446d432585a61bbc2ba8349018e0fe4104937923164fcc19245378ce615642ab84fd0a0214dc2ba81ca8a6f0b4c37786890a960d2410493791862031c09792d70a6d152e16a82d30c3609942a9856316ce2d8c090854b1add09961c9820904c916161078d668ab3140402c45578aae14042ac80590aeb0b4c6b6456d892a15522acc5570a02156402c856d0aea0b542c1c77716e915d63bb8b308adb0b4c4744563837e06a44f382d5029d156628080590aae06fc28082d304a3105c1d582508aaf1b6c2809341186115562ea80d320b24a9a2a9c1350bc627d22a5c83d082111ee23d8d6e85e30b1c178421984323a3a29bc48d049114ae76984011dbd14668b09175083e3ba2289cedd08023b9a288ccd106e1142e12d8255016d1426382873489ef13dc60c44f995ee0b545a644f7834e3032273c5db10a1135e36984d3909a1142268c1c301c513160cf93c2896f00149b644a99dde461c21f917a87d72f2c0a58a92865711a4a268852833721a46bf813c830f04d40c340fd81a203f40cd87850b0a1cea178c6c90655006655e8ab9003229448638aba80332af400c825305aa2a3455c88d50d1207144e188dd154e51ac55d4019951a2ae452e85a507ea2af42df83d5065223547af870b0d1218ac5fb81c514fa00b43908a6b13860fac17889690c260062252c3911aad124632b944e890f150400a447fa5661172232c6fd1a0d007e33c801e81ff029406984f501fe1e143c387a50f36118e4568cbc88c310bc209915e88a31144332445f88a21ef2221c45108851176228929280c3118c030445b89f2018222cc4f700c1115e230806088ab117c030445388ba018221fc45b00c110be22c8060883f115c030441388aa0182200c45300c10fde2328060835b175c0d6427da41609f21f6c19314ad044e1d8811287130e541c443d9879e139a1e4c5af096d0f0e3ab8c3087831b646d842dd85ce0b721d1c56d0e050e7e1d7882883a7189c0e943718fea031a168c5b505a10d9e1c9859a82270dc4089425d85c209721afc09716f10d3e6d7869c865736bc4b74325a7f6092218bd1df11f21d7a18ac0cd244a004a15dc0150aee15cc219429384aa0f441fa83c4851f1a142d8408181020182141cda11326368c756421981e639720f9cda7043250ba0f3cad707ed06c632685bf115217842bc86750db21d7c0d885372771075e0f381f326ba3c0a085c5bf115217841f08317021611dc3288675149e365c0eb42359cea39f40798e5a83af11dc328946f113e4832085c317114e464c2df88a90bc21d5c08585770ce619ac0eb86b70576180c33e8a110b61075e2df88a72326232493483e1062a16fc8c9869b151e0c920b0c973068d042e8c98235062e15fc03081c1038a16fc45485e10bd2075c0b08937045e0904403926f010e042c327866906fe0b344ec8bf912c64fe2085d1930cea1a9c527810a846b1b641af41618bd2018418b8551114e464c0e083e1038a1d5c040816111f6) (q (ReplayFast.packedGroup 6 0x16428985db0ae215dc04388ca812f01640368209038a0e5c4a2820d04160b641ee82550b82062c1d883bd124e07c44c0825d015e026c04b893e83e3016449183dd038251bc68e85130ae617a42bb8515010e0f0c2ea406d80b217a402c81f1054201b40e281c105b225141cb83c1099609142b986bd0102250c762424580b234740e08169193e091422d89ce899701641cb89450aee03340b48a75048b3a2412290728783016403681c5072e251416c81f103824d8c0f941f180b207c42bb8059038201b40e280cd072e251426541f185b2248c150806d038a0f7412a8807010e0b34164801103e234741e083970a71155e841908b0826425229cc05907ba17a4a3786010dee30ca0f8c0590762004449182a100da071409f85730a7215141cb87390e1207c400d82ed246107c616c824703e20bb461943c184760f049a8451599de130c9a842a180da071435883970542145402c893707ba062c2b98577010e004444f946f021618048c9451580b207141cb89450382144e06684cb8e7205a44628a7520fd0a8602c806d038a0e5c358818b02160b64126427d8bd20162036c0590996233c1fc818b04aa0f742e0892311be01b43eb8059119e248c46f8c6d0d620b641ee90c7031609541fc8761085609f47e1837f0a2a144c1ee82a08a2b08e43268d8c8543016403282a10dc9144e02c83dd125e08e411b82a18bd2016400a8291054101b602c806d12f215cc49944cb838a07bc2228c3288ff15e402c442b8ae601621e9c4cf00290f0e00d8674875b19bc66e41cb9a521bca0e4c86b000a4b92055c8a11a41016602c80ab039607140e4437585de144a1a9c6f5001600521a4ce9501e603e47dc92b51e75072e1a481ca864b18fc192434981560162136c2e10412234c4c2426581023942122c07b01ea03ec4bb8f36838b0f4c0e2824484330864743425d9246082c0104251812e023c8f341fb8e821d1c84f41e59bee33aa0e6c0810af506fe9738991241906760cd8d830ce9066e00d91ca830f4f1c6aa86f682f34f0c9b8414f939a2c3c0518a228287034c06881a913ca2d8459e91b50f4e1e6c47888ed218e252a098c5d702964bc4931412fa4b605e2080c06308fd031e05581c1018e308406380ab17262bfc50a8121014635bc3cf8789025e0c1406181010aee1162097c1211ade1e743c980ab0146004c1c68121033a05fc61385790101031e0e180ab815606fc0a182eb04a207340558143037e155c0a781cd0156050c1758131018e06fc2ab812f035251ac0cd81e5030d066e06d86730b8610ac0cd826d0b4e125c3a58d270dad079659880a303c904c609880ab039a2cc41ea84170285073605581bf07260f444c441318156031c0d48187071a02ac0df8557079a1a2405181310f3e1f2c45885a5075a031c1308393039a050c0fd80ab037e160c1c98983041218d417741fb872602f442f946b09962dd4817898301e63e820e6c0a304c24f3a0b7c53d114d04c62ac83ad06a502ae09881fb0692050c16982090786073409785c707f6063405585150bbe0c142d8816f06bd02ae055858083f7050c0e68ef5186102ae05581cc826307340a18131015630c42038c1308b607ec1ba826505c23aca0fdc407025e24dc403825d04c902ae6188143080e19cc0554131828602043398c31080e02ae1328407025e04c4055825d05c208240fd457da69e242a097c12f02850d5e8f68014825f04bc3bb812f018e06fc5de838d07260d5a097c1cd018e072c0978c3106aa15f42ef8d96825f067c02c80c7039615f43ff812f186109966ce8264825f02ac097453b80e20052199c53b06650a3e0db828e8a273d5488380ed1fad12ae2ff84aa891700d4427847d90661ecc43e845e875b162c2ac434b875a0eac1d3824906360932154c5bd1e890a0e8b188f7230509b637881428453116c44b4213834e3dd200dc6290c120aa40d1801b0c4e188c312866f0ce2183c0a18fbb042608a411792e70696129c25587b510aa0f5c136868d16661d3c33c899d050621cc2cd43d78c8a4452109c2a90036182431486230c4a19bc33885f11f7648c4619821312c2169404086c51dc9084e6198241267607145998d7704250d2e0d18513094e4e748999139083e3af2102c3a71c6d04d6234926e803f00dc214401b8cde050c2f4801f045a090c30486290c4e188c33786710346144c00d84ab06961ec436982048037006c30482430c4e217409a89a51d9504d642e847d003618a430482430c4e144c0d1801f0c4618947718ee71cfa3a3c1a5826d061e14a408487b709161e2c1eb8135025512ae30e915a840b081423ec6710101006e116801b0486188c31386290c12144c0d1801f0cde19c40408ee30daa08167658ed51d52172c3c182a52571006e33893610c4e188c33786710be2006c26c9469241a050c2b984c4803719bc3118609047e006c255847c80371d5c00d8205166512ae11f89a088fb19c430f401f8c4e08fc12186710552182488a86252252191442e90750c1e19bc311822d224a17c40b68343225648c400f42a98bd2184200fd0f30552007c89343d7893a08b411f82430c1218a4311866f0ce214140d184ab04c2006c45c84a30f621b4c23e86130c62187c2e592b911b207bc1e883d7072d187e2f985f10c3d18c62f985f11d66107c88d861fa8d2) (ReplayFast.packedGroup 6 0xfdc84144b7a8d6106c05e44ab85ea21bc90c92f888eb10fc229909487870f0c2b143d7a4c21bd2017c02f07ad10860f08af287cb100422a911c87870f0c200845522750f0e89a842f22610efe16188a8857b1af425340ef9a2215da062d30b0de9025e1cb8731134d00be017840108ae3ac2017ceaf087e444a00ec081012e007413e8ee3005e12ac06282e30af64c5c2a08951273e3954154885901da03e473583e51d69031613e8097003a12ac0178caf057a03bc0229437018a09cc99b40ef84fa3b8c22c801d095600bc9918e5501da03e47358eb501de50dc2158c210386102422483be81df4fcc0e18c20812f007413e84ab005e3b8c97290b1045201142a08e5505c6116c07c8eb505d6305a017c27d003a00bc76c8ee3085e3baa017c02f07ee10fc8bb402fa306114c8b7401d84fa00bc00e85ab0b6500be00e9215001e51a426586510686107415e827d0782156c215802f078616c407784d9068e126c17580810c0617cc04b8317182d03be15e83c128d2132c00e827d005e156c2d8865107864854002834325ce1074077919708420bac0e281cb0b3a16ea210d2150ca209f4a3482bd0782132c00e802f0ab616c40778089184211640408ee28593014421582e70de6108435e893107620ee416481ca88430b9c0f68c870dad03be1e184b9276e0b9c3794089800a003c8c984df016d00be65784571c25009622d8c16803b03bc017862708ea108426292e721fe0af459d816d213a022400e87bf0f6612dc265855b085605c499b842520a63e44875883f004a183c2f881e9241a0c0c44f44b79676427425b854302e2414a262c301084300bc23a91632732421c32e802f22c6194407784c508420f0a262c02f22c64854a3480ef09b210ac26240ef805e11d413491630ca20d0c7f986530a0a1bac07791188cbb05c481e4269929a09a4002920d0be210ac21946279c4237a431386828ca703c48ad4475805e3b3c77583018c4e51a490a800508564db2017c6531d9e11d4215894908ea10ac2128ea10c2e15a474985670112156c2658caf057a4cdc72a92e7005e3aac00e87bf0f6607a418187431de64c5c1804475896e1504779816d08e9194e1fb86530cba09f425b8543209605c459d90968cbb159c3a38088896f483c39285f1096d194e1fb827d22b51906035934f24ca1902322c0f901e63be2320d0491f4a03b479046358c6a10bc22a90368c6b411c200903a8c53409420090268bc7178c73e46258d4a1fec1ed8a2a8bb714ac8ba85db01023b7a2edc241007e18a2295c52b0c4a09f42ed8455085e455a314d121100e03cc7fc462584fa18942958629085e4b8c318c74d231918a6312852b25c61d348c046258a5609f4106c20d1dbe0fdc8ba452ba2fa14ac778843f04fa4622295d17d04fa46242009169007e4b8c8c88807201214ac11e874f229114ae8c480f32259146628c852b08ae10fc8ab45dd8bba448a311c453085e39f230fcd11072d1226679848919e6081c1bf46018c02280230ecc550b920592309c42b28d1184616180b48c130b0c8ef460182a2052c4e244378a6210da2ffc2c30195118623085ff08aa10048bd45ffa2aa10bc8b345e9a22a445c21791128b7f16fc82445e5885e42122f0cf331e6e100479a45df9d1e3a2c22a8e908bbb446c209911488c3461c23091728bb745d48c4841322c1172e87c841321ed171e02e8889209d1706113837a8b7f411420990388b7b11cc1cb45bb816e02f404985788b532bf40518a1288c70a840c891b688231044409881d0f4a1e8c231459b912e13d460f458b8496093c1708fc48b070e1c38681e68b0316042c18f8d01ea3b9a2c1c0fb01f2395a2c0cf61225203dc75b42519e1a400407b8e6c80b3094402c43e787ce01620a1c14300b10aa615480588af7478c02c44e789ce0162268c4d100b10c461888058836306c402c410b821601622bcd06100b115de870805884eb09d402c42bb85760162183c30700b109a613480588ae7257402c4291852201622acccdb00b114e65e98058856b0ad402c43298652016228ed46f00b1145646a80588a27431c02c43bb8776016227fd2cb00b113ee8f380588997176c02c44ad8aee0162222c5bb00b1109e2ee80588383070402c41c383860162210c4ff00b10f4e27d80588783179402c42d98b820162161c5bf00b10a862de805884e7178402c425d9a9244ba122d09b20ee03cc7dc42238446091477484551de1091603084572311088e8b48ed307ee4582106c42f08a63ba20f8c75b0eae467a04dc5b10842362a04bc45b254101b602c806d0b82248c104820b012e111404d85db03e24e843018759041a15cc496813e841b01643ac86030bb611141ee85c128de24b405741f180b2026c04b90c700da082c49183dd0ae6083435e8c55015e04fca37409b80b2025c222806d07ba026c4208223044217a421383d281370164036809701360704104816904160f740578059218e07c4106c20d06a24d4411188d904e507c628f82ff0e1204642a286bc8137082439c409780b201b41058209124607141ee82550382062c4a28397012e026c2d385a9078a0b0c4b6851d0a25026e02c81c1038a0b640368209041a082c49183dd0b82026c99c87631865026e02c8397128a0f742e0818b013605a48f985db28de30cc3ab84ac8137))) (q (ReplayFast.packedGroup 6 0x2fdc5d4421388e2071c256808108560fc42ec81e505d6319c09185b716962fac30d8baf071a060a0f2c4711382145c51b847104fa10ac51784ad0586144c0e3946b096e2e5c0f28a23029e084a28bc47104fa28c43948cfb0cba28bc35f8445146e2834151946b0a2612dc194938703ca053c483445788ae31aa23bca8b183233ec60d4471838a308413e81c11516064c289840723262bd40f28c0d0d12029c2388313085612b42a884f701023b2c9f58f7488e30fc4394814d061a190c3d385930b0e41ba22bcc6719f62ada21fc7fb171110861c9848887ef070c0b443b387660fdc7f7841f1fe90fde21f84571fd90ece7338e650802398a192c3b319450c3e18789cd014628b2187c9cd16310c2628d85170afd0a7628981ef129e0e5a146c55f02cd08062158924821f0a340878d7283fb05445424139853a2aa421040bf808204e405f408f84fa426c02a8e95090a11e484490930c7a023c30c8f3a811f09f484d80551d2a11e4849863d090a422430a80650072023c01081fd08a241b442682210da641c43c182a523a507f60fe90930c7a185c02a8e95090a422401b864908a2186424e884f109a3cec3d992750946080413092d71f7107f623b847108f2428484d8e9500ab0fdc25681fd20da185c02a8451115e18fc18741fd80f607f43a690a680ab01ec02a906d03fa03c41848fb8861f41c42679092861303dc07d8f3b20ee010c0478289016e229c0e281c101c60b846194055909e1ecc1fb847f00f6185c01481e9060603dc79d8fbf202e0c24187907f214e3a540fe906d0c2e0fdc07d907708120e5c1a2822520e2015419241fd9d2a198c0fe823101f641da0fed0a107ee11fc83f8177202e0cdc7df80f71e75039e4fd80e7107228540fe86bf0af60dc43888a130cc2076a080c50f0b6e048c223852d10621e5c3d1817b0d9e05445718bcd014a137c5e140ed99de11fc32340db838e12b423c8485091e11fc06d894507161a1c3a980ed1efe3ddc08085590c1e3d74079868f1e11040611982271e8e3d4c92a864b02021efc27a883325b103b6256847f091e11e40e386870ea603b434d82e1044e1a2c7fb89730d191a6e07680f9128a036c2ac8fdd0d1e183e108860e8d1f3484346806d12e51a2e34384ad01da11fc2428753128a071c24782e1044e1a3c3458ff08d1f089c11982e10d0e12b4076847f091e071c3a9838b01b61a344b9808b1faa23448dc92548d1b25141aa851d0d7a1d3c59c8449200d1a2e4b9884516721472343c4ad019a48f40e38479091e11fc3a980db22da1a1c35e874f230d1a1e06d9193114e0f843498355273e3e7405a90950a9a4622342c085185d1a0e0f586c70e6919f62728fe08cf313842758fe28ceb038c4a58fad1fc6273c27a8a788ce3515c3e9466b9e421d3479346659fca1d347f446358c6a3e8a32fd30314e519761f88db906190c7618e813c8ca33a447da80f1212918d672d80f71df1037630180dd24660ea4306460f841225ea305d1df05c64e1c6b244db8542136a2cfc45b034e1dd2288c4a7286e12a6254851108a610bc77345119dba0fdc8b944f183d2488422844a192ae03b407b8e6e883711640a0439b87861d3c23042d592960942168c01505ae1d3c3a4801b094e479428c41418282079416a839b181a116c29182d118410e6e0e18aa508b6029442b879d156e20b419484ad0e16358c55842d582820b5460681c315490b5622d859f0282070c23f801885a3183c2cd8513095a03342e88c0d18320b4430541e58282183c4e081c314190656288857a828306a430781c7032a050422d8c52828307940ca859b028212b4009414185d60fc42a387a70f521e6c3f58c53099a05041cd8baf0fba186c5f541e5832a183c51b41958c1e065450c84ad146233ec23f8a2e832b0b0c2cd841b07e20654587845b095a2c7425081df16361fec56c41958b360b0c307841b029e0f5427883cd03ca349420b8395032a1e643d2830d236a2f945ed84ad08b50656266819502422e7a0f2c2c3096e106c0a783d505d606a4071834700f6079420b814283cb0f3467581e50f4e0b543cd84cd16c1183e31a84ad038a183a31ac1c50626303422d863503822a2a31accfb0b3f11fc60c459b8ca6167c2cd8a348b3f194c114859f095a31a22cfc8970b72194c3288635156a12841f88c6528da167a329c4f5112d194644b84f518e1166e0e2859a8c6b070c2cd40c5847a01ac06245b3884e06f214dc23d05361bda23ac4750b65189e230830f0a09111e287812310ae16dc22345dfa1a201422abc9f717ea052c55f45278aae177c29390808c47228c0b481c10181183e22d8c0c8bcb427c21790988b6716cc746447588ea42341fb908a8bc701ac0d2886f1369177e22a84012119165658b85948b9b40e473e841f2089149e2f2855687a309bc14cc08108b209f476a4255a0b642940b88ef68473038c09483f505320b6c12a85270c9a006c6d78293247e4fcc0e292a3111a08e49fe8825238d0a661e880e305b6095414c8239111916fe37b86f511ae14c432c8daf06ba1aea2d9ce91085e3a3a2d5c459184110d62f185ab208e10fc82442a985524fcc21a42a9a7e64a7406f912f055116ae2f1862307ee4112106c20d23123bc421f917c8ae70bac2b94563897a5082282c6350b7d13162ef85cd00c2) (q (ReplayFast.packedGroup 6 0x1ce4394852a806312041aa402589be1d5c9a780891aee13040c5816e803f09f437a84270afe07d400181c112fe0c540c682ad0a46040c13085130392007c011803b007a141422d80a5004a453c6fc81a31fea128c4a981b30f6e14f4293878b0c4e0524095402588b611da00fc27d038225fc18a88070062009423b40038006007c0e080c99aee013e1738274803f0ab400f81c680633fdc7fa84551fd9007e2038003269e01940a0827d00ce149c034804f055a15fc08181f5003e04dc28281090b56453c7fa90f902a200d406a80c903a2154a00fc4070382000c9a780650282019c034804f093a0ab413e857f0a4607d408f83450b56453c8b68ff521f2185406a894b03fe0b8467987bf046e20cc00f808a80070ab413e81f509b20c54352800303823364018411f84fa033e4a28397078500c613e85ab1fea252c07582e12235000e0a0827d09b21a940fa8315093a0ab42bf8523038e16ac8a7916d0c2a00c421487fd100a1b4c3bc843908ea49bc921882b007a14140458ff5039e07a406780c9023e000a23ac3fb068a09f429385b3259a25f410485ca88731ce43a3852a855b09f408181f505d613140e188d7026a149c1568275038a35dc18a8cd908420c460a681511496028c4dd42ad820609f40e181350a4e07d415681c512fd0ab60a6815104fa0bac46b86f7098a071418881c9062a0ab447580a513750c460e2851306521a7c15684650e523e12081c1f504fa0c4c06680130a5a25fc28983d502060c4418acf7d1efe11547b941f584fa10f40fa861904de0c4c066801312fe0bac28983d50386040c1888f5f0e7205a42bf85e1062a273c334845b0a561d1c7c344139f0e104c7ba41f583ea15fc334826f062b111400983151a5610de0668329002507d60fa843588b205020fac60d087a09f42bf80150a8610d43078ee10c3210e40b8824f049211d40fa84368c1f10f4307461984de14b2307c27d0afe00542a0874d0951183617580cd04df09bc0a045d59ce63a640b98e828b8709f43d886d324aa2772200c40109c210bc8b2454983b20c246a585488b2b1a942e1458981a6267a2afc1c30c364b42296c0cd28d6004a28bcf951e7215347bf45078a9a1f142718fea853f0a7c839405d9112017481544a192ae128478780f11cb113de1a986f6898b09f4151449184fa1752238c2b5038d115e202872287132e4c5dc814d03521a44556865f0cba1ea435f91dd054619cc2c481408473020484a81351dc103460e28bb501a22ee40e18cfb14e503462ca813d038629cc25680d1166e17641f88b4b20ce2e0a068c1c314e609f415280d10282038c22c8fa2846b4a7411c944c8393225c60b82eb071208d40e484570499072660b82eb04fa0e2437b82a3046a072410f824f08af0e541c98ba717c6070c39e8aae843f0a44317821f2866216c95643898ce6072211ac1c90ce6305c17589a104fa0a8c37b8389046a18ac956845725aa1c6c3ac8293165d115e23f81c887131c9c60b81c304fa0a8c35f8aaf07e217643b588750f5a4a9c0a04235982e0bac13e86f70546072423f81c5046a04f41ca8bf70c360e243f492ac846b305c0e4847f04fa071422b8185046a2e8222bc2a7017a06141c48ba0811f023c85040ab83d602aa11ac2eb072a263422b41c9982e08d40e48263838633620e4c23504fa305c17581c90856257c0e2897f04c60e5419291af02f2115e17583cf08160ec435c8c3f04764abc1514263838a25fc175813d1742098c22b86630c821914314445785d6071415185050cae11c2131cf1f1f4603ac8144235982e09f40e481c5085608d41ca8ba1027a020420d8e7c846b098c334827d182e0bac0e4842b12be0714040823506860b4211ac347054e02f411a88cd1741098e13e8c1705d60724215895f038a00542b38263182e0e54564813d174206120e4c27d182e072417581c30026115c0e2897f19b2050420d826f08f73df47fa847781d6446a22bcc17002609f410981c985d6072423b886b122206940e2845688ef21bc17582a30cae12446d681c3049a13141c989ce839321bc21c843703922812238d0e90dc642ec22bcc99068d10fe00d850487a33fec7f784131fe9084e1e8814083cb185c6a141df8c5611920a7c2e30af6141a0a1c2c31231050613e847103be10ac2568143078207942898213028224640a780bd09ee3dd2109c1df095a02040f28471028610ac8618e03078e084c50687d31831084e1c68b8883cb30840a1c1c30285077e0a181c308e2033450681df183230840ea851317122bd41b886cf0e16340a0efc47f0102308428987fb15ea2e241c6812108f5050e0a18ab70286077c54584710586144ca3584b707aa05040a784170a2d077e0a181e508e209f421584ad00322adc16181c728d612dc5cb859f1549050e1f881e50426050c22b8013184211fc0a681df05d602045d7871d0c360e2c5f5414384260fc40f28143019a077c21f84768287144c1618757042611c4175946b096e0ca428a83d5134205040a7869f04e6050c23f851707e6186c39086ff05fa0a3a28bc27d0e721f3c7c741438a2a1a4ca3582eb13420f5419487570afe020429e860d111e105c4ca8bf30285084e0f2847104fa10ac256808104260b0c28981c728d612dc1ea8141029e39444478179082e3c7c0a181210246) (ReplayFast.packedGroup 6 0x16dc12980a31a8902fe348861b038602fc0098a3f157e1fec2ec88eb0b4a31cc2a58b2a817f070c05f80cb0ff62b1c0a683f1061a291c32187a711d6161c3cd939b1665032e51d8abb07e20c340a688eb0f4e190c593879b040502fe67d89c9015223ac1e68a54807b1a445fa88870ba22ff40e187fb13ee00f45f740a9914a358a01dc7530e9e032c01d8749070a1ce456f80a9071a30b45c980dd02422a5405f8cfb03ea11fc613412185ea30b41fd81c1142a048423f91e5184e263c6b181230b6e2bfc41887a3289104860fa808109563b5c01892e322f5037617a8c2d270e19cc0fa8081017e0fec29284ab1dba4dc42c840bf952a0534097830c8153032c39c87530e9e00ec13e82eb03860e3430d838914e500ee0548515065200ec9c384c481530e1406e838d015219cc23f812b26fa196c13e86fd1f921bd406a875d15be1c8439c8757028204848b68dfb22f2139405f8ff68243050413e86fd1f921bd406a875d15be1c8439c87570242461470684eb017e3fea090c14109c61384090412b914e0dc409e84f320a9048656f87390eae09f437e80d51f921c843ae86f5200a388c05fc2b706b62e6407140a983ea1ce428982c304fa15fc3fd8b8715a6040c45382e30aee27b43498861015245ec7c189a701da02fc66441038a824df49c3865b00050376352814701ab1bf413e8fc9270e1bb2065c7530e920374081874f071603544a290c3032a2f0c33480ca8207144c13e838503860baca3583d50716071420580bd07e60fdc4ff8f8f1f2a3cec7b189cf2512123c22d40dd81ba040c009838b071a070c17580d10c362a1467d8bf0820703743a78749070a0e2c1c68bcd172630b461383690ba22d541f781030382320c50a811f828a00f2081cb591529037606e8103182e09f43a4875308fe07d4040845b231245d40d28ee881bb1d241c281c305d6047c1f9840b0752359423f827d03ea486409a80dc823f0e2c00981c30e9e1d243a983f7150a053485090a708fe15140fa9017212605dc0d28e9482070e341c587490ea60e145e68b9308fe020408186690a561fc4778410383ea0be413e86fb02060dfc91b944f07f604d476f410383ea09f4107886f269e03762ed851881ab09f41c683850586035486186a5028e101c7018b8d13da0ea41d38d650ba20dec0a28211007a2e2c38a89cb092e465c2ca826f04e2176a06ac38d070a03540658b8718221fec0ca8c0f042233ec91b83fb151103561c2867301aa0efc161827d0afe19a44e580dd0d260f9c3058541289e146206ac8ff034a0efc13e86730cd209040fa89cb1c1206c468040cb8a260b0c3ab827d23224624065847f08b5032e2bf80cb214205cc82b844104f2067c15340cb84e638a422580cb1de205dc82b9319088209e2065c48504f200e46d540b587161d4c05a8945179a2f2c16184ad21861fec0ca857b04fa18944b38bc30cd2116c8ac40b5871a1d243a9838501961a446198757058615ec1ed80d50e660f2405a867f06b6071c265818b0aba16c206ac36916a6040c0e080d4820712b43fd8c251426048c1b8857b0c56040c29590570ad24f0c0df4103833a058c06aca9328ea307a065c38d0e920e14215810317162e4c25685130196035408f86890d4a5084373937b170e00b40d3810b09e604f41d2411f8586464c8ef89ed078e35943f9814502c61e646a38a66819712b413e82c308561cc4399856703b6464c18b80cb029e13cc21f4103895a0e143a781030e66065408f873104fa10ac2b3856b0256507c090412b82061ccc0ca83850e9e047c13e826d0ace10ac0958460820712b413e8749070a03543348103032a02042d58ee882430484254412ba3ca17cc6cf412184fa118469d8425042e089c47e411f84fa10ac3398c8d0ace15ac08f823b045e23f208fc2d1286a1442081c22f04761634921837e81ab0e14256852b0ad24b82044c3fb02a6320a01ec8bf1ac50076018803d011209f4139857f088a29242a08535019a071c0c588a70b622a540a6801d0c5a0d74359401d803a04d484b4089807a09cc524857f0062150406681c70452062c453843104ba2a5400e814d026a4274217908e807b09f42bf80310a821a241718a95007a1d342548089085e033409a814d212102262bf80310a8209f434482e3007a1d342548a9522e6033409a814d0bc900f62bf80310a821a24171827d007a2a54066814d047100f62bf80310a821a24302403b8cf6077a018c27d0005007e2f483e50bb9000e00a8003026a149c00f81f5055a10d48b68d87002a1d4c3a3874d078614ac230823d07221bf437b86f5030e19540ed401f802a000c09a8527003e03340a68a92803f007c001857f002a04d41c98527078605cc28285450735007e001801518ea155c29340038386005400181c112fe00c40fa831509d20054173801e8063070c00a81c112fe08a40128897014a284a012c4130629000e2bf8015000600940e081c30062149c921850518661fec01d4031804a00c41fd8427038600540e08003028a06f4032880726e2141424f8209192e00ee3488121142500c6012857f0386005400180cf0ff630ca012c015000615fc09a8527004a033421b85450a0a05cc1e183930aad009600a81350a4e000c0a68ac7002a04d429382730afe009401881c706520c1c0b983c30726))))) (q (q (q (ReplayFast.packedGroup 6 0xb84111407784e615fc1e0842504fa44bc36e9421000a0474a3b80768447148c1d282eb0df2077e139827d078215fc0ef86d70be64ee4219936d008a16620efc5f103be4db402284da841b013c291842504920b84340827d1b0a1b7436b8b2f0be2195418b820d28221d04254404f84e60c1c291827d002a0f042bf855b00c216bc11190bb0dc64ee4a3c804f289a1364186c6dd068d088e13e80150a4615fc2b382230e8e1da48c24061802a01847078e0d0ac101861868561194a01846f0430d994e01846f143078a460c1c2898407114e464c2bf810b0d2602d450d82bb84e61d5c16c818b0ac24d94496888125ce001c1b28354816b09f4203810b114e464c315857f073a144c1f081c505b20aec49b857d27d600441aa92fd016a0f0a183c1c500160c341838081184216ac65e80d30f52223c3c9809d02fe046c09382b51725017635e805c88971af42e34445887a141a062c24301890a6e121829a88870bac2af41cb84fa072a220c62109150ed613e85f682df0b0c1da406584fa25ea01ac03502dd018e0318064862f0b0c18b428d84fa257a08ac1150519048613e8120875b09f41d6443f84fa34ca21cc3d31359042e0c5810a820b0b84082443185421372217c27d0ccd10a61f8872c884f09f42984413862a2e5a200c27d11ad0fbe161876487cf050455a43e584fa1bca1e4c2a1232d0f1e18989c4877f050463443a584fa1bda1cdc27d0de90e660a08c64871b0504590438b82822fa21c4c14116d10d7e0a08a3486b70504638435385861f0a199c6ff06650d2626f8538865f111486b431585d6145413e83290e1e15043158693134e0d4c23f86f50856434c018431188b24692186c1c503822a52183c1c503820fc454a42f985c2038a0f5c27303160204215814108b207ac3ab894683d707d418981c5038209f417c8ed5026a1f0454a407184fa01c44888189089a1bb437a82e703d50be60e281c104fa2b3439287f117e616ac4a58e6685d3048ca0442d1948e31e438693cd0f3a20b41e580a90026225c14084ad034d07761c881dc857f04f41988370855b17e495d42a7a1460ad435e42a392860b52141c1e91f6506460c881b684f70f6c3ab84a506b5094e5058b4915e6094c14184e9079a09ec3e6877f1a8a35bc2f58c170ff62562141cd93169109d6279866a83c7321429785c50d21073e42b879d105a1e7c40c85b9096212cc20e8593024614bc3858371027a09f444840d98e7209d414181c50c02004c06c814b0bb20fc42ab827d05d6144ca3581cf13fe2ba44e78f8f1ec633d447840d9801610dc38581c50c02004c53f855704fa0baca3581cf139e03642dc839503c629b2141c73904ea07140a8814d1376002c0e8855704fa0bac289946b039e0c444e780d91f1e3d8c2dc839501f6060c532427584ea05a439c8409001641fa13ac73902d209f484d907701f60d22138c9b30332130c002898a832f1ca40cb426f8d7a0afa136cd7b02f9099e352857706be49a20adc27d095a056a0ccc27d0331097616c818b15be0d3a11cc0d304cd08a616c818b04fa1bb425d890305d2005403b844e842f399c76a84eb1dc9080e86e81a283ff0b640c5941f097e49a20fec27d0dd902e616c80b883d313d460b41df8be2193432b82ba83a305340fe41cf858612da0dfc5ad0b5e169c99b9445008a1eba0d2c085010600820cec5d3029a048c2db8dbb073202a464a87451531061e1fc88ee82df188423e4065a4ea1b4c325806482a70e4409e414f805a01da0a4ceb9205a05c483c4137865e0dc2097c31508020092095cf1f02e23cda077c3970e4203ba090c141024244e433c9144824313f433e913c8207185c27840fd9a9e26dc14140cb8282307a032d32102a2110a020c4e5028100f6020945f016d00ee032853a803b500c52d4003807a10ac06680cb18660b0c52480fd0242040c3b9857705c6007400183df0a6a00ea090c42b02421fc4295412188561d1c3a091870a824e0401840fd8016090c0cd8729228d032e040803d0196047c07e8ee0823f10ac3a3874d1dd2040c77340cb810200f461982c3149215fc08f80fd1dc2032c3a3839d1dd2071c2ae803b029d047e6198081007a15fc33680cb01fb48c40cd80d19dca1da477440cb9dc200543a38567044500f622c8c1e807718b4213818d0b620d7462d400b807600f42158749070a032c0e282eb03860c94068838b071a002c5c180fd17ee2d12005c27d038a10ac16184ad28d60ca425b846700162df44f5859f16f5002e28a869f0d260ca40ca8711134e09f41518655001614aa07ecb83150a281c5f885d919f216dc28187a715de1e6c52091ae81a30e1417583f30c36102c1ea838d01a100f601d803d016a02fe1c5838d110e2ff434881c30ff62fdc5418bef1686176409185b719f2140c3d380bf15d9032e05a803a807b00ec05a81c3038a0e34348861b05a600f456389c90a2a1fec47585a50d122aec0658a54807b0e34348861b038a1d2401e85a528ea28d205fc4df0f364c9444b403d871a1a4430d82d30e9223ac2d28cf928ea1e9c3cd8b2101460f346b7817701f900ee05f803d007603761c58bca817f00ec01e8c330e9e1d241c282cf185617443fd8371184a1c4405f8cfb152502fe61581c10112047c509403d80761d3c3a4838b071a00f40e280be8197) (ReplayFast.packedGroup 6 0x9f4059866910ba0d0c0de83a707f602d46138513032a380c05e8397128a0bbc4ea40b58c2602ce13980a1038e00e41cd86570dc651840de83fd00c9028601c80b3080e464c085869301420e6a059c1eb005e309a050c1eb0afe144c20388a7016a439c15d4039810200bc17582e10072071c0f5890d00320b4c188839880d70bac17384e8809f0b8417582e704a500e617580390afe013c035938124c207f403b827d0102047c770406b84e6013c01c82eb03ea0b8413e803125be4ddc035823d046625f401f833f24de06f41d383fb0aee25142d5913880d700e40fa806185320502027c03903ea05041209469053100e60e082eb05ce09f402780bd289a35dc150806b0072485485d81fd097601dc030403984fa00e400a406b84e60704173804f289a35dc21582eb0df20b84a2181bf19de077c0fe404f8856013c0e080a102da0504017827d08b202cc26c80970dce01ac7c387471f1d02ce0a0845902da2cec173802f04fa0e1c0408f8f1ca205e4932823d0e8e1352050c273009e09a404b814103820bac37c82e1005e09f4180855b1b0a01ac0fe845919be0d72027c14103820b9c02780a104021164017827d0102394421583868143050402782e104fa02cc12086e1085650dc24f8459014102ce0a0804f03820bac13e842b084a11640598f871efa114c7288179069a0a6c78f833f09e502ce04b81c1005e10ac035c2e100d6027e3528147218607f49cf86d680d70bac1738d511429013e0e082eb05ce00bc13e804f09b210ac37386a50dba28546a8812e809f0b9c017827d08b210ac0278241070e0092027c2e7005e09f41c38264805f09f4027806b013e00bc1208039847e002c16b402f8166027c035804f0cd20c1c291827d0782032408485a7092e05044d3802f09b20f9401c814f038e51ac11a86d707662fdc2c482bc829f09cc36b805302c64f9201cc06b019209f401784d9009e19a405983c1021212641838243047635dc01c929f2676081425781c6805f050422c80c90d521a94183802f142a02040058670805f013c36c809f005e090c131811d80160482017c1c3023a0324027866900d602cc1e081090db2130435281410932027c183852304fa00bc0a7821709a2037c2b7853f27862b242e68529094d053e13e809f083e06ea08ec0c9009e19a403580b30782042436c84c10d4a050404f827d229e44548ae8f7509d63fbc08e80f51d95047603583070a4609f40bc8263041a40e2084c27304fa15e4344814e819309cc1e080b300d6013c334866f1b5e09f40a08459019204243448def005a16c428d855d03b607240d3915d0ed24582084c2730192050422c83c1016601ac02786690cde36bc183852304fa268404085b10aca146c18b81c9034e3b2c0bc824312fe275c0f040c984e60f0413e85a70b5e04241f293b912a612e4064849a821309f49b2899511020326003800f010e0d1a059c5230afd027e291857f0166013c33483070a4609f40a0921521d24e641a184592786326404f8c9e816701ac027830704fa485405984d907925134289866906864b9c337827d02da0b22059c307009e4854002800f0cd20d0c874827d0dce1aa405b834680d7013c2919437000a4854035409f847e0d1a035c523009e42c418394372886025c4d3806b013e071c0d9814103a609f422c83470dc202860408216813f001400481c30826110c0b3856b0d7a1872035c04f0a46510ca1b800503a609f403582eb03860aa41a3406b8a46013c858944300d6025e13e84970d2a136a035c2730a46013ca1b8049084a19a44d3806b012e0cfc0c086ff0ae215fa04bc523009e0504a1b8005000e510c0e9827d047e08b404b80e1068d025e291804f216250dc05980490046510c0e98425060e0a9413e84590102068c13e8e8f1ca239f476a8ea91d660424050826b013e1aba035c04f134e0c1c0e3852300d608b41cb83fb05fa0e0c04b857e80d709cc18381c70a46013ca1b806b128a0fec17e81bd0da2127a035c523009e50dca2181d304fa07cc0eb82e1093d013e13983070a46013c0bc806b084a24941a6846f007e49bc9b6912f010e201c2f885f30ae600440e387130b661b5c1fd89bf072e2514090406b82820c1c291804f02f209f422c806b0a0a412433b874720a101ae183804f019225fc0a084590a46049c157822305861d5c2bf81e721d201ac08e85fb010e1be4003821a83cf09f401281e700160f0c1ca84e88447032418382af0446013c4bf814108b2148c13e941121d20c3c01242af84460c1c02780c912fe148c0bc851305ba1af496a81ed07b20832111c0c90246049c183804f12fe050422c852302f209f411182e70a2611cc5d085a3034e457a111c52304fa05040648459060e013c4bf81791122079c1b8830e81930c1c291804f04fa032426c86a50d52088c87486770cae504426283070a46013c0bc807b04fa285403b820d28ae413c82887450fa5088e13e8307009e032426c86a50282148c0bc8505041a13140e18cd904461af422c84610b120f42111c2eb072a2fdc1e7840b165e231a106c1231429047687384c4809f10d4027407788361a942d5404f8a4609f40278077073613140fe82e10df20cbc89785630282127c2bf8081194e158410b4077809e148c03b85630d0208341d28659055d01de2918077074a)) (q (ReplayFast.packedGroup 6 0xb84173802b017a07046c8819f004a0bac066802f006e053401a403783820bac00f867304fa2a54328801f0ce609f401b81711f4a03c482440379916007c339827d1dc239a40208eec806b007c339827d0ca100be01582e7017a067c0e0802505d603341e0801f08fe00bc31b863b0c7200d432e8a94806b229c645937d04a900be17082e7017a07046c8819f05d603340178037029a006401a814902ea05cc73c403582a2007c30a8451109e213436992cd008605cc0b880351d4608742ea404385d6053405a403784fa0b9c05e819f193e007c339801505c207046c880370c2a114442780431ce203c47cd404384e60b9c05e82e103823644a2293b705d61be400f803510f202cc02180bb012616c4a0d91ec806f3a2c83c8177202100be13e8385046200bc01b90831d1603c47d7403785d6007c30a8451109e20cc0598037006a117c16580b5816a2a52059c27d03463a0c0788fa8805f08c411282eb003e05340a88019152a02d40b88127024a040c74d8e970c2a135c966402b805e02cc012801f08fe19cc13e80c5038201ac00580c9019e3cc479c8f371e66390c11282310c2a00ac7968f2b0c7e114432481030882041c1ac40cf803e11fc33980cf1ca63dac0b882bf1e41033e17580cd02a2007c339827d002a03ac3a3874d019e114430a8f7b28ba3de2067c2e10c6e18fc0ca80cf027a089478a81711c8d03ae170884f109a1ecc36992cd019e08941188e471e7a05c40f281071e29033e7258f4d02e23f141088f19032a04f2064c01f0ce6089c11e84791e9a3dac7b28f311ece192c30a806309a50316139875705d6033437c83c1003e071c00c8355114e322c08d83330b6202d411e84790106484408e40b585d6071c453870b003e19cc13e8015087a2a242e887290b6a153c4a0935a8167009417580cd03520fc40e383550236002ca03402f804a0b84173801f0ce600bc341803900ef2cbc0fe4071823601861658a94805f0bac01781c1152a0b9c00f847f00c24bb401282eb019a174c0a683f1035e1ea40e48793003e19cc13e81fb001609e484d805502f9018601781c1004a0bac066801f08fe19cc13e81c900162a5407e81e1029a1d1c3a682a7214d00e600f86730d063f240fe402f804a0bac0e3802f07f616cc175806b142a0bac173945701860b4c00f847f0ce609f40e48db500f600540c481fd25da00e43a087471f2500e600f867304fa09e43a68f98805f007c01282eb019a0b8423f893b142a002c5e688c502a20ba46134025895a007e139827d0072018403b801f054210fc038842b004a23ac20b839307e6186c29b83a9075e1af42e4802f16723594108855d0bbd00be150856b0aca0dec24b840c804b00bc03b806100e210ac0e180190102002c012871c80e302cc03080710282070c09a8077002607d413e80b503a2116484540b584e602cc030801f038604d42bf82a1038a00e44758417072622ec6bb83af187a359404b806904224df40e593710a9102ce03081f5007207140e1827d016623ac20b839307e60ea405a92190656032205ac061016600e41c98077002630f443782128167018403b801303ea070c01c827d02d2074404082191d1a24441eb401f80ee01840e2801f017a23ac0e18a43193205940e4897f04fa020422d8e8f0166074400940b380c2071400f80bd11d6070c03b802f08560064012c14b17e1007e03b803904fa007c21581f5004a0d1c0e4845b08f601c601c827d018a178a012c27d003e01dc21581f5007201c4064826300c1007e03081c3003e33640308081005e01dc0e2827d0392116c72880a51479007e01c828d00ee09f41a381c908b602cc1cd90d3003e009407583d0816709f401c834704860286005837480ef09cc03081c5038600e4017827d0586144ca358315096e145419480190d121a4c0168077134e49a41c38141083626540698f0680ef00e4030839b0a2a104ca35827d083601dc9b28007001e42ec043801480ef09cc01c80610a2a1a2401683150afe1a7c19481c5058612dc209946b0a261d5c2b0926925d2079a030c273007209f437c83c1016601841cd83a500ee1d5c34f86a5016a005405089530b620c24176897c8143018405980b50062028401c83a500ee1a9428980bd038e09f418280cf0606106c0f340b584e600e403083a500ee1a943ab840107821be40a1921d0a6a179a03bc273007201841d280b3005e09f405a81f50afe00c403b85351a96050422c8df880ef0184059802f00ee02d401881f504fa0724040845b284a3b5205ac42b184d01de01c8061074a02cc050827d0c5a1a84351801512fe07244e6845b0049018605980b5085607d4030827d016a10ac0fa80b301421be401c81090a2606c407c80bd07ca01dc2748f7c8213090c13e80b5085607d405985ab001644e207cc1b10d4a0f92064c0811daa3ac407c8e4e816b09cc334866f1b5e02cc1e080a1038e1be401c802f0afe309c05a81b3019204240ed899527d90426139831705c60f944a99268819309cc3528147127a0c5a05ac669005e19bc05081c70afe309c0ca80b3007209f41828397128a048436c8609062e0e9c301851b0b66051405a814f04ad02d60598669005e02840e3857f184e06541828397128a048436c8513007209f414680bd05ae08ec09c40b384e602840e38039005e) (q (ReplayFast.packedGroup 6 0x36bc2ac8689005a0f0401180270b62147c38992690d4a0094296827d09f600549e2808316e202c40e380d903a242343a19090804f09cc00f8105001a156435283a10ce60e6c23f827d0b4e130424c84bd002a020c0d28c5505fe1af408c8bf706d202e41588905038e091c1fe82c50379008e139801f001a156435280250a5a10fc344802d0ce610041cd83c108fe09f439c865500aa0d3c28483f9117608243688499097a325c1c28141002a01ec0d2815d023604f40bf81c10f1e328454a400d804e0d1400f800d090a11ac23f8673004600a47468e910c7a00d42618e830c2e114442686d324aa3a1411287531d1100d600f8673001a121401180291d2211ac746827d1d1e0b84216814109c6397407181a9008500a61398023003e0034235802505d6033437c82e105ce11fc13e80292116356c022804b01ee03c479a8fb1266e33dc28681c103fe00d484883f100af1d04321404b803e11fc339814721860ae404f404584fa422c17380f701e23cd49f78fb08053008c00f800d08fe19cc13e8029008a130c2a881c900fe012c07b80a7212a068c40d9221115d012e01481c105c2038c00f847f004a0bac066800d004600a402285510392070401a83f1191e1eac3be85d304fa012c79b80f11df5012e00f867301da07f4024c6bf10020502022c27305d6070401a801f0ce6101c02282f90282034c77d8fb503fe1d347db404585c209f407480f7197100a60118027003e003424282eb05c20b9c23f867304fa071c02d8cf70052025c04f91d3142a4a3402280f70146404c0ee8c9e808b3c440bb83ed07223cc2014c057003e19cc13e84c300d63cac79c8f37005222bc31e884d020649d4181845d027a13d45d08f108047009c00f800d08d6009417580cd05ce11fc0a680350382016c67b802302e205d4022804b098601ac0318049027a054c21d85f50111018e0ba8171003e19cc7898f211e3222bc112884d00c63c52025c02505d60334006801f08d6009c23f814d006a070402d802302e205d4022854d05ce33dc24282e10ce6025c04f8cc10282474c946804b01ee138479480551e49012e37c827d193e414469e839107c60d8a022c2e719ee0b8400f847f04fa01148e9928d01ee4112022cf1d02a63d9a011c01f08fe0bac0068025019a053401a8023008900d60e3803515290116006801f096a009c242846b05ce070402d8cf71c9e01ac21680438e8e010a011c02505d603340a6801f001a121423f86730a9a010c2168049008a008c0378e53038201aa021c027003e003424282eb05c20b9c23f867300ee010c0e0805b257e3964025806a8087007c23f81c700862a5203bc00d05d6009400f847f15be10ec03b81c7080e2a5203bc01f001a11fc0128adf0876009c17082e70ce6070402d92bf0097025c04f82eb05ce2854a2b800b0119008e31e814d05d6007c011842d0092012c022806f038201ac7228e41141e040a037c1c706aa2a5202dc3fb0b6501565978fc8808750b48c94027804e007c23f802505d60034242801f0e720334339827d118a2f140a8930f2142015484d402780160094006841d05d603342878101004e28540e08a9507d22f32013c00d003e11fc0138035880e1542013c02505d60334006801f0e72002c20e810108d619cc394803501ce009a01ac01f004a1ce4006848505d611fc2bd85ff072e016a013c01f0ce60bac1cb848505ce219c125841d020211ac170847f0dba33bc090806f23f24e7c01a8027142900d635288a70e5201ac7b8402b803e19cc047400d84e60bac170801f0056003427f84310dba126401a81c700ee06f4021823d08f2047203bc01f0ce609f401d80e080870bac01a800d004a01060e383fb0e7206e413e8039094100d6015800d0862126417382e11a2e16b400f84ff0d4a0bac37c847f0ce6070401a82a70d7a0ad409680b9066a24140d28c2907fd00d6015800d0382007c1758025019a13fc35286dd004e0ad408d8a95005f002c165402785c2070407182eb004e007c23f827d0545009e175801f047a11e406d8120801b00ac17582e105ce007c23f867304fa02740178497012612ec04f86d70c6e195c32a86592822005421c823d0466020c05b800d06fe07044a28026805f09cc04e802b004a0bac06686f905c20f0400f847f0ce609f42bc86dd0d2a0a1c35086a5005e17f43ac9269069e16c462a8707006a07040d080ad01c60f140d283ff04520dfc1c28027152a252c0a6900d1f6900d617082eb05ce00d201cc729019900be015827d0af21a9435082e105d60b9c00f847f0e3600bc01ac1c7289a00f49a182730dba0bac00f8673037a0ec41d383fb02660e5c4a2848d024211e42c5402f805609f42bc81d90c6e1a8400f847f0d4a1c6c04e8025078219cc0e081a1033e02b401a848d005e11e4a1d824b070a009a01ac27305ee04ca013c2e101c60504015849d004a0bac06682d312962a5400f8673029a00740d682cb1f6a3ebc0138648805f0b84015801f0d4a076436e802505d60334339827d002a089c0d286610e4e1ce44a593850a1a497c54a402b84e6009417580cd05c20b9c1e0801f08fe09f401580bd288a07040d0819f005e089c11e8233034a024c01a8d97008200e41bf89450ce9010617082e7003e19cc3638076806f09cc1de81aa806b09cc17b8338805f) (ReplayFast.packedGroup 6 0x1861ee800d075a009c00f867308020e6c2ac802508fe1474030808d0112119432a850903da0cea030c3dd0a3a046c0e080250a26004c01388eb041e023c1c28060811f0f7428e81c1004e23ac007800d003e11fc13e809312e6023c1ba4093803e19cc64091c103da24ba047c01f04fa036c0b0408d87ba007c339837f0722022428e848d1ace02ba044c01f0ce61a1409f4027804a009c2898063007200940098739005605445e6407f804a004c39c807f14ea00ae006827d0056091203fc0250051018e01285130026070c03b4027801e008c006801f0ab219cc1cd8a61001e008c00f8673001a0e6c2ac847f04fa1a7c13880271f8a42a400a40278046007c23f8673001a0e6c00785590d3e09c4012873904fa009c1d3857700c603341ff81c1037202f403f839705620c0c0ca8711026e18dc32b84f701163c6c041c10309d2145a03fc027001e018c1ff81c1037201e60068023017a0112031c023003e00342ac86890782009423f81c3038a036425b81971af227340a084f50822073c00c402784e6007c00685590d3e1d5c0078689005a19cc1cd83c1004a11fc13e80270b66018c0e284b706520f541a3840b034a0d9c1ca80991f2d018e13987570d1200b400f8673038e229c1f080631a42091c126871106460694290819080c70f844538757072e0c7c15883c5203e0d52013c023003e11fc339800d0736003c2ac869f04e21d5c344802d08020f040128cc112a60ed401b8085078a47a41ed83d502a9003e1398023001a007c2ac8689005a19cc200839b078210bc00782c7132a22d40138513032a1a7c0ed82671a420d3c1ea861e804f007c23f8025078200342ac8689005a008c0078995006e19cc1cd8401116a0b1c013838303de1a0a013c273004a004c00f847f078200342ac8689005a008c0078995006e19cc1cd8401116a030c013943f0492091c03d8085070a1c4c00e8a9500b3009403b8012804f007c339839b080222d4163842f0ab21a2401683ad050a0bc46d7824705260e5a007c273001a007c21780230ab21a24016867308020e6c1e08025004e11e40ad84cf001e1404126824909360004317834f0b620bb45b886ff0aee1b1c2ce8766804f01040068023004a009c28981ef00261ce40e8872900fd0106139889a80531ca40094027801a007c21780230ab21a2401683c104fa009c5b88059008206540ed8029128a0e5c882913901e63f82020c2730082008c00f8673001a10042ac827d0d7618b400a80850e2607440a0802304fa422c27a81c880b309cc006801f004e2dc4020842f004615643398401078211fc13e805925da1aec3168015010a1c4c0e8808880b32dc40a08689005a09f40ca81db005225141cb8445053d00a6139875707ea0ca41ea8028808309cc006801f00461564344802d0782009423f80cd086e004c1fa8bf703e21d74315872100531bfc859828e804f09cc006801f085e008c33984010ab2009439c86831176016c30381c68047003421f801f008210bc6d78063005210f41d085590d1200b4339840107360f04012847f0046009c01b8079058e025445a8059078a12141a5897080f309cc006801f0ab21a240168041020a0f04014843d0046009c93486730872018c38986a5004a14b403c8b7100424bac0e380d903a207ea020c27300c600a421e801f001a1564012852d0d1200b4339840107360f0423f827d00aa1b5c59786590a42010400a80590106069424c8463006e13ec1db80b1070616cc0e380778e52036202cc01f0ce609f400a80590349018e014801f001a156435280250a5a19cc1cd847f0282018c32a86cb2822474c03b808983f601fe13e824480ef007c339827d0a9a01dc318918880ef153400f867309c640243a6900e80c709cc014843d003e00342ac843f0d1200b43398401078236bc02880650a3e16c401180268053003400f867307360094014865700c600448f6406384e6003421f801f0ce60e6c01486571b5e00940c484790ab21a9429683a10d1200b41e0827d00c6056c0a084cf000a173c124824d0e264fec1c2803517ee0e4426085b10a1a2a540e880d3047209b407d8fb280c7003400f86730736195c20086d6805309cc006801f074212742ac8689005a19cc200839b0782009423f827d0872008c0148041002a020c03181a5093213ec0588065165e04ec31b85210b6237e469c887f1bbe37f4019864880c71a9400f8673002e097c0318077040e091a03bc01f0ce609f400a807b0a5a0e1403b91d300fe070c1c9894b03a23ec203fca15007219c427c912080ef07140e0806f952a252c00e4063802e007c339827d002a020c21c8001046e08849fd837f00c602dc0e281c107fe2662031d1d3008b09f40504041803e00342ac83a10d1200b43398401004a11fc2428cef008a005c008825f00c60924126886706360e5405c804080c709cc00f85590d4a10fc1d08689005a19cc200839b04fa16fc28f8928808b007c23f800d0ab2121433980250736100402294770dad011613980011a96010e5978520806b007c339824d06960cb41ca8fc0805309cc011801f0ce610e4006843f07421564344802d07360f0423f842f020a36bc01385b10a3e1c4c014848519de00d4124824d10ce0cb45fb8470806b0b141058696805309cc00f867308720414006843f085e)))) (q (q (ReplayFast.packedGroup 6 0x17f43018b2f05fa47b403284bb002a0d3c11e85c0800309cc0068009038e0044012801f00460e8402f81590542001423f93190df219cc2908027073612ec0fe82d3006e16c435083af00021c6c1a080c6804f09cc0068009038e0044012801f00460e8402f8159000a2854a2b82a108fe4c6437c81450ce609f403a93b90872005436b85bb016e01eca0884c10dba118c2078037075e000427c834109e634ba011c27304fa003400f86730bf2001423f8025001228540089319038e06d40d986f9017a290c0e482e7075a05ac2dc855907360a1c14a82970ec20d4427b846d0a4218dc03d808b0282220412383c10b6207a41c28e0f1a7a060c01981028043003400f847f0ce609f46868623021a0304673804702a6343c00a4011800a0094009800d0012007c23f86730022188c08680c119ce04f402383910496131c1bb910d0045004600280250026002400f847f00221c2c0108023942a515c0548c268043007c23f800500225044012937d001a00240e381b304fa0b9c01c8f0f1f1e03cc7b14011801200441738473003e11fc339827480230014004800d028a007c23f800b001f2854a2b8c95184d002600f84ad003e0bac2ac8673098a070c002800d08fe0fdc23483930c3623ac7af8fcb0d7a348419583a906ee01cc32c8a9d03b20044886800b1edd0016006801f095a001417583d51ebe0fda002c513009613a40048005038e1be405e800b04e600340da801f095a1d5c161847f0ce63dac3a687471ede3dc439c83a301aa0dcc0af875d036d002600f8085000a007c256804b001a211428980bd000f09f400581d6800b007c256804b04fa00344228513017a00142ac857b00d608f49fb84a1003e19cc13e87471ca63c240788f86800b00340e381b5003e12b437c804b04fa211428980bd0eae11fc34486930012001c00288a3010a097c1b0834506de0e441b5831d078a1d74008830d003e0214339827d0736013c11884a1009a11ac0a084f50406085c7c38f7d0b8635340f24009838e002400681b5003e12b437c875708fe19cc13e80c1285a17e40b5836100420dbc1c8800f078a1d7400f847f09e6007c33981848023007c23f867312420612007c75705860eac04c82770aed002600681b50df2144c3ab8017001200440ac83970af60f6c349825f13550036139801f08fe19cc13e8025078200342ac839b08021a240168023001e005c00480110332009c521849b19fa005402c8237045600a48e98065165e022c31b85f10caa00ac3ab85130b62097c088811708ae3c6c06680ef0606020a015c273001a007c339802900ca003c8e98059002e1004011849b004e290c2ac8689005a0e6c1e0847f14c2504448485b1022200ac1c980628057071c02d85bc8053003c00f867304fa0034011847f001206640088025073633f400a805904561564013842f00aa01840e3804105820a743418187002605045218029005605444ff8bc309ea3e3a030c025003e11fc0068559001e009c2178055002601640e1839300ed01660078017003e19cc00684010046126c013839b0ab20f0423f8061085e015403781c71176018401383c1001a007c2ac867307361004011800f002e126c217847f00aa01bc02c81c680df09cc344802d003e19cc1fe8041058a091c000862f287e16c4028870705090186007802723a60184289807880c309cc0078017003e19cc00684010046126c2ac8689005a0f041cd80650cb2091c00085b10222474c244847f004e29840318ae1128a09ba02ac19503b604f428f9366804f09cc0068023003e003c0048011002e1564344802d0ce610041e080270eae144c1f094450a3a02e424d809a808707040e2801f04fa0d1c06d8374804f009c0128313038207140078011002e008c00f8673001a10041cd827d0282037c2448a9514ea034c14140278382071403f8025003e00342ac8023001e009ca2282950ce60e6c23f80090332010c0e0807b038a0e1418981ef00dd010e008801f0ce609f400a947723d9009e0068023003e11fc007800903320094339827d004e0ed41a34027838a003c008801701720e5c1c280250626008c00f847f00f608ac01381c107ba147408d82cb02fe00644cf81c90f2216d49394027804a0c4c0e081c5001a008c00f85590d063444038851c801f007c339800d073611fc2ac84010046003c0218055004e0184244839114c21b5c9cf88a680c301540e0800f01c50156013800f0046003400f85590d1200b4339839b0782009423f8061011a254c01b808f072608ac0e383fb00aa0e0a047c01f08fe00941e0800d0ab21a2401680230ce60e6c013808d12a600dc200808f038e0fec45a8378811f009c0118043003e023400685590ce610041cd8f5f0c360f54055408d803e19cc00684010736016c21081c680c3009c011801f0ce600341cd855904fa018402d81c707263d7c61e824f07aa087a030c2730046010c013800f001a007c2ac8689005a19cc1cd84010782009423f827d0312254c1da8291084e4ecc127836d0d7606541c988f5019a007c339827d017a16042c1874d0a2d010e1398027001e008c006801f0ab21a24016867307360f04012847f11d601840e3805b12a6023448480430b610236011801f001a1564012867301da4fd41da4061804e007c00685590ce6018405782950b09) (q (ReplayFast.packedGroup 6 0xf2015c0050326022406981a902e23eb4172832a80433c0420481d6803b004c00a8005032606a4071923f27e60074256847f089204ec0e3802b01f603dc01082df1e5e05c478b40218352038c0028193038e0fd4094923f27e6005423f813b257e4a74285823509be0b6c01d802100b900ae0d480e3000a064c00e81c707ea04a491f93f3002a11fc09d84ad0892004c64f8409135203d409592bf253a142c11a84df007601dc010c0ed134500760d4808901c6002c002819300e2003443b80a508223da434481c70812101428a91bb00b20f341f88e2c8027002c00a8005011203fc006847f095a034c00e803900261f4c26f83cd006d005604481a908b2020401093f319b209f400a807300c6034200acee10e8e1d347748ee702da121c424801480430204044845901a6008413e8e6680430014040808901a6002c00e813108b2064c0d4827d1fc6090c0e38ffb07260e543a3874d0082400c800842b16d9007e66b8005800a0714044801f001a125403885550056017a00fc08901a60fc495387ab003e1f4426f86af0056017c6988020805700145fb906700521cf40234005801602240d48023000a011c0358d810f521e4c02a8574800b022406985d700120fc495387ab0f5a1df443a80050056015422c81cd05a6014c025804880ab12b423f808d0625012e8c98699114e0f843ab818b0112034c2eb86bf00960fbc277842906d2124c394939f09ce0c4a024c20907f2464c34c88a707c206a445e918b059a0ee412d91b307060c9c308864f04fe246a015c02701124a9c3d587892326229c31580d300e2003402a804901ae0acc33f802b05a622f2002c7570112137c0028071001a016c2b6408981120d7c0e280ca811b33ec02140898112002c23f842b01021c740a683be811302241cc808d01460e32046c00b0246215c3ce808d0f26023e256808102fd02362ec8cd70f321e949318db3033a2d948338be4811704a4445408986b6002c044806f06a60f7c34480cb001a0d242dc80a507120fc42c78cf905a61e9c3d48f5f0f361fac1c584cd0e56052c8df408989be0d6a042c1c30065000600082d0810700040f1405d8002017203fc001017d01e600080dc8007000400140778002112a03ac0010b5101ce000923080e30004329406f8002166a036c00102dd01ae00083ea80cb000416740638002066a030c0011111017e0008af880b7000468f405980022cca02bc0010b410156000917e80a70004513404f80020eea026c0010d69012e00086cc8093000435b40478002221a022c0011795010e0008c24808300045fa4039800231ca01bc001165500d60008abe80670004563402f80022a0a016c001152500ae0008b5280530004348402780022bf2012c00114a9008e0008a12804300044f4401f8002291a008c0011391003e00080e4801b000444b4009800230ca002c18b234e01b2000c01f095a003c000801f05c2002400881c1001a1564344802d07fa07e4002805f03660112007c01f00020b8400685590d1200b4004801107fa07e4217819508fe07045fb8145070a003a002c00d002206cc00480050002007c170842f06d20e440b1832126fa0852008c273000200245fb8005003e0b8421786730802156400681c7095a0ad40b4888104ba0da2004c01f001a004400484ad02d10026006800105c200443dd800904fa070c4a283970042008c00881c3072e2514006800105c21eec13e805306e9008e05e8374804300441cb8945003e002423f851304dd00460048001003e0b84339839b001a09f41048011038e06cc0b18159064201d412d815f034a10e4148824880230004104801f05c21564339839311d63482004c0050002007c1708559001a11fc33981c1001201b425686bd02d211a4224820927f614040898249258214740338a9d020a32ea002c00105c2003400f847f021a001409e8089038208241554005801a007c23f8005072212b43114005801a043400082e1003e11fc33980050182339c63e4005803e11fc006931900020b8433981c1095a3e74a298035049d000600f8001038a070425680cd00122a54008800d0002007c2568021001207040b4847f0046068401282f507220e7c6c48b2f0009009600081c5003e00240e08a9508fe003425688450282034c33986bd001619944a19369200e1d1c8074023801a000413e801f095a21140e2800903822a541f880cd0a8e1ea43c9814508fe0ad435e80250052009c02b82d4804300040e2801f0012070454a83f104fa12b406685470f521e4c0068845028a11fc339802100460ad435e8025004e190c014800b0e821d1c0be825101e2461a014c01f00f608f406d817c804f143c613402584fa010c64983468047000400481c9038a007c0e08a9507e212b406685470f561df42e9800d0ce632ec17380490735008600081c5003e00240e08a95095a0334008c11b005d002613e801f095a0704006847f0ce6144c203855107c232ec156851c800b09cc13e82d90382062c006801f0ce607f425d80ed0b6217e408a4001800a00240128001013a00340e381b3028a007c23f827d142a02946138c1702460e840109457081e01ec07486348003001401280130012007c23f8a15184e111c20e8273001a0044012801f00460e8402f82a104fa19cc2fc8009038e06d437c80010bea) (ReplayFast.packedGroup 5 0x6c24184fb09fe125c0264011800200ca006c0030afe150c0e1800d00c6106400a400d80060e54006400f8002000c0108331038612b4040800917ee002c02b800f1d850036004800b09210026001800d002212b4008847f0006004c39c83f3003a0f3c00485ed071e089c20540098006004c00e83cf0e720fcc0048d7508d2019c7ce836f002e063c0fb839f135608cc192401da73e0092009c0090006004c00a83f3003a008c6ba8f9d05f60e4c1bd8227044207dc40586bc804700740018009002600541f9841505721af49cf85150c56014417e837c803b11fc0084013895a0046004800300260b9411e8227048200441f98023246e0dfc6ca81350856007401386bd273e1454355804e804f00040018329133e15a413e84608047000400880130466000c4738009004610ac399817903ee007c012c6bd05720f543084023802609041c0803125c6008600080090006007e1948032800b000400240118002000c00480150856006400580010006004c17288e7001201ec0088b2d00490076001842b069a0036194800c802700240018013085600540048013085604d400183930bc630f4034822f010e00fc018401581b20004394883a8027000c0e280010012006403d800302f200341ea8f5f002600bc03f88110fa600a41e683950d7207b4012401380020042006c001006600260e18002800b11641f34003800600040e0802c8007008c0048003000a010c00987910f360032009c0050006010c009879d001b211c26f800c8027000400180430246001401685b7105a47740098015019a007403c808e803b07b40c683df07f60bd40b18c9704f609646654015996e0cf40224013800220b43ef80030086048c002826100ca00a40bf817b079640740ea88110e1a0a0403e82f30632055c3c684a2800b000c0c9800b008601d401385b70246215c1e687d30f3a020441680830a1e12b4066400388fe09f40014001800201ec0094001802a001404481a9003a0f4c006800101c6007c1f88bf709da00a2000c005032606a40e380050112005400e83d3001a104434480a50326034c28a802b007202f401b8021000200a201cc00b1e0500de0f688828057005400e83d3001a001404484110d1214540c9802100020e54014402188fe005200ec0150112034c005801d00423f8c23f81a9000a064c04480d3038e00ac4b28fa2805700140c9839500c1008600e800b0026005400281930112034c0d4806f01f603dc256847f038e00840158fd7006e24547cf83f70c36018201bc0050326022409e8331263208e421b402b835200140c981c70112034c20184091a12342c0158fa1021e))) (q (ReplayFast.packedGroup 4 0xc00481c3001e102413e847f01020014005c00b1d79003e00183930002000c1f9880b0109001e00181c300060fcc00681c50012004400d800f071e07dca0c800705125132007c00100220064001800d038a00240058013003a005c73b8081095a09f4817800f01ee03c478c84471f42107411a803a803b006c20480028037000c1f9801b0726000400c8013001a000c405800b0d7a267c819401b8c36000a008c0030022186c00580030726006a008c00b00060044204801b80020064009800d001239dc13e902f01ee03c478c929d1f41005e0008019001a004c0048e77010212b400181c513720f1c3869033003a1ca481a40138002000c0e28596802300040058033000600342f781f70c660e3c1cf82f5079e071400485150e220a2c00880170a66004c38b8091016d005e004830b002709f40eb401187e60adc04584c8801b000c0e1800c801f000401a400d80020034007813d0006151400f400f838a000a006c003038a000c1ca800f001a11fc01083370006070c00793c30036004c008806d002a4df420c401380420cdc9e1801b007a000c1e781c3001e4aec5fb800d002e004a00dc00317ee002443188eb05ca348a00bc5150e221aac00a82110bd9004e1e993c30012000ca08801306ae093ca0f928d1012100c30184228027) (q (ReplayFast.packedGroup 2 0x34004800b0002001464f40018006070c003800f0006070c0008005802612b400240018002000c0e18019000e004425680148023000c0e1800d001202040088e7c8017000400181c3000e003400483f7085612b400c8081000a39f4008800a8027001c00181c3002900461ca8012801f10ac00a4007800e) (ReplayFast.packedGroup 0 0x13e80030386)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38424 : (runProg 6 (evenMask 217) (s38424,get4 s38424 0) p38424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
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
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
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
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h60 h63 h64 h72 h76 h80 h84 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u62 := (R u64 (R u63 (R u60 Z3265 60) 63) 64)
  have u56 := (R u64 (R u63 (R u60 Z3269 60) 63) 64)
  have u48 := (R u64 (R u63 (R u60 Z3270 60) 63) 64)
  have u32 := (R u64 (R u63 (R u60 Z3271 60) 63) 64)
  have good : Claims4 f s38424 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,Z7149,(R u1 Z3 1)⟩,⟨(R Z958 u20 20),Z5132,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u80 Z1638 80),(R (R Z5709 u32 32) u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2514 113),Z6584,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),(R Z4146 u32 32),Z7353,(R u12 (R u8 Z159 8) 12)⟩,⟨Z1124,(R Z5253 u48 48),Z1124,Z1124⟩,⟨Z1857,Z5954,Z1857,Z1857⟩,⟨(R u113 Z2719 113),Z6759,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4384,Z7625,(R (R u8 Z377 8) u16 16)⟩,⟨Z1304,Z5464,Z1304,Z1304⟩,⟨Z2073,Z6118,Z2073,Z2073⟩,⟨(R u113 Z2928 113),Z6889,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z618,(R Z4604 u48 48),Z7794,Z618⟩,⟨Z1411,(R Z5593 u48 48),Z1411,Z1411⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z6386,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨Z3339,Z7004,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,Z7212,(R u65 Z34 65)⟩,⟨(R u84 Z1018 84),(R Z5155 u62 62),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1733,(R (R (R Z5730 u32 32) u62 62) u103 103),Z1733,Z1733⟩,⟨(R u49 Z2532 49),Z6656,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z250 8),(R Z4184 u62 62),Z7386,(R u8 Z250 8)⟩,⟨Z1146,(R Z5273 u56 56),Z1146,Z1146⟩,⟨Z1928,Z5994,Z1928,Z1928⟩,⟨Z2772,Z6801,Z2772,Z2772⟩⟩,⟨⟨(R u12 Z471 12),(R Z4463 u62 62),Z7658,(R u12 Z471 12)⟩,⟨Z1341,(R (R Z5484 u56 56) u103 103),Z1341,Z1341⟩,⟨Z2133,Z6160,Z2133,Z2133⟩,⟨(R Z2996 u124 124),Z6911,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4675 u48 48),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1474 29),Z5618,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),Z6440,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3456,Z7042,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,Z7254,(R u65 Z66 65)⟩,⟨(R u84 Z1034 84),(R Z5181 u62 62),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1788,(R (R Z5764 u56 56) u103 103),Z1788,Z1788⟩,⟨(R u49 Z2586 49),Z6714,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4233 u48 48),Z7509,(R Z299 u72 72)⟩,⟨Z1190,(R Z5301 u62 62),Z1190,Z1190⟩,⟨Z1960,Z6034,Z1960,Z1960⟩,⟨(R u63 Z2802 63),Z6834,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z510,(R Z4520 u32 32),Z7706,Z510⟩,⟨Z1358,(R Z5527 u48 48),Z1358,Z1358⟩,⟨(R u108 Z2176 108),Z6212,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6948,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R u80 Z807 80),(R Z5065 u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1497 93),(R Z5653 u32 32),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),Z6482,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3501,Z7085,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,Z7308,(R u1 Z103 1)⟩,⟨Z1095,(R Z5231 u56 56),Z1095,Z1095⟩,⟨Z1831,(R (R Z5812 u56 56) u62 62),Z1831,Z1831⟩,⟨Z2626,Z6737,Z2626,Z2626⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4335,Z7540,(R (R Z349 u72 72) u103 103)⟩,⟨(R u84 Z1234 84),(R Z5441 u62 62),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1983,Z6077,Z1983,Z1983⟩,⟨Z2873,Z6857,Z2873,Z2873⟩⟩,⟨⟨Z556,(R (R Z4548 u32 32) u62 62),Z7746,Z556⟩,⟨Z1389,(R Z5551 u103 103),Z1389,Z1389⟩,⟨(R u108 Z2220 108),Z6270,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z3206 u128 128),Z6979,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z900,(R Z5100 u62 62),Z900,Z900⟩,⟨(R u93 Z1536 93),(R Z5676 u56 56),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6538,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3568,Z7119,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,Z7161,(R u65 Z21 65)⟩,⟨(R u84 Z967 84),(R Z5138 u32 32),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u80 Z1649 80),(R (R Z5713 u32 32) u56 56),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2518 113),Z6594,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z194,Z4155,Z7360,Z194⟩,⟨Z1133,(R Z5259 u32 32),Z1133,Z1133⟩,⟨(R u108 Z1861 108),Z5964,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2734,Z6768,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z408 1),(R Z4404 u48 48),Z7637,(R u1 Z408 1)⟩,⟨Z1321,(R Z5468 u48 48),Z1321,Z1321⟩,⟨(R (R Z2081 u72 72) u103 103),Z6126,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2942,Z6895,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4623 u103 103),Z7806,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u60 Z1417 60),(R (R Z5600 u32 32) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2299 45),Z6410,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3395,Z7011,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,Z7230,(R u1 Z38 1)⟩,⟨(R u84 Z1022 84),(R Z5160 u48 48),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1737,(R (R Z5738 u32 32) u48 48),Z1737,Z1737⟩,⟨(R u113 Z2552 113),Z6666,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z267,Z4198,Z7489,Z267⟩,⟨Z1154,Z5279,Z1154,Z1154⟩,⟨Z1940,Z6006,Z1940,Z1940⟩,⟨Z2776,Z6810,Z2776,Z2776⟩⟩,⟨⟨Z478,Z4492,Z7664,Z478⟩,⟨Z1345,(R Z5492 u62 62),Z1345,Z1345⟩,⟨Z2156,Z6182,Z2156,Z2156⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6915,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z724,(R (R Z4694 u48 48) u56 56),Z724,Z724⟩,⟨(R u93 Z1485 93),(R Z5625 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z6452,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3463,Z7054,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,Z7266,(R u65 Z70 65)⟩,⟨(R u84 Z1038 84),Z5208,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1813 u103 103),(R Z5775 u56 56),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2590 49),Z6719,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z304 8),(R Z4239 u56 56),Z7514,(R u8 Z304 8)⟩,⟨Z1195,Z5418,Z1195,Z1195⟩,⟨Z1965,Z6050,Z1965,Z1965⟩,⟨Z2817,Z6839,Z2817,Z2817⟩⟩,⟨⟨(R u12 Z516 12),(R Z4526 u32 32),Z7721,(R u12 Z516 12)⟩,⟨Z1363,(R Z5533 u32 32),Z1363,Z1363⟩,⟨Z2187,Z6226,Z2187,Z2187⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6956,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z5069 u56 56),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1505 29),(R (R Z5658 u32 32) u48 48),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),Z6494,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3528,Z7090,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,Z7312,(R u65 Z117 65)⟩,⟨Z1102,Z5237,Z1102,Z1102⟩,⟨Z1845,(R (R Z5824 u56 56) u103 103),Z1845,Z1845⟩,⟨(R u84 Z2661 84),Z6742,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4349 u48 48),Z7544,(R u8 Z354 8)⟩,⟨Z1242,Z5448,Z1242,Z1242⟩,⟨Z1994,Z6084,Z1994,Z1994⟩,⟨Z2882,Z6861,Z2882,Z2882⟩⟩,⟨⟨(R Z561 u76 76),(R Z4560 u103 103),Z7757,(R Z561 u76 76)⟩,⟨Z1393,(R (R Z5562 u56 56) u103 103),Z1393,Z1393⟩,⟨(R u108 Z2224 108),Z6280,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z6984,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R Z907 u20 20),(R Z5111 u56 56),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1565 29),(R (R Z5683 u56 56) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6552,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3574,Z7125,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,Z7178,(R u65 Z25 65)⟩,⟨(R u84 Z971 84),(R Z5142 u32 32),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5719 u32 32),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),Z6610,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4167,Z7367,(R u65 Z226 65)⟩,⟨Z1138,(R (R Z5263 u32 32) u48 48),Z1138,Z1138⟩,⟨Z1867,Z5978,Z1867,Z1867⟩,⟨(R (R Z2760 u56 56) u62 62),Z6773,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R u65 Z441 65),Z4422,Z7641,(R u65 Z441 65)⟩,⟨Z1328,Z5474,Z1328,Z1328⟩,⟨(R u45 Z2089 45),Z6136,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2979,Z6901,Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4644 u62 62) u103 103),Z7840,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u84 Z1441 84),(R (R Z5604 u32 32) u56 56),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2305 45),Z6418,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3433,Z7022,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,Z7243,(R u1 Z42 1)⟩,⟨(R u84 Z1026 84),(R Z5166 u103 103),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1756,(R (R (R Z5745 u32 32) u48 48) u62 62),Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z6680,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z291,(R Z4211 u32 32),Z7493,Z291⟩,⟨Z1167,(R Z5286 u103 103),Z1167,Z1167⟩,⟨Z1947,Z6014,Z1947,Z1947⟩,⟨Z2780,Z6820,Z2780,Z2780⟩⟩,⟨⟨Z495,(R Z4500 u56 56),Z7688,Z495⟩,⟨Z1349,(R (R Z5501 u48 48) u62 62),Z1349,Z1349⟩,⟨(R Z2160 u44 44),Z6192,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3041,Z6921,Z3041,Z3041⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4704 u48 48) u62 62),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5633 u48 48),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z6460,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3488,Z7059,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,Z7270,(R u1 Z89 1)⟩,⟨Z1042,Z5215,Z1042,Z1042⟩,⟨Z1818,(R (R Z5792 u56 56) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z6723,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4316,Z7522,(R u8 Z308 8)⟩,⟨Z1199,(R Z5427 u56 56),Z1199,Z1199⟩,⟨Z1969,Z6058,Z1969,Z1969⟩,⟨(R Z2836 u103 103),Z6845,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4534 u32 32) u48 48),Z7735,(R u12 Z522 12)⟩,⟨Z1374,(R (R Z5537 u32 32) u48 48),Z1374,Z1374⟩,⟨(R Z2211 u44 44),Z6246,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z3067 60),Z6963,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5091 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),(R Z5664 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6512,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3540,Z7095,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,Z7330,(R u65 Z127 65)⟩,⟨Z1112,(R Z5243 u56 56),Z1112,Z1112⟩,⟨(R u108 Z1849 108),(R (R (R Z5833 u56 56) u62 62) u103 103),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u84 Z2670 84),Z6748,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4356 u56 56),Z7568,(R u8 Z360 8)⟩,⟨(R u29 Z1255 29),(R Z5454 u32 32),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,Z6092,Z2030,Z2030⟩,⟨Z2889,Z6872,Z2889,Z2889⟩⟩,⟨⟨(R u12 Z567 12),(R Z4571 u48 48),Z7772,(R u12 Z567 12)⟩,⟨Z1400,(R Z5575 u62 62),Z1400,Z1400⟩,⟨Z2241,Z6350,Z2241,Z2241⟩,⟨Z3319,Z6990,Z3319,Z3319⟩⟩,⟨⟨(R u84 Z922 84),Z5118,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5691 u62 62),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2506 113),Z6560,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3591,Z7131,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3675,Z7202,(R u65 Z29 65)⟩,⟨Z981,(R Z5149 u103 103),Z981,Z981⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5725 u32 32) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),Z6620,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4172 u48 48),Z7374,(R u65 Z239 65)⟩,⟨Z1142,(R Z5269 u103 103),Z1142,Z1142⟩,⟨(R u109 Z1906 109),Z5986,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,Z6795,Z2768,Z2768⟩⟩,⟨⟨Z455,(R Z4450 u48 48),Z7647,Z455⟩,⟨Z1333,(R Z5479 u62 62),Z1333,Z1333⟩,⟨(R u109 Z2116 109),Z6148,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2991,Z6906,Z2991,Z2991⟩⟩,⟨⟨(R Z694 u16 16),(R Z4656 u48 48),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1468 29),(R Z5612 u48 48),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z6430,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3451,Z7034,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,Z7249,(R u65 Z62 65)⟩,⟨(R u84 Z1030 84),(R Z5173 u48 48),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1762,(R Z5757 u56 56),Z1762,Z1762⟩,⟨(R u49 Z2576 49),Z6692,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4222 u103 103),Z7503,(R Z295 u72 72)⟩,⟨Z1180,(R Z5293 u48 48),Z1180,Z1180⟩,⟨Z1951,Z6022,Z1951,Z1951⟩,⟨Z2784,Z6829,Z2784,Z2784⟩⟩,⟨⟨(R Z506 u76 76),(R Z4515 u32 32),Z7697,(R Z506 u76 76)⟩,⟨Z1354,(R Z5521 u32 32),Z1354,Z1354⟩,⟨(R u108 Z2166 108),Z6200,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6926,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u80 Z758 80),Z5060,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1493 93),(R Z5641 u62 62),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z6472,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3495,Z7066,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3821,Z7285,(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),Z5225,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1824,(R Z5803 u56 56),Z1824,Z1824⟩,⟨(R u113 Z2614 113),Z6729,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z340,(R Z4326 u32 32),Z7533,Z340⟩,⟨(R u84 Z1228 84),(R Z5435 u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1973,Z6066,Z1973,Z1973⟩,⟨Z2867,Z6851,Z2867,Z2867⟩⟩,⟨⟨Z550,(R (R Z4539 u32 32) u56 56),Z7742,Z550⟩,⟨Z1383,(R Z5543 u103 103),Z1383,Z1383⟩,⟨Z2215,Z6256,Z2215,Z2215⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6973,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5095,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),(R Z5670 u62 62),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6524,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3547,Z7108,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z139,Z4130,Z7343,Z139⟩,⟨Z1118,Z5249,Z1118,Z1118⟩,⟨(R u108 Z1853 108),(R (R Z5848 u56 56) u62 62),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2682 49),Z6754,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z369 8),Z4370,Z7597,(R u8 Z369 8)⟩,⟨(R u93 Z1287 93),(R Z5458 u32 32),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2043 8),Z6106,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2893,Z6884,Z2893,Z2893⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4590 u103 103),Z7783,(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1407,(R Z5587 u32 32),Z1407,Z1407⟩,⟨(R u108 Z2279 108),Z6368,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3328,Z6998,Z3328,Z3328⟩⟩,⟨⟨Z927,(R Z5125 u62 62),Z927,Z927⟩,⟨(R u93 Z1590 93),(R (R Z5698 u48 48) u56 56),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),Z6572,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3613,Z7143,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3639,Z7150,(R u1 Z18 1)⟩,⟨(R Z959 u20 20),(R Z5133 u48 48),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u80 Z1640 80),(R Z5710 u32 32),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2515 113),Z6586,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4147 u32 32),Z7354,(R u84 Z177 84)⟩,⟨Z1125,(R Z5254 u56 56),Z1125,Z1125⟩,⟨(R u108 Z1858 108),Z5958,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2720 113),Z6765,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4386,Z7633,(R (R u8 Z378 8) u16 16)⟩,⟨Z1307,(R Z5465 u103 103),Z1307,Z1307⟩,⟨(R (R Z2078 u72 72) u103 103),Z6120,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2933 113),Z6890,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4607 u56 56),Z7803,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1412,(R Z5596 u62 62),Z1412,Z1412⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z6402,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨Z3361,Z7006,Z3361,Z3361⟩⟩⟩,⟨⟨⟨Z35,Z3683,Z7227,Z35⟩,⟨(R u84 Z1019 84),(R Z5157 u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1734,(R (R Z5733 u32 32) u48 48),Z1734,Z1734⟩,⟨(R u113 Z2549 113),Z6658,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z261 8),Z4194,Z7390,(R u8 Z261 8)⟩,⟨Z1147,(R Z5275 u62 62),Z1147,Z1147⟩,⟨Z1931,Z5996,Z1931,Z1931⟩,⟨Z2773,Z6807,Z2773,Z2773⟩⟩,⟨⟨(R u12 Z472 12),(R Z4470 u32 32),Z7661,(R u12 Z472 12)⟩,⟨Z1342,(R (R Z5486 u62 62) u103 103),Z1342,Z1342⟩,⟨Z2136,Z6162,Z2136,Z2136⟩,⟨Z2997,Z6912,Z2997,Z2997⟩⟩,⟨⟨(R u80 Z712 80),(R Z4679 u56 56),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1477 29),(R Z5620 u48 48),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z6444,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3458,Z7045,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3738,Z7255,(R u65 Z67 65)⟩,⟨(R u84 Z1035 84),(R (R Z5183 u48 48) u56 56),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1789,(R (R Z5766 u62 62) u103 103),Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z6715,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z300,(R Z4234 u48 48),Z7510,Z300⟩,⟨Z1191,(R (R Z5303 u48 48) u56 56),Z1191,Z1191⟩,⟨Z1961,Z6036,Z1961,Z1961⟩,⟨(R u63 Z2805 63),Z6835,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4522 u32 32) u103 103),Z7707,(R Z511 u76 76)⟩,⟨Z1359,(R Z5528 u56 56),Z1359,Z1359⟩,⟨(R u108 Z2177 108),Z6216,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u60 Z3054 60),Z6950,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u80 Z813 80),Z5066,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1498 93),(R Z5654 u32 32),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),Z6484,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3505,Z7086,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,Z7309,(R u1 Z104 1)⟩,⟨Z1096,(R Z5233 u62 62),Z1096,Z1096⟩,⟨Z1834,(R (R Z5818 u48 48) u103 103),Z1834,Z1834⟩,⟨Z2628,Z6738,Z2628,Z2628⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4336,Z7541,(R (R Z350 u72 72) u103 103)⟩,⟨Z1236,(R Z5443 u32 32),Z1236,Z1236⟩,⟨Z1984,Z6078,Z1984,Z1984⟩,⟨Z2876,Z6858,Z2876,Z2876⟩⟩,⟨⟨Z557,Z4555,Z7754,Z557⟩,⟨Z1390,(R Z5554 u48 48),Z1390,Z1390⟩,⟨(R u108 Z2221 108),Z6272,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R Z3207 u128 128),Z6980,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z901,Z5105,Z901,Z901⟩,⟨Z1552,(R Z5678 u62 62),Z1552,Z1552⟩,⟨(R u80 Z2470 80),Z6540,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3569,Z7120,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,Z7165,(R u65 Z22 65)⟩,⟨(R u84 Z968 84),(R Z5139 u32 32),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1654 u128 128),(R (R Z5715 u32 32) u62 62),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2519 113),Z6596,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4156,Z7362,(R u1 Z195 1)⟩,⟨Z1134,(R (R Z5260 u32 32) u103 103),Z1134,Z1134⟩,⟨(R u108 Z1862 108),Z5966,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2755 u56 56) u62 62),Z6769,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4408 u56 56),Z7638,(R u1 Z421 1)⟩,⟨Z1322,(R Z5469 u56 56),Z1322,Z1322⟩,⟨(R Z2082 u72 72),Z6128,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2946,Z6897,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4627 u103 103),Z7810,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5601 u32 32),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2301 45),Z6412,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3417,Z7012,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,Z7235,(R u1 Z39 1)⟩,⟨(R u84 Z1023 84),(R Z5161 u56 56),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1749,(R (R Z5739 u32 32) u56 56),Z1749,Z1749⟩,⟨(R u113 Z2553 113),Z6668,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z281,Z4202,Z7490,Z281⟩,⟨Z1155,(R Z5280 u48 48),Z1155,Z1155⟩,⟨Z1943,Z6008,Z1943,Z1943⟩,⟨Z2777,Z6813,Z2777,Z2777⟩⟩,⟨⟨Z484,(R Z4494 u48 48),Z7665,Z484⟩,⟨Z1346,(R Z5495 u56 56),Z1346,Z1346⟩,⟨(R Z2157 u44 44),Z6184,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6918,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4696 u48 48) u56 56),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5627 u48 48) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z6454,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3464,Z7056,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,Z7267,(R u65 Z71 65)⟩,⟨(R u84 Z1039 84),Z5210,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1814 u103 103),(R Z5777 u62 62),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),Z6720,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z305 8),(R Z4246 u62 62),Z7516,(R u8 Z305 8)⟩,⟨Z1196,Z5422,Z1196,Z1196⟩,⟨Z1966,Z6052,Z1966,Z1966⟩,⟨Z2820,Z6840,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z518 12),(R Z4527 u32 32),Z7725,(R u12 Z518 12)⟩,⟨Z1368,(R (R Z5534 u32 32) u103 103),Z1368,Z1368⟩,⟨Z2189,Z6228,Z2189,Z2189⟩,⟨(R u60 Z3061 60),Z6959,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5088,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1506 29),(R (R Z5659 u32 32) u56 56),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),Z6496,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3531,Z7091,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,Z7314,(R u65 Z118 65)⟩,⟨Z1107,Z5240,Z1107,Z1107⟩,⟨(R u108 Z1846 108),(R (R Z5826 u62 62) u103 103),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u84 Z2664 84),Z6743,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4351 u48 48),Z7552,(R u8 Z356 8)⟩,⟨(R u84 Z1245 84),(R Z5449 u48 48),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1996,Z6086,Z1996,Z1996⟩,⟨Z2885,Z6869,Z2885,Z2885⟩⟩,⟨⟨(R Z562 u76 76),Z4563,Z7761,(R Z562 u76 76)⟩,⟨Z1394,(R (R Z5564 u62 62) u103 103),Z1394,Z1394⟩,⟨(R u108 Z2225 108),Z6282,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6986,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z908,Z5115,Z908,Z908⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5685 u62 62) u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2490 49),Z6554,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3575,Z7126,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3671,Z7180,(R u65 Z26 65)⟩,⟨(R u84 Z972 84),(R (R Z5144 u32 32) u56 56),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5720 u32 32) u48 48),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6612,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4169 u48 48),Z7368,(R u65 Z227 65)⟩,⟨Z1139,(R (R Z5264 u32 32) u56 56),Z1139,Z1139⟩,⟨Z1871,Z5980,Z1871,Z1871⟩,⟨Z2762,Z6774,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z446 65),(R Z4426 u32 32),Z7643,(R u65 Z446 65)⟩,⟨Z1329,Z5475,Z1329,Z1329⟩,⟨(R u45 Z2090 45),Z6138,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2982,Z6903,Z2982,Z2982⟩⟩,⟨⟨Z671,Z4651,Z7844,Z671⟩,⟨(R u84 Z1444 84),(R (R Z5606 u32 32) u62 62),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2306 45),Z6420,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3434,Z7024,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,Z7245,(R u1 Z43 1)⟩,⟨(R u84 Z1027 84),(R (R Z5167 u48 48) u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1759,(R (R (R Z5748 u32 32) u56 56) u62 62),Z1759,Z1759⟩,⟨(R u113 Z2557 113),Z6681,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z292,Z4213,Z7495,Z292⟩,⟨Z1169,(R (R Z5287 u48 48) u103 103),Z1169,Z1169⟩,⟨Z1948,Z6016,Z1948,Z1948⟩,⟨Z2781,Z6821,Z2781,Z2781⟩⟩,⟨⟨Z502,(R Z4506 u62 62),Z7689,Z502⟩,⟨Z1350,(R (R Z5504 u56 56) u62 62),Z1350,Z1350⟩,⟨(R Z2162 u44 44),Z6194,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3045,Z6922,Z3045,Z3045⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4714 u56 56) u62 62),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1490 93),(R Z5634 u56 56),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z6462,Z2329,Z2329⟩,⟨Z3489,Z7060,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3800,Z7278,(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),(R Z5217 u48 48),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,(R (R Z5794 u62 62) u103 103),Z1819,Z1819⟩,⟨(R u113 Z2605 113),Z6725,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z309 8),Z4318,Z7523,(R u8 Z309 8)⟩,⟨Z1201,(R Z5432 u32 32),Z1201,Z1201⟩,⟨Z1970,Z6060,Z1970,Z1970⟩,⟨(R (R Z2837 u103 103) u127 127),Z6846,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z528,(R (R Z4535 u32 32) u48 48),Z7736,Z528⟩,⟨Z1377,(R (R Z5538 u32 32) u56 56),Z1377,Z1377⟩,⟨(R Z2212 u44 44),Z6248,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6965,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5092,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1529 93),Z5666,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),Z6514,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3542,Z7099,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,Z7332,(R u65 Z128 65)⟩,⟨Z1114,(R Z5245 u62 62),Z1114,Z1114⟩,⟨Z1850,(R Z5839 u56 56),Z1850,Z1850⟩,⟨(R u84 Z2673 84),Z6750,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u8 Z363 8),(R Z4362 u62 62),Z7570,(R u8 Z363 8)⟩,⟨(R u29 Z1260 29),(R Z5455 u32 32),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2031,Z6094,Z2031,Z2031⟩,⟨(R Z2890 u128 128),Z6875,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4575 u56 56),Z7773,(R u12 Z568 12)⟩,⟨Z1402,(R (R Z5577 u48 48) u56 56),Z1402,Z1402⟩,⟨(R u108 Z2269 108),Z6354,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3320,Z6992,Z3320,Z3320⟩⟩,⟨⟨(R u84 Z923 84),Z5120,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1580 93),(R Z5693 u48 48),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z6562,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3593,Z7132,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3677,Z7206,(R u65 Z30 65)⟩,⟨Z988,Z5150,Z988,Z988⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5726 u32 32) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),Z6622,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z244,(R Z4175 u56 56),Z7375,Z244⟩,⟨Z1143,Z5270,Z1143,Z1143⟩,⟨(R Z1920 u103 103),Z5988,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,Z6796,Z2769,Z2769⟩⟩,⟨⟨Z459,(R Z4451 u48 48),Z7652,Z459⟩,⟨Z1335,(R Z5481 u103 103),Z1335,Z1335⟩,⟨(R u109 Z2121 109),Z6150,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2993 u124 124),Z6907,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4659 u56 56),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1469 29),(R Z5613 u56 56),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z6432,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3452,Z7037,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,Z7251,(R u65 Z63 65)⟩,⟨(R u84 Z1031 84),(R Z5174 u56 56),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1763,(R Z5759 u62 62),Z1763,Z1763⟩,⟨(R u49 Z2577 49),Z6696,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4223 u103 103),Z7504,(R Z296 u72 72)⟩,⟨Z1181,(R Z5294 u56 56),Z1181,Z1181⟩,⟨Z1954,Z6024,Z1954,Z1954⟩,⟨Z2785,Z6830,Z2785,Z2785⟩⟩,⟨⟨(R Z507 u76 76),(R Z4516 u32 32),Z7699,(R Z507 u76 76)⟩,⟨Z1355,Z5522,Z1355,Z1355⟩,⟨Z2172,Z6202,Z2172,Z2172⟩,⟨(R Z3049 u124 124),Z6930,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u80 Z759 80),Z5061,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1494 93),(R (R Z5643 u48 48) u56 56),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z6474,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3496,Z7082,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,Z7288,(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),(R Z5227 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1825,(R Z5805 u62 62),Z1825,Z1825⟩,⟨(R u113 Z2615 113),Z6731,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z343,(R Z4327 u32 32),Z7534,Z343⟩,⟨Z1229,Z5436,Z1229,Z1229⟩,⟨Z1974,Z6068,Z1974,Z1974⟩,⟨Z2869,Z6852,Z2869,Z2869⟩⟩,⟨⟨Z551,(R (R Z4540 u32 32) u56 56),Z7743,Z551⟩,⟨Z1384,(R Z5546 u48 48),Z1384,Z1384⟩,⟨(R u108 Z2217 108),Z6260,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6974,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5096,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),(R Z5672 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),Z6528,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3563,Z7110,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z4132,Z7345,Z141⟩,⟨Z1119,(R Z5250 u103 103),Z1119,Z1119⟩,⟨Z1854,(R (R Z5855 u48 48) u62 62),Z1854,Z1854⟩,⟨(R u113 Z2708 113),Z6755,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z372 8),Z4374,Z7608,(R u8 Z372 8)⟩,⟨(R u93 Z1292 93),(R (R Z5459 u32 32) u48 48),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,Z6108,Z2067,Z2067⟩,⟨(R u49 Z2895 49),Z6885,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4595,Z7784,(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1408,Z5589,Z1408,Z1408⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6370,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3333,Z6999,Z3333,Z3333⟩⟩,⟨⟨Z934,(R Z5127 u32 32),Z934,Z934⟩,⟨(R u93 Z1591 93),(R (R Z5700 u48 48) u62 62),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),Z6578,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3620,Z7146,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3641,Z7159,(R u65 Z19 65)⟩,⟨(R Z960 u20 20),(R Z5134 u56 56),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u80 Z1644 80),(R Z5711 u32 32),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2516 113),Z6588,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4148 u32 32),Z7356,(R u84 Z183 84)⟩,⟨Z1128,(R Z5256 u62 62),Z1128,Z1128⟩,⟨(R u108 Z1859 108),Z5960,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2726 113),Z6766,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4388,Z7634,(R (R u8 Z379 8) u16 16)⟩,⟨Z1309,Z5466,Z1309,Z1309⟩,⟨(R (R Z2079 u72 72) u103 103),Z6122,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u113 Z2934 113),Z6891,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4615 u62 62),Z7804,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1413,(R Z5598 u32 32),Z1413,Z1413⟩,⟨(R u45 Z2297 45),Z6404,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3392,Z7007,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,Z7228,(R u1 Z36 1)⟩,⟨(R u84 Z1020 84),Z5158,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1735,(R (R Z5734 u32 32) u56 56),Z1735,Z1735⟩,⟨(R u113 Z2550 113),Z6660,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z262 8),Z4195,Z7393,(R u8 Z262 8)⟩,⟨Z1148,(R Z5277 u103 103),Z1148,Z1148⟩,⟨Z1936,Z5998,Z1936,Z1936⟩,⟨Z2774,Z6808,Z2774,Z2774⟩⟩,⟨⟨(R u12 Z474 12),(R Z4472 u32 32),Z7662,(R u12 Z474 12)⟩,⟨Z1343,(R Z5489 u48 48),Z1343,Z1343⟩,⟨Z2145,Z6164,Z2145,Z2145⟩,⟨(R Z2998 u124 124),Z6913,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z715,(R Z4686 u62 62),Z715,Z715⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5621 u56 56),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2321 109),Z6449,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3460,Z7047,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,Z7257,(R u65 Z68 65)⟩,⟨(R u84 Z1036 84),(R (R Z5185 u48 48) u62 62),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1791,(R Z5770 u56 56),Z1791,Z1791⟩,⟨(R u49 Z2588 49),Z6717,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z302 8),(R Z4235 u48 48),Z7512,(R u8 Z302 8)⟩,⟨Z1193,(R (R Z5305 u48 48) u62 62),Z1193,Z1193⟩,⟨Z1962,Z6038,Z1962,Z1962⟩,⟨(R u63 Z2807 63),Z6836,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z512,(R (R Z4523 u32 32) u103 103),Z7708,Z512⟩,⟨Z1360,(R Z5530 u62 62),Z1360,Z1360⟩,⟨(R u108 Z2178 108),Z6218,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u60 Z3056 60),Z6951,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u80 Z819 80),Z5067,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1499 93),(R Z5656 u32 32),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2361 109),Z6486,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3506,Z7087,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,Z7310,(R u65 Z115 65)⟩,⟨Z1099,Z5235,Z1099,Z1099⟩,⟨Z1837,(R (R Z5819 u56 56) u103 103),Z1837,Z1837⟩,⟨(R (R Z2651 u20 20) u56 56),Z6739,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4338 u103 103),Z7542,(R (R Z351 u72 72) u103 103)⟩,⟨(R u84 Z1238 84),Z5444,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1987,Z6080,Z1987,Z1987⟩,⟨Z2878,Z6859,Z2878,Z2878⟩⟩,⟨⟨(R Z559 u76 76),Z4556,Z7755,(R Z559 u76 76)⟩,⟨Z1391,(R Z5560 u103 103),Z1391,Z1391⟩,⟨(R u108 Z2222 108),Z6274,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z3208 u128 128),Z6982,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z904 u20 20),(R Z5107 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1553,(R Z5681 u103 103),Z1553,Z1553⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6548,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3570,Z7122,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,Z7168,(R u65 Z23 65)⟩,⟨(R u84 Z969 84),(R (R Z5140 u32 32) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5717 u32 32) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),Z6606,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z218,Z4162,Z7364,Z218⟩,⟨Z1135,(R Z5261 u32 32),Z1135,Z1135⟩,⟨Z1863,Z5968,Z1863,Z1863⟩,⟨(R (R Z2756 u56 56) u62 62),Z6770,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4414 u62 62),Z7639,(R u65 Z434 65)⟩,⟨Z1323,(R Z5471 u62 62),Z1323,Z1323⟩,⟨Z2083,Z6130,Z2083,Z2083⟩,⟨(R u60 Z2962 60),Z6898,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4631 u48 48) u103 103),Z7815,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5602 u32 32),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2302 45),Z6414,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3422,Z7013,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,Z7238,(R u1 Z40 1)⟩,⟨(R u84 Z1024 84),(R Z5163 u62 62),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1751,(R (R Z5741 u32 32) u62 62),Z1751,Z1751⟩,⟨(R u113 Z2554 113),Z6674,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z282,Z4206,Z7491,Z282⟩,⟨Z1158,(R Z5281 u56 56),Z1158,Z1158⟩,⟨Z1945,Z6010,Z1945,Z1945⟩,⟨Z2778,Z6818,Z2778,Z2778⟩⟩,⟨⟨Z491,(R Z4495 u48 48),Z7676,Z491⟩,⟨Z1347,(R Z5497 u62 62),Z1347,Z1347⟩,⟨(R Z2158 u44 44),Z6186,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u60 Z3009 60),Z6919,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4702 u48 48) u62 62),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z5628 u56 56) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z6456,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3465,Z7057,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z87,Z3793,Z7268,Z87⟩,⟨(R u84 Z1040 84),Z5212,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1815,(R (R Z5781 u48 48) u62 62),Z1815,Z1815⟩,⟨(R u113 Z2602 113),Z6721,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z306 8),(R Z4247 u62 62),Z7517,(R u8 Z306 8)⟩,⟨Z1197,(R Z5423 u103 103),Z1197,Z1197⟩,⟨Z1967,Z6053,Z1967,Z1967⟩,⟨(R (R Z2834 u103 103) u127 127),Z6842,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4530 u32 32),Z7728,(R u12 Z519 12)⟩,⟨Z1369,(R Z5535 u32 32),Z1369,Z1369⟩,⟨Z2209,Z6240,Z2209,Z2209⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6960,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z5089,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1508 29),(R (R Z5661 u32 32) u62 62),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),Z6500,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3533,Z7092,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,Z7318,(R u65 Z125 65)⟩,⟨Z1108,Z5241,Z1108,Z1108⟩,⟨Z1847,(R (R (R Z5828 u48 48) u56 56) u103 103),Z1847,Z1847⟩,⟨Z2666,Z6745,Z2666,Z2666⟩⟩,⟨⟨(R u8 Z357 8),(R Z4352 u48 48),Z7559,(R u8 Z357 8)⟩,⟨(R Z1251 u72 72),(R Z5450 u56 56),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1999,Z6088,Z1999,Z1999⟩,⟨(R Z2887 u128 128),Z6870,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z563 u76 76),Z4567,Z7770,(R Z563 u76 76)⟩,⟨Z1395,(R Z5567 u48 48),Z1395,Z1395⟩,⟨Z2231,Z6284,Z2231,Z2231⟩,⟨Z3317,Z6987,Z3317,Z3317⟩⟩,⟨⟨(R u84 Z920 84),(R Z5116 u32 32),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1567 29),(R Z5688 u48 48),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2495 49),Z6556,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3578,Z7128,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,Z7183,(R u65 Z27 65)⟩,⟨Z979,(R (R Z5146 u32 32) u62 62),Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5721 u32 32) u56 56),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),Z6614,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4170 u48 48),Z7371,(R u65 Z232 65)⟩,⟨Z1140,(R (R Z5266 u32 32) u62 62),Z1140,Z1140⟩,⟨(R u45 Z1873 45),Z5982,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2763,Z6777,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z447 65),(R Z4427 u32 32),Z7644,(R u65 Z447 65)⟩,⟨Z1330,(R Z5476 u48 48),Z1330,Z1330⟩,⟨(R u109 Z2110 109),Z6140,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2989,Z6904,Z2989,Z2989⟩⟩,⟨⟨(R Z692 u16 16),(R Z4654 u48 48),Z7846,(R Z692 u16 16)⟩,⟨(R u84 Z1450 84),Z5608,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6426,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3437,Z7025,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,Z7246,(R u1 Z44 1)⟩,⟨(R u84 Z1028 84),(R (R Z5168 u56 56) u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1760,Z5754,Z1760,Z1760⟩,⟨(R u113 Z2558 113),Z6682,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z293,Z4216,Z7501,Z293⟩,⟨Z1172,(R (R Z5288 u56 56) u103 103),Z1172,Z1172⟩,⟨Z1949,Z6018,Z1949,Z1949⟩,⟨Z2782,Z6824,Z2782,Z2782⟩⟩,⟨⟨Z503,(R Z4513 u32 32),Z7691,Z503⟩,⟨Z1352,(R Z5516 u48 48),Z1352,Z1352⟩,⟨(R u108 Z2164 108),Z6196,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6923,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4715 u56 56) u62 62),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1491 93),(R Z5636 u62 62),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),Z6464,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3491,Z7062,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,Z7280,(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),(R Z5218 u56 56),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,(R Z5797 u48 48),Z1821,Z1821⟩,⟨(R u113 Z2612 113),Z6726,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z310 8),Z4319,Z7525,(R u8 Z310 8)⟩,⟨(R u8 Z1204 8),Z5433,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1971,Z6062,Z1971,Z1971⟩,⟨(R (R Z2838 u103 103) u127 127),Z6848,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z531,(R (R Z4536 u32 32) u48 48),Z7738,Z531⟩,⟨Z1380,(R (R Z5540 u32 32) u62 62),Z1380,Z1380⟩,⟨(R Z2213 u44 44),Z6252,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u60 (R Z3076 u44 44) 60),Z6971,(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5093,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1530 93),(R Z5667 u48 48),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6516,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3543,Z7101,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,Z7335,(R u65 Z129 65)⟩,⟨Z1116,(R Z5247 u32 32),Z1116,Z1116⟩,⟨Z1851,(R (R Z5843 u48 48) u56 56),Z1851,Z1851⟩,⟨(R Z2675 u124 124),Z6752,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4363 u62 62),Z7586,(R u8 Z365 8)⟩,⟨(R u93 Z1281 93),(R (R Z5456 u32 32) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2034 8),Z6096,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R Z2891 u128 128),Z6876,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4583 u62 62),Z7774,(R u12 Z573 12)⟩,⟨Z1403,(R (R Z5579 u48 48) u62 62),Z1403,Z1403⟩,⟨(R u108 Z2270 108),Z6362,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3325,Z6993,Z3325,Z3325⟩⟩,⟨⟨(R u84 Z924 84),(R Z5122 u48 48),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1581 93),(R Z5694 u56 56),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),Z6564,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3594,Z7137,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3679,Z7207,(R u65 Z31 65)⟩,⟨(R u84 Z1016 84),(R Z5152 u48 48),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1712,(R (R (R Z5727 u32 32) u48 48) u103 103),Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z6624,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,(R Z4182 u62 62),Z7383,Z247⟩,⟨Z1144,Z5271,Z1144,Z1144⟩,⟨Z1924,Z5990,Z1924,Z1924⟩,⟨Z2770,Z6797,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z460 12),(R Z4452 u48 48),Z7654,(R u12 Z460 12)⟩,⟨Z1336,(R Z5482 u103 103),Z1336,Z1336⟩,⟨(R u109 Z2122 109),Z6154,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2994 u124 124),Z6908,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z696,(R Z4666 u62 62),Z696,Z696⟩,⟨(R u29 Z1470 29),(R Z5615 u62 62),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),Z6434,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3454,Z7039,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,Z7252,(R u65 Z64 65)⟩,⟨(R u84 Z1032 84),(R Z5176 u62 62),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1765,(R Z5762 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2578 49),Z6704,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z297 u72 72),Z4227,Z7506,(R Z297 u72 72)⟩,⟨Z1184,(R Z5296 u62 62),Z1184,Z1184⟩,⟨Z1956,Z6030,Z1956,Z1956⟩,⟨Z2786,Z6831,Z2786,Z2786⟩⟩,⟨⟨(R Z508 u76 76),(R Z4518 u32 32),Z7701,(R Z508 u76 76)⟩,⟨Z1356,(R Z5524 u103 103),Z1356,Z1356⟩,⟨(R u108 Z2174 108),Z6204,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6946,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z776,Z5063,Z776,Z776⟩,⟨(R u93 Z1495 93),(R (R Z5645 u48 48) u62 62),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),Z6478,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3498,Z7083,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3825,Z7290,(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),Z5228,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,(R (R Z5807 u48 48) u56 56),Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z6732,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4331,Z7535,(R Z347 u72 72)⟩,⟨Z1231,(R Z5438 u48 48),Z1231,Z1231⟩,⟨Z1975,Z6070,Z1975,Z1975⟩,⟨Z2870,Z6853,Z2870,Z2870⟩⟩,⟨⟨Z554,(R (R Z4546 u32 32) u62 62),Z7744,Z554⟩,⟨Z1385,(R Z5547 u56 56),Z1385,Z1385⟩,⟨(R u108 Z2218 108),Z6262,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3202,Z6976,Z3202,Z3202⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5097 u48 48),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),Z5674,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2412 109),Z6534,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3564,Z7112,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z4136,Z7348,(R u12 (R u8 Z146 8) 12)⟩,⟨Z1120,Z5251,Z1120,Z1120⟩,⟨(R u108 Z1855 108),(R (R Z5858 u56 56) u62 62),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2713 113),Z6756,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4378 u32 32),Z7609,(R (R u8 Z374 8) u16 16)⟩,⟨(R u93 Z1293 93),(R (R Z5460 u32 32) u56 56),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2068,Z6113,Z2068,Z2068⟩,⟨(R u113 Z2921 113),Z6887,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4599,Z7785,(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1409,Z5591,Z1409,Z1409⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6372,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨Z3335,Z7001,Z3335,Z3335⟩⟩,⟨⟨Z936,Z5128,Z936,Z936⟩,⟨(R u93 Z1593 93),(R (R Z5703 u56 56) u62 62),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),Z6580,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3632,Z7147,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3642,Z7160,(R u65 Z20 65)⟩,⟨Z962,(R Z5136 u62 62),Z962,Z962⟩,⟨(R u80 Z1646 80),(R (R Z5712 u32 32) u48 48),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2517 113),Z6592,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4154,Z7357,(R (R Z189 u72 72) u76 76)⟩,⟨Z1131,(R Z5258 u32 32),Z1131,Z1131⟩,⟨Z1860,Z5962,Z1860,Z1860⟩,⟨Z2731,Z6767,Z2731,Z2731⟩⟩,⟨⟨Z406,(R Z4403 u48 48),Z7635,Z406⟩,⟨Z1315,Z5467,Z1315,Z1315⟩,⟨(R (R Z2080 u72 72) u103 103),Z6124,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u113 Z2939 113),Z6893,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4616 u62 62),Z7805,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u12 Z1416 12),(R Z5599 u32 32),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2298 45),Z6408,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3393,Z7010,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3688,Z7229,(R u1 Z37 1)⟩,⟨(R u84 Z1021 84),Z5159,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1736,(R (R Z5736 u32 32) u62 62),Z1736,Z1736⟩,⟨(R u113 Z2551 113),Z6664,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z263 8),Z4196,Z7395,(R u8 Z263 8)⟩,⟨Z1149,Z5278,Z1149,Z1149⟩,⟨Z1937,Z6000,Z1937,Z1937⟩,⟨Z2775,Z6809,Z2775,Z2775⟩⟩,⟨⟨(R u12 Z475 12),Z4476,Z7663,(R u12 Z475 12)⟩,⟨Z1344,(R Z5490 u56 56),Z1344,Z1344⟩,⟨Z2154,Z6172,Z2154,Z2154⟩,⟨Z2999,Z6914,Z2999,Z2999⟩⟩,⟨⟨Z722,(R Z4687 u62 62),Z722,Z722⟩,⟨(R u93 Z1484 93),(R Z5623 u62 62),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z6450,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3462,Z7049,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,Z7259,(R u65 Z69 65)⟩,⟨(R u84 Z1037 84),(R (R Z5188 u56 56) u62 62),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1812 u103 103),(R Z5772 u62 62),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),Z6718,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z303 8),(R Z4236 u48 48),Z7513,(R u8 Z303 8)⟩,⟨Z1194,(R (R Z5308 u56 56) u62 62),Z1194,Z1194⟩,⟨Z1963,Z6046,Z1963,Z1963⟩,⟨(R Z2810 u56 56),Z6837,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4524 u32 32) u103 103),Z7710,(R u12 Z515 12)⟩,⟨Z1362,(R Z5532 u32 32),Z1362,Z1362⟩,⟨Z2182,Z6224,Z2182,Z2182⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6953,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z5068 u48 48),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1500,(R Z5657 u32 32),Z1500,Z1500⟩,⟨(R u109 Z2362 109),Z6488,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3527,Z7089,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,Z7311,(R u65 Z116 65)⟩,⟨Z1101,(R Z5236 u32 32),Z1101,Z1101⟩,⟨(R Z1840 u44 44),(R (R Z5821 u62 62) u103 103),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2660,Z6740,Z2660,Z2660⟩⟩,⟨⟨(R Z352 u103 103),(R Z4340 u103 103),Z7543,(R Z352 u103 103)⟩,⟨(R u84 Z1240 84),Z5445,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1989,Z6082,Z1989,Z1989⟩,⟨Z2879,Z6860,Z2879,Z2879⟩⟩,⟨⟨(R Z560 u76 76),(R Z4558 u103 103),Z7756,(R Z560 u76 76)⟩,⟨Z1392,(R (R Z5561 u48 48) u103 103),Z1392,Z1392⟩,⟨(R u108 Z2223 108),Z6276,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3209,Z6983,Z3209,Z3209⟩⟩,⟨⟨(R Z906 u20 20),(R Z5110 u48 48),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1564 29),(R (R Z5682 u48 48) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2476 80),Z6550,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3572,Z7124,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3653,Z7170,(R u65 Z24 65)⟩,⟨(R u84 Z970 84),(R Z5141 u32 32),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5718 u32 32),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,Z6608,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z221 65),Z4163,Z7365,(R u65 Z221 65)⟩,⟨Z1137,(R Z5262 u32 32),Z1137,Z1137⟩,⟨(R u108 Z1864 108),Z5974,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2757 u56 56),Z6771,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4416 u62 62),Z7640,(R u65 Z440 65)⟩,⟨Z1327,(R Z5473 u103 103),Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z6134,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2978,Z6899,Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4636 u56 56) u103 103),Z7835,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1440,(R (R Z5603 u32 32) u48 48),Z1440,Z1440⟩,⟨(R u45 Z2303 45),Z6416,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3432,Z7014,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,Z7240,(R u1 Z41 1)⟩,⟨(R u84 Z1025 84),(R Z5165 u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1755,(R (R (R Z5743 u32 32) u48 48) u56 56),Z1755,Z1755⟩,⟨(R u113 Z2555 113),Z6676,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z290,(R Z4210 u32 32),Z7492,Z290⟩,⟨Z1161,(R Z5283 u62 62),Z1161,Z1161⟩,⟨Z1946,Z6012,Z1946,Z1946⟩,⟨Z2779,Z6819,Z2779,Z2779⟩⟩,⟨⟨Z492,(R Z4496 u48 48),Z7680,Z492⟩,⟨Z1348,(R (R Z5499 u48 48) u56 56),Z1348,Z1348⟩,⟨(R Z2159 u44 44),Z6188,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3018 63),Z6920,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4703 u48 48) u62 62),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5630 u62 62) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z6458,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3467,Z7058,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3794,Z7269,Z88⟩,⟨(R u84 Z1041 84),Z5213,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1817 u103 103),(R (R Z5784 u56 56) u62 62),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),Z6722,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z307 8),Z4314,Z7520,(R u8 Z307 8)⟩,⟨Z1198,(R Z5426 u48 48),Z1198,Z1198⟩,⟨Z1968,Z6054,Z1968,Z1968⟩,⟨(R Z2835 u127 127),Z6843,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u12 Z520 12),(R Z4531 u32 32),Z7733,(R u12 Z520 12)⟩,⟨Z1370,(R Z5536 u32 32),Z1370,Z1370⟩,⟨(R Z2210 u44 44),Z6244,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6961,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5090,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),Z5663,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2393 45),Z6504,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3536,Z7093,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,Z7323,(R u65 Z126 65)⟩,⟨Z1111,(R Z5242 u48 48),Z1111,Z1111⟩,⟨Z1848,(R (R (R Z5830 u48 48) u62 62) u103 103),Z1848,Z1848⟩,⟨(R u84 Z2667 84),Z6746,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4355 u56 56),Z7567,(R u8 Z359 8)⟩,⟨Z1254,(R Z5452 u62 62),Z1254,Z1254⟩,⟨Z2001,Z6090,Z2001,Z2001⟩,⟨(R Z2888 u128 128),Z6871,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z564,Z4568,Z7771,Z564⟩,⟨Z1396,(R Z5568 u56 56),Z1396,Z1396⟩,⟨Z2235,Z6288,Z2235,Z2235⟩,⟨Z3318,Z6989,Z3318,Z3318⟩⟩,⟨⟨(R u84 Z921 84),Z5117,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5689 u56 56),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2505 49),Z6558,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3589,Z7129,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3674,Z7186,(R u65 Z28 65)⟩,⟨Z980,Z5148,Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5723 u32 32) u62 62),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),Z6616,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4171 u48 48),Z7372,(R u65 Z233 65)⟩,⟨Z1141,Z5268,Z1141,Z1141⟩,⟨(R u109 Z1905 109),Z5984,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2764,Z6793,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z452 65),Z4442,Z7646,(R u65 Z452 65)⟩,⟨Z1331,(R Z5477 u56 56),Z1331,Z1331⟩,⟨(R u109 Z2115 109),Z6146,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2990,Z6905,Z2990,Z2990⟩⟩,⟨⟨(R Z693 u16 16),(R Z4655 u48 48),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5610,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2313 109),Z6428,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3439,Z7029,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,Z7248,(R u1 Z45 1)⟩,⟨(R u84 Z1029 84),(R (R Z5170 u62 62) u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1761,Z5755,Z1761,Z1761⟩,⟨Z2575,Z6684,Z2575,Z2575⟩⟩,⟨⟨(R Z294 u72 72),Z4219,Z7502,(R Z294 u72 72)⟩,⟨Z1177,(R (R Z5290 u62 62) u103 103),Z1177,Z1177⟩,⟨Z1950,Z6020,Z1950,Z1950⟩,⟨Z2783,Z6826,Z2783,Z2783⟩⟩,⟨⟨Z504,(R Z4514 u32 32),Z7692,Z504⟩,⟨Z1353,(R Z5519 u62 62),Z1353,Z1353⟩,⟨(R u108 Z2165 108),Z6198,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6924,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u80 Z757 80),Z5058,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1492 93),(R Z5639 u56 56),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),Z6470,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3493,Z7065,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,Z7281,(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),(R Z5224 u32 32),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,(R Z5798 u56 56),Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z6728,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z320,Z4322,Z7531,Z320⟩,⟨(R (R (R Z1223 u20 20) u32 32) u56 56),Z5434,(R (R (R Z1223 u20 20) u32 32) u56 56),(R (R (R Z1223 u20 20) u32 32) u56 56)⟩,⟨Z1972,Z6064,Z1972,Z1972⟩,⟨(R (R Z2839 u103 103) u127 127),Z6850,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z538,(R (R Z4538 u32 32) u56 56),Z7739,Z538⟩,⟨Z1382,Z5542,Z1382,Z1382⟩,⟨(R Z2214 u44 44),Z6254,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6972,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5094 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),(R Z5668 u56 56),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2397 45),Z6520,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3545,Z7107,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4123,Z7341,(R u65 Z130 65)⟩,⟨Z1117,Z5248,Z1117,Z1117⟩,⟨(R u108 Z1852 108),(R (R Z5845 u48 48) u62 62),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2681,Z6753,Z2681,Z2681⟩⟩,⟨⟨(R u8 Z366 8),(R Z4364 u62 62),Z7589,(R u8 Z366 8)⟩,⟨(R u93 Z1286 93),(R Z5457 u32 32),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2037 8),Z6102,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R Z2892 u128 128),Z6879,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4584 u62 62),Z7782,(R u12 Z579 12)⟩,⟨Z1406,(R (R Z5582 u56 56) u62 62),Z1406,Z1406⟩,⟨(R u108 Z2273 108),Z6366,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3327,Z6995,Z3327,Z3327⟩⟩,⟨⟨(R u84 Z925 84),(R Z5123 u56 56),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1582 93),(R Z5696 u62 62),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2509 113),Z6570,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3595,Z7139,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3680,Z7209,(R u65 Z32 65)⟩,⟨(R u84 Z1017 84),(R Z5153 u56 56),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1723,(R (R (R Z5728 u32 32) u56 56) u103 103),Z1723,Z1723⟩,⟨(R u49 Z2531 49),Z6654,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z249 8),(R Z4183 u62 62),Z7385,(R u8 Z249 8)⟩,⟨Z1145,(R Z5272 u48 48),Z1145,Z1145⟩,⟨Z1925,Z5992,Z1925,Z1925⟩,⟨Z2771,Z6798,Z2771,Z2771⟩⟩,⟨⟨(R u12 Z462 12),(R Z4462 u62 62),Z7655,(R u12 Z462 12)⟩,⟨Z1337,(R (R Z5483 u48 48) u103 103),Z1337,Z1337⟩,⟨(R u109 Z2128 109),Z6156,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2995 u124 124),Z6909,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4667 u62 62),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1473 29),(R Z5617 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),Z6436,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3455,Z7041,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,Z7253,(R u65 Z65 65)⟩,⟨(R u84 Z1033 84),(R Z5179 u56 56),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1770,(R (R Z5763 u48 48) u103 103),Z1770,Z1770⟩,⟨(R u49 Z2579 49),Z6713,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z298,Z4231,Z7508,Z298⟩,⟨Z1186,(R Z5299 u56 56),Z1186,Z1186⟩,⟨Z1957,Z6033,Z1957,Z1957⟩,⟨Z2787,Z6833,Z2787,Z2787⟩⟩,⟨⟨(R Z509 u76 76),(R Z4519 u32 32),Z7703,(R Z509 u76 76)⟩,⟨Z1357,Z5526,Z1357,Z1357⟩,⟨(R u108 Z2175 108),Z6210,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3051 u127 127),Z6947,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u80 Z806 80),Z5064,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1496 93),(R (R Z5648 u56 56) u62 62),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),Z6480,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3500,Z7084,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,Z7307,(R u1 Z102 1)⟩,⟨Z1091,(R Z5230 u48 48),Z1091,Z1091⟩,⟨Z1830,(R (R Z5809 u48 48) u62 62),Z1830,Z1830⟩,⟨(R u113 Z2617 113),Z6736,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4334,Z7536,(R (R Z348 u72 72) u103 103)⟩,⟨(R u84 Z1232 84),(R Z5439 u56 56),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1976,Z6072,Z1976,Z1976⟩,⟨Z2872,Z6854,Z2872,Z2872⟩⟩,⟨⟨Z555,(R (R Z4547 u32 32) u62 62),Z7745,Z555⟩,⟨Z1388,(R Z5549 u62 62),Z1388,Z1388⟩,⟨(R u108 Z2219 108),Z6264,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3205 u128 128),Z6978,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z883,(R Z5098 u56 56),Z883,Z883⟩,⟨(R u93 Z1535 93),(R Z5675 u48 48),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2421 109),Z6536,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3566,Z7116,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4138,Z7351,(R u12 (R u8 Z152 8) 12)⟩,⟨Z1121,Z5252,Z1121,Z1121⟩,⟨Z1856,(R (R (R Z5864 u48 48) u56 56) u62 62),Z1856,Z1856⟩,⟨(R u113 Z2714 113),Z6758,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4380 u32 32),Z7618,(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1299 93),(R (R Z5462 u32 32) u62 62),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2070,Z6114,Z2070,Z2070⟩,⟨(R u113 Z2927 113),Z6888,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4603 u48 48),Z7789,(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1410,Z5592,Z1410,Z1410⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z6382,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨Z3337,Z7003,Z3337,Z3337⟩⟩,⟨⟨(R Z957 u20 20),Z5129,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1604 u127 127),(R Z5708 u32 32),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2513 113),Z6582,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3633,Z7148,Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38424 ok38424)
