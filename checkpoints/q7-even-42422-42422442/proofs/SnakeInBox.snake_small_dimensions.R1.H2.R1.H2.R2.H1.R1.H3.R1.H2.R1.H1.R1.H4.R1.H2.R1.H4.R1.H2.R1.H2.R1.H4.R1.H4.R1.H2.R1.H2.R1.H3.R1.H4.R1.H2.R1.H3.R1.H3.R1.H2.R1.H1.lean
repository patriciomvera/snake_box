import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s39909 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 8707610877302113878028) (lf 57349)) (node (lf 100617059377319) (lf 1144026463994478659) (lf 9076870070726705397868) (lf 100617059377319)) (node (lf 15637995657) (lf 918828887218683948) (lf 15637995657) (lf 15637995657)) (node (lf 197919140266084) (lf 137998239399950) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 145136138895364) (lf 3211639) (lf 8560172033800502018062) (lf 145136138895364)) (node (lf 91277957943850287122137102) (lf 7084333436405832597532) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16309215443) (lf 1008906384169500724) (lf 16309215443) (lf 16309215443)) (node (lf 13503584176538450182222) (lf 90170356006948) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10134659219) (lf 864780749256523806) (lf 882787995705966614) (lf 10134659219)) (node (lf 101717107859607) (lf 9297933719155262193694) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810587) (lf 963875879145553984) (lf 1810587) (lf 1810587)) (node (lf 140204310323383) (lf 1130512371275055172) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10478164998020038606868) (lf 131953072824366) (lf 1107976775717748774) (lf 10478164998020038606868)) (node (lf 12953559213) (lf 918833291304992820) (lf 12953559213) (lf 12953559213)) (node (lf 942187) (lf 85221278351368) (lf 942187) (lf 942187)) (node (lf 3211529) (lf 1130538762373087342) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3178833) (lf 8560172032700990390284) (lf 1335443)) (node (lf 101716168335497) (lf 1135024762163740739) (lf 101716168335497) (lf 101716168335497)) (node (lf 1053954476615417994) (lf 1144046258291195948) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1974505) (lf 137998641790996) (lf 1974505) (lf 1974505))) (node (node (lf 24740957888523) (lf 3408255) (lf 675621313334919188) (lf 24740957888523)) (node (lf 1369129474381430828) (lf 100066027749404) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12544308436063285182484) (lf 963869282075787316) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 132507124990184) (lf 972868789379727398) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 810733704834072708) (lf 1144021518340046878) (lf 891802890870849572) (lf 810733704834072708)) (node (lf 4362543157) (lf 918834390145531934) (lf 4362543157) (lf 4362543157)) (node (lf 761933) (lf 1135019264605536332) (lf 761933) (lf 761933)) (node (lf 135256306548920) (lf 138001997496390) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 86441664369572064459407374) (lf 1135014320561684532) (lf 118753162035248) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 105564391194688) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 1130534357481406472) (lf 1990851) (lf 1990851)) (node (lf 3440925) (lf 7969822176946659196936) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 7231790287708884205582) (lf 11074084997)) (node (lf 15772016811) (lf 1144052852273938499) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871693) (lf 1135007173333450798) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792478765) (lf 1071941933398343700) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13758734477) (lf 864776894858919964) (lf 7305739396888977145876) (lf 13758734477)) (node (lf 64324987412517) (lf 9298077833243826683932) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415255) (lf 105565330718784) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566579) (lf 108862053597232) (lf 8389566579) (lf 8389566579))) (node (node (lf 118209782210711) (lf 117660831776854) (lf 891802891542118436) (lf 118209782210711)) (node (lf 516139) (lf 9298077834343338311710) (lf 516139) (lf 516139)) (node (lf 8523620447) (lf 1135030259721961550) (lf 8523620447) (lf 8523620447)) (node (lf 1139548161054703836) (lf 138004279394384) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 319523) (lf 16107618371) (lf 1044936275599687736) (lf 319523)) (node (lf 106115624304824) (lf 131955758006358) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443580645) (lf 828747552983023628) (lf 16443580645) (lf 16443580645)) (node (lf 3211559) (lf 6789041407241773760524) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764852231) (lf 3211625) (lf 8781388847497343172622) (lf 4764852231)) (node (lf 130303739076749) (lf 1008898685977493532) (lf 130303739076749) (lf 130303739076749)) (node (lf 43435743043599) (lf 131953072914478) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057627309) (lf 1044920335768289302) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9961593105864873598982) (lf 1134996726765027356) (lf 7305649325995941199894) (lf 9961593105864873598982)) (node (lf 134702591025317) (lf 9372080982320913285148) (lf 134702591025317) (lf 134702591025317)) (node (lf 794713) (lf 1008923976489762902) (lf 794713) (lf 794713)) (node (lf 13798732086116386390102) (lf 882806692436803640) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 5973155861) (lf 918841537910636588) (lf 9076843009546522525732) (lf 5973155861)) (node (lf 1400987) (lf 783720904437121068) (lf 1400987) (lf 1400987)) (node (lf 6510338137) (lf 137998641618964) (lf 6510338137) (lf 6510338137)) (node (lf 8523849793) (lf 1130533264412213352) (lf 8523849793) (lf 8523849793))) (node (node (lf 125906229469349) (lf 131954483134528) (lf 9076861041537218084932) (lf 125906229469349)) (node (lf 1630279) (lf 8264952087519248678956) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 1098963530625744908) (lf 7449927719) (lf 7449927719)) (node (lf 3391797) (lf 7305586270103599759372) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 891789696731316236) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 123151745400899) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638143113) (lf 1008900880974069804) (lf 15638143113) (lf 15638143113)) (node (lf 24160051302) (lf 1130531059349127182) (lf 24160051302) (lf 24160051302))) (node (node (lf 1122437) (lf 3342711) (lf 891790796914212878) (lf 1122437)) (node (lf 105015105872015) (lf 1080959578549895196) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973368901) (lf 7527136372163099492404) (lf 5973368901) (lf 5973368901)) (node (lf 140203907735783) (lf 1062939682415673380) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161207443) (lf 918841536971112478) (lf 1071939182068891670) (lf 14161207443)) (node (lf 135801968418983) (lf 1080959578684112926) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826971) (lf 1144019866924728384) (lf 1826971) (lf 1826971)) (node (lf 16577896681) (lf 1130522266879852612) (lf 16577896681) (lf 16577896681))) (node (node (lf 12684861589) (lf 100067638272052) (lf 101160438923312) (lf 12684861589)) (node (lf 16980091061) (lf 131953476304948) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 882790748243132424) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 6789068426640514777096) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3375445) (lf 8560181039900245147660) (lf 872488965)) (node (lf 128105521160357) (lf 1144031966183538774) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551710789) (lf 7527082325669036064814) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925227) (lf 882790749048438804) (lf 1925227) (lf 1925227))) (node (node (lf 9887652997285959254020) (lf 92369916755996) (lf 6789140490831622602772) (lf 9887652997285959254020)) (node (lf 7717953587) (lf 1135007172125491228) (lf 7717953587) (lf 7717953587)) (node (lf 65426915254343) (lf 1144013269854961716) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175186152) (lf 1062940781927301158) (lf 16175186152) (lf 16175186152))) (node (node (lf 810733704834072708) (lf 98967322124340) (lf 1062939679261065252) (lf 810733704834072708)) (node (lf 12416639157) (lf 1135007172259708958) (lf 12416639157) (lf 12416639157)) (node (lf 6241755165) (lf 9371909871923351961676) (lf 6241755165) (lf 6241755165)) (node (lf 2056315) (lf 1130531063107223622) (lf 2056315) (lf 2056315))) (node (node (lf 105014031999119) (lf 105565331415104) (lf 135247849717808) (lf 105014031999119)) (node (lf 12819292335) (lf 1135012670488936512) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 1130538755527983112) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 7969885227341442498568) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 675618012652552206) (lf 13221601413)) (node (lf 24741897609229) (lf 819742004069253148) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097464516) (lf 7896071250339426730030) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13429720636300764741676) (lf 738675561106538518) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112711552966797) (lf 918841536836894748) (lf 8781478922788425629716) (lf 112711552966797)) (node (lf 64324987297813) (lf 131951864954908) (lf 64324987297813) (lf 64324987297813)) (node (lf 122609976533143) (lf 1135012671428460608) (lf 122609976533143) (lf 122609976533143)) (node (lf 13724936101522781798452) (lf 118757658394672) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 963870386419851410) (lf 16107503651) (lf 8781541981979301953572) (lf 963870386419851410)) (node (lf 1564861) (lf 1134993975838097438) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 1144052852273938510) (lf 6376054815) (lf 6376054815)) (node (lf 9335178535360133824700) (lf 138004682096720) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1368227) (lf 138551552819324) (lf 891820483728162884) (lf 1368227)) (node (lf 680003) (lf 1135030262674980960) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 891797947766325260) (lf 15906676933) (lf 15906676933)) (node (lf 3391789) (lf 7969633027961332547596) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597689991) (lf 3342697) (lf 747675608838094862) (lf 9597689991)) (node (lf 1062944631225090188) (lf 6420241642551826022428) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929465358) (lf 1080981569990737966) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127393965) (lf 1071941933532561430) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11745222791) (lf 1144003926019784732) (lf 8560036930209727168534) (lf 11745222791)) (node (lf 134702859460757) (lf 100066833711134) (lf 134702859460757) (lf 134702859460757)) (node (lf 1843417) (lf 131956429209696) (lf 1843417) (lf 1843417)) (node (lf 1684415537855905878) (lf 101165472284728) (lf 1684415537855905878) (lf 1684415537855905878))) (node (node (lf 1261056277933637652) (lf 131952939393068) (lf 7231952430489609371686) (lf 1261056277933637652)) (node (lf 1548349) (lf 1008900885806055468) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 138005084799003) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3187075) (lf 1130537662458789992) (lf 3187075) (lf 3187075))) (node (node (lf 125905692565637) (lf 1144019866924638272) (lf 1107994367903793222) (lf 125905692565637)) (node (lf 12027664488512300269574) (lf 864791195556511788) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040927463) (lf 698140415144149006) (lf 16040927463) (lf 16040927463)) (node (lf 3359035) (lf 7231862344203410636812) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1098955282677366796) (lf 1335429)) (node (lf 6715398561535624495238) (lf 138546787237955) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1044953874094915720) (lf 8265105209906579554348) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1908967) (lf 1130534357884059662) (lf 1908967) (lf 1908967))) (node (node (lf 1006739467) (lf 3375485) (lf 1071934784022380558) (lf 1006739467)) (node (lf 855780147877691534) (lf 810733700068573212) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852466245) (lf 1080969475765305396) (lf 7852466245) (lf 7852466245)) (node (lf 140203773452463) (lf 137999849750566) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 172051) (lf 963877533244899358) (lf 7231871364596804927524) (lf 172051)) (node (lf 135801968320663) (lf 7084360459103108497438) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056395) (lf 9371909865326282195008) (lf 2056395) (lf 2056395)) (node (lf 16577798329) (lf 1130533261996294212) (lf 16577798329) (lf 16577798329))) (node (node (lf 14832607389) (lf 878307492533633076) (lf 1062957271447273520) (lf 14832607389)) (node (lf 9298023808193998979228) (lf 112162401222732) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876131) (lf 85221278613512) (lf 1876131) (lf 1876131)) (node (lf 3244303) (lf 6789077433839769534472) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409392645) (lf 3490133) (lf 1098955282677628940) (lf 1409392645)) (node (lf 1044928033423917192) (lf 1135030259721961539) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162573) (lf 9297969756748374245422) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 85222083919892) (lf 15906726091) (lf 15906726091))) (node (node (lf 11610988683) (lf 783712101566103580) (lf 9076536755975767752724) (lf 11610988683)) (node (lf 16308936883) (lf 7896071240443822080028) (lf 16308936883) (lf 16308936883)) (node (lf 65426781003799) (lf 9371909858729212428340) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986896979) (lf 1098969578946330662) (lf 7986896979) (lf 7986896979))) (node (node (lf 2080563207) (lf 105564391891008) (lf 7305739405685070168100) (lf 2080563207)) (node (lf 106115288703145) (lf 7896071241543333707806) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101304989) (lf 1135039061183922252) (lf 15101304989) (lf 15101304989)) (node (lf 2072827) (lf 1130534361642156102) (lf 2072827) (lf 2072827))) (node (node (lf 1581215) (lf 12215148622) (lf 1108015258624950320) (lf 1581215)) (node (lf 17114325167) (lf 1135019267558703180) (lf 17114325167) (lf 17114325167)) (node (lf 7047258149) (lf 1130484879725854732) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 1107960283043332104) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 6125057700878335901710) (lf 7231862348606289805445)) (node (lf 59926672416781) (lf 8264852999531353325596) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854107422429315212) (lf 9371810776238875213870) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 882790749182656534) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 43432789794827) (lf 963859940924637212) (lf 891794095449096212) (lf 43432789794827)) (node (lf 93091568025198314593222676) (lf 1080981568782778396) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061571222) (lf 131955087032396) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549861) (lf 129752774836272) (lf 16980549861) (lf 16980549861))) (node (node (lf 1543675913) (lf 138551552704636) (lf 1062939679261327396) (lf 1543675913)) (node (lf 2056381) (lf 9298122870339612098590) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 1135039061855010902) (lf 15101321431) (lf 15101321431)) (node (lf 69826975227967) (lf 1044953871208480856) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10773132750418740527108) (lf 105558351306816) (lf 9076689904751377694788) (lf 10773132750418740527108)) (node (lf 1728707) (lf 1144052855092527228) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 972862741059141644) (lf 15369543845) (lf 15369543845)) (node (lf 3506479) (lf 5534689831825006821388) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10134610055) (lf 3309933) (lf 1044913185855242254) (lf 10134610055)) (node (lf 26941189316623) (lf 7527046286976412385308) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513262256791076940) (lf 9298167915131978907694) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 9298240007368015970476) (lf 90170355744804) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 783713206178758790) (lf 774708756708950046) (lf 972859988790083606) (lf 783713206178758790)) (node (lf 9002857885867424759956) (lf 1134999475678314526) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 680011) (lf 139654084345982) (lf 680011) (lf 680011)) (node (lf 17114783975) (lf 1130531062167699512) (lf 17114783975) (lf 17114783975))) (node (node (lf 237595) (lf 864786790463569966) (lf 7969876236634862157862) (lf 237595)) (node (lf 8389140541) (lf 100067236446254) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 1130481580922486792) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 1099008061853302892) (lf 3318163) (lf 3318163))) (node (node (lf 8412490009117514285188) (lf 963882476215304259) (lf 1044953867785797712) (lf 8412490009117514285188)) (node (lf 15503909063) (lf 1144014372453990444) (lf 15503909063) (lf 15503909063)) (node (lf 16577847527) (lf 1130494775464869902) (lf 16577847527) (lf 16577847527)) (node (lf 3522875) (lf 8560027917512914272268) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 8560117989505461846028) (lf 1335431)) (node (lf 8486322024707295297670) (lf 1008923970718318659) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302231115) (lf 1080987067414741036) (lf 5302231115) (lf 5302231115)) (node (lf 16175145189) (lf 738675560972320788) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624254603) (lf 3506557) (lf 8781623034677966864398) (lf 13624254603)) (node (lf 1071961176664227982) (lf 9297969746852769595420) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852302357) (lf 8265060178308352278580) (lf 7852302357) (lf 7852302357)) (node (lf 1144046262788374702) (lf 891803996086911014) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 434197) (lf 1134996726899245086) (lf 8560036937906308562980) (lf 434197)) (node (lf 9076626847213796245654) (lf 1080962877219045406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794717) (lf 1135039060378615872) (lf 794717) (lf 794717)) (node (lf 16443449529) (lf 1130537660042870852) (lf 16443449529) (lf 16443449529))) (node (node (lf 10551816850382935736334) (lf 1008905279020490804) (lf 972886377069330480) (lf 10551816850382935736334)) (node (lf 8523358271) (lf 16107618472) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 1130531058946473992) (lf 1892515) (lf 1892515)) (node (lf 3424537) (lf 738665111048454152) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 8781695091172493295628) (lf 4630683653)) (node (lf 11745468587) (lf 138554572824700) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 100067235708974) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 1044920335634071572) (lf 15772246187) (lf 15772246187))) (node (node (lf 11610988677) (lf 100066498150428) (lf 828743699055116308) (lf 11610988677)) (node (lf 8929043885775664726162) (lf 9371810766343270563868) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151126) (lf 1135039059573309492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 101165472088112) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532435) (lf 11274928163) (lf 882795692287361060) (lf 118208171532435)) (node (lf 864792845495992488) (lf 9371810767442782191646) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1135030266232406172) (lf 131955757334606) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2072701) (lf 1130538759688732742) (lf 2072701) (lf 2072701))) (node (node (lf 15101075613) (lf 117660831891542) (lf 8707746009480191049784) (lf 15101075613)) (node (lf 4362543153) (lf 16107503694) (lf 4362543153) (lf 4362543153)) (node (lf 7852564549) (lf 747682759690207244) (lf 7852564549) (lf 7852564549)) (node (lf 3227941) (lf 5534662810227242549260) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 7305649321597894688782) (lf 2617319431)) (node (lf 90673421238057828838834188) (lf 810740302372831260) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 61028331806791) (lf 1080976072432517166) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057823949) (lf 82468741013526) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9961448981879698046982) (lf 1008892084880957468) (lf 9076861015148939018260) (lf 9961448981879698046982)) (node (lf 134702322573461) (lf 9298167905236374257692) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777753) (lf 123157516910670) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980596) (lf 134150821412912) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5972877321) (lf 878297596391964716) (lf 8560262117887677497380) (lf 5972877321)) (node (lf 2056383) (lf 9371954882630858309662) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 1144046261780856928) (lf 14967038111) (lf 14967038111)) (node (lf 1148555360443547838) (lf 1071975468972752984) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 99517413531813) (lf 963877535526600768) (lf 8560262135479863541828) (lf 99517413531813)) (node (lf 11953940561512599404548) (lf 783720898397323308) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 1062934733606715404) (lf 7047274567) (lf 7047274567)) (node (lf 3309873) (lf 6789068428839538032652) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 8560117990604973473806) (lf 13355901063)) (node (lf 91276186993368266130636814) (lf 1080958479038251036) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1728595) (lf 9372080992216517935150) (lf 1728595) (lf 1728595)) (node (lf 69826438324303) (lf 891802890870751259) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1155209) (lf 810737553727979550) (lf 828744800177422358) (lf 1155209)) (node (lf 101717107957927) (lf 7084324430306089467934) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827037) (lf 8265060184905422045248) (lf 1827037) (lf 1827037)) (node (lf 16577781943) (lf 1130534360702631992) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269907) (lf 95668451000366) (lf 7969885243834116915238) (lf 1269907)) (node (lf 4094009373) (lf 131953073651758) (lf 4094009373) (lf 4094009373)) (node (lf 827427) (lf 1130485978969063432) (lf 827427) (lf 827427)) (node (lf 3482023) (lf 1108015258960576620) (lf 3482023) (lf 3482023))) (node (node (lf 1324083581831888902) (lf 131955086164035) (lf 1108015258624950352) (lf 1324083581831888902)) (node (lf 15637995717) (lf 8265006130714777223212) (lf 15637995717) (lf 15637995717)) (node (lf 16577781927) (lf 1130511268139532302) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 7231871351402665394188) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 8781397853597086302220) (lf 90117)) (node (lf 96218610196615) (lf 1144026468625399884) (lf 9076897092324469669996) (lf 96218610196615)) (node (lf 15638143173) (lf 8265060173910305767468) (lf 15638143173) (lf 15638143173)) (node (lf 197919140266084) (lf 972862741193359374) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 11342520455) (lf 3252619) (lf 8707745986390446866446) (lf 11342520455)) (node (lf 91277957943849737030778894) (lf 783712102304301084) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134419) (lf 131953610620980) (lf 14430134419) (lf 14430134419)) (node (lf 13503516619794991923246) (lf 137999715794980) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013707411) (lf 864777994370547742) (lf 891795194960723990) (lf 12013707411)) (node (lf 135802102669479) (lf 9371720695450234617886) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827027) (lf 1008911876090347584) (lf 1827027) (lf 1827027)) (node (lf 140204310192311) (lf 107762542051396) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478164998020038606860) (lf 131954482987054) (lf 8560262118987189125158) (lf 10478164998020038606860)) (node (lf 16980123837) (lf 98967321428020) (lf 16980123837) (lf 16980123837)) (node (lf 942147) (lf 137997836484616) (lf 942147) (lf 942147)) (node (lf 3227913) (lf 1130538762775740532) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3211601) (lf 8781532961585907662860) (lf 1597587)) (node (lf 128105521160359) (lf 1135024766928781398) (lf 128105521160359) (lf 128105521160359)) (node (lf 1679437) (lf 9372080991117006307372) (lf 1679437) (lf 1679437)) (node (lf 16175145129) (lf 828747553519894548) (lf 16175145129) (lf 16175145129))) (node (node (lf 42333143932933) (lf 3506559) (lf 7969669061156398088212) (lf 42333143932933)) (node (lf 167130062790702) (lf 963870386285101084) (lf 167130062790702) (lf 167130062790702)) (node (lf 12544308438262308438036) (lf 1008905279020580916) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 132507124990184) (lf 1130522264866586662) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 85771907383428) (lf 94569275613228) (lf 90165322580004) (lf 85771907383428)) (node (lf 171528109367348) (lf 100066161967134) (lf 171528109367348) (lf 171528109367348)) (node (lf 1024093) (lf 1144026463994495052) (lf 1024093) (lf 1024093)) (node (lf 1108019664322756792) (lf 972886381565771846) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10671546511) (lf 1144013272338382900) (lf 127550328799280) (lf 10671546511)) (node (lf 12953575599) (lf 963875884648546368) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 1098963530357309448) (lf 1990819) (lf 1990819)) (node (lf 3473693) (lf 7969876220142187741192) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221568645) (lf 3473755) (lf 666610815545278478) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 1144052856904466556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306960629957) (lf 1144014372588208174) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 1130534358286712852) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95118293049477) (lf 878307490923020316) (lf 828743700665794580) (lf 95118293049477)) (node (lf 31339638464533) (lf 9371864809538799108124) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164807) (lf 963875885588070464) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329415221) (lf 138001997414448) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118209782145159) (lf 123156577935456) (lf 7969885242734605287460) (lf 118209782145159)) (node (lf 1007679) (lf 9371864810638310735902) (lf 1007679) (lf 1007679)) (node (lf 6510338079) (lf 1144037459110920270) (lf 6510338079) (lf 6510338079)) (node (lf 1139548161054703804) (lf 129752774836304) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 352291) (lf 16107724982) (lf 1062950674377605176) (lf 352291)) (node (lf 565315) (lf 1135024765116842070) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1130504670935449612) (lf 15638241477) (lf 15638241477)) (node (lf 3227943) (lf 7231763265011608305676) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617434119) (lf 3228009) (lf 9002749776382260445198) (lf 2617434119)) (node (lf 130304812884109) (lf 131952670900252) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028197523471) (lf 1135002771931119662) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590605) (lf 1130531059885998102) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671480971) (lf 1134992876326379548) (lf 738672807629848598) (lf 10671480971)) (node (lf 134702591025301) (lf 774711505488019486) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272279) (lf 131955758121046) (lf 15101272279) (lf 15101272279)) (node (lf 1684415537856004198) (lf 1130511270958104632) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 5973155849) (lf 94568939372588) (lf 9076861023945032040484) (lf 5973155849)) (node (lf 2056363) (lf 918828893258481708) (lf 2056363) (lf 2056363)) (node (lf 6510338129) (lf 16844980251) (lf 6510338129) (lf 6510338129)) (node (lf 8523620417) (lf 1071984265065775208) (lf 8523620417) (lf 8523620417))) (node (node (lf 125905424130181) (lf 1135012670153392192) (lf 972886377069412422) (lf 125905424130181)) (node (lf 56630687948871) (lf 1080962878158569516) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986798663) (lf 1130537656284774412) (lf 7986798663) (lf 7986798663)) (node (lf 3424565) (lf 6125057699778824273932) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 76971183046668) (lf 1106053)) (node (lf 127004935774343) (lf 16106766403) (lf 127004935774343) (lf 127004935774343)) (node (lf 127557845958852) (lf 131952938696748) (lf 127557845958852) (lf 127557845958852)) (node (lf 24160051300) (lf 1062934733740933134) (lf 24160051300) (lf 24160051300))) (node (node (lf 11342520453) (lf 3449251) (lf 7969885230639977381902) (lf 11342520453)) (node (lf 131404458746023) (lf 9371729701549977747484) (lf 131404458746023) (lf 131404458746023)) (node (lf 7852417093) (lf 864790089736650804) (lf 7852417093) (lf 7852417093)) (node (lf 132507192058031) (lf 1071946881670430756) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7748434236364146507923) (lf 86866653634590) (lf 1107967979624726550) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 9297942726354516951070) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728715) (lf 8265105220901695832128) (lf 1728715) (lf 1728715)) (node (lf 16577896665) (lf 1044942876092203076) (lf 16577896665) (lf 16577896665))) (node (node (lf 14832345237) (lf 107214598996020) (lf 891820483057057840) (lf 14832345237)) (node (lf 12684992669) (lf 1135006073419169844) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 1130511267736879112) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 666607517010395144) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 8781541968785162420236) (lf 1409359877)) (node (lf 128104447385737) (lf 131956429054048) (lf 128104447385737) (lf 128104447385737)) (node (lf 42336231399437) (lf 7896017207143898185774) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 1130511268542185492) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797112474035109892) (lf 107213659275292) (lf 7305649324896429572116) (lf 9887797112474035109892)) (node (lf 11289920812058490978322) (lf 1144014371380248604) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 48934106488855) (lf 8265105214304626065460) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175169768) (lf 1130533259983028262) (lf 16175169768) (lf 16175169768))) (node (node (lf 98966516703364) (lf 107214464679988) (lf 1071946878650023972) (lf 98966516703364)) (node (lf 106115288719529) (lf 1144014371514466334) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389369885) (lf 1080987069562224716) (lf 8389369885) (lf 8389369885)) (node (lf 1024123) (lf 1062958374113345606) (lf 1024123) (lf 1024123))) (node (node (lf 8191210140077751713934) (lf 105565330628672) (lf 1062968266563715120) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 1144019869743693888) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 698136016963354636) (lf 7315726437) (lf 7315726437)) (node (lf 3408159) (lf 8560181037701221892104) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074183301) (lf 3375457) (lf 6789077437138304417806) (lf 11074183301)) (node (lf 26941055082509) (lf 7084261378811794538524) (lf 26941055082509) (lf 26941055082509)) (node (lf 990904631520952460) (lf 8265006131814288850990) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104396091627) (lf 747682760361295894) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7527046286980775231620) (lf 89620667285532) (lf 9002839851673342902292) (lf 7527046286980775231620)) (node (lf 93089501971846011145191444) (lf 1134992876326469660) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116066455) (lf 1144019870683217984) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549875) (lf 138003205521456) (lf 16980549875) (lf 16980549875))) (node (node (lf 963870385950048390) (lf 16107724968) (lf 9076689887159191650340) (lf 963870385950048390)) (node (lf 1548467) (lf 1144001175227056158) (lf 1548467) (lf 1548467)) (node (lf 8523604047) (lf 1080987070233313366) (lf 8523604047) (lf 8523604047)) (node (lf 2089087) (lf 138005084799056) (lf 2089087) (lf 2089087))) (node (node (lf 1400995) (lf 139650191876222) (lf 7969885260326791331908) (lf 1400995)) (node (lf 1614019) (lf 1144037461929738336) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 1130512367516958732) (lf 15906676901) (lf 15906676901)) (node (lf 3457325) (lf 8559928838321111941132) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134560903) (lf 3391851) (lf 8781397854696597929998) (lf 10134560903)) (node (lf 1062952877763674252) (lf 6641602571436743295004) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644899552838074382) (lf 9298122879135705120814) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007368016167116) (lf 1130534358420930582) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11745353871) (lf 1144000075715338268) (lf 882787994900496406) (lf 11745353871)) (node (lf 134702322458773) (lf 864783498035593246) (lf 134702322458773) (lf 134702322458773)) (node (lf 761939) (lf 1135030263614505056) (lf 761939) (lf 761939)) (node (lf 17114783987) (lf 138001057972280) (lf 17114783987) (lf 17114783987))) (node (node (lf 1261056277933637640) (lf 1144008871808360492) (lf 828753596270444582) (lf 1261056277933637640)) (node (lf 4362575925) (lf 131952939434028) (lf 4362575925) (lf 4362575925)) (node (lf 15101321433) (lf 698134917183275016) (lf 15101321433) (lf 15101321433)) (node (lf 3195139) (lf 1130538761970434152) (lf 3195139) (lf 3195139))) (node (node (lf 125906229436549) (lf 1144021520621748288) (lf 8560262136579375169606) (lf 125906229436549)) (node (lf 12027736546106338197510) (lf 1008906383632629804) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577798375) (lf 738675560569667598) (lf 16577798375) (lf 16577798375)) (node (lf 3391803) (lf 7305649320498383061004) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 7231952416195958210572) (lf 1597573)) (node (lf 8486322024707362447522) (lf 138551552344142) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 127557845958792) (lf 1080981569856520236) (lf 127557845958792) (lf 127557845958792)) (node (lf 15638257833) (lf 1107970730014720014) (lf 15638257833) (lf 15638257833))) (node (node (lf 5033271307) (lf 3391869) (lf 1098956382189256718) (lf 5033271307)) (node (lf 1071961176664260774) (lf 7896017197248293535772) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5973254165) (lf 9298023803242437673012) (lf 5973254165) (lf 5973254165)) (node (lf 1144046262788374758) (lf 1130504672680280102) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1946329107) (lf 1008893184392585246) (lf 7305658340891777351716) (lf 1946329107)) (node (lf 7010591510958326464662) (lf 810734799580200990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1663131) (lf 1080987068756918336) (lf 1663131) (lf 1663131)) (node (lf 16577667257) (lf 1071964473856475204) (lf 16577667257) (lf 16577667257))) (node (node (lf 8117414155484147122316) (lf 918841538447507508) (lf 1071964470836232240) (lf 8117414155484147122316)) (node (lf 1564735) (lf 12215189582) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 137997836746760) (lf 1925351) (lf 1925351)) (node (lf 3260687) (lf 675614716265152520) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483134469) (lf 3539285) (lf 1107962482066587660) (lf 2483134469)) (node (lf 1044936279962468488) (lf 1144037459110920259) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59929625468997) (lf 9371756733043346669614) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726059) (lf 137998642053140) (lf 15906726059) (lf 15906726059))) (node (node (lf 13758472331) (lf 878297595318222876) (lf 7231871355800711905300) (lf 13758472331)) (node (lf 12282388627) (lf 8265006121918684200988) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 1080987067951611956) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 1130537658029604902) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838725143) (lf 107215269986368) (lf 828752496758816804) (lf 5838725143)) (node (lf 12953526453) (lf 8265006123018195828766) (lf 12953526453) (lf 12953526453)) (node (lf 16980353229) (lf 1144046260438679628) (lf 16980353229) (lf 16980353229)) (node (lf 2089211) (lf 1098987171132375110) (lf 2089211) (lf 2089211))) (node (node (lf 1843359) (lf 13087719502) (lf 7305793459875714990136) (lf 1843359)) (node (lf 17114325151) (lf 1144026466813460556) (lf 17114325151) (lf 17114325151)) (node (lf 7852630117) (lf 698140415009931276) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 8560262102494514708488) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3514795) (lf 738668407435853838) (lf 1105927)) (node (lf 59926403915789) (lf 1080950782456741916) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097415308) (lf 918829986730311726) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127639725) (lf 1130511268676403222) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25840603750407) (lf 963856087936163868) (lf 972858889278717972) (lf 25840603750407)) (node (lf 101716973740197) (lf 9298122869240100470812) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 1135019268498227276) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549813) (lf 138004547862576) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825393685) (lf 139649252352126) (lf 1071946878650286116) (lf 3825393685)) (node (lf 1564851) (lf 9371909846634584522782) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 1144046261109768278) (lf 17114603743) (lf 17114603743)) (node (lf 115457101795695841518534718) (lf 1130531064315183192) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10773348923200854310916) (lf 107215269249088) (lf 972885277557784644) (lf 10773348923200854310916)) (node (lf 1613893) (lf 6641611587432091074604) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1130522263121756172) (lf 1892455) (lf 1892455)) (node (lf 3178801) (lf 6051198665889813790732) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208351879) (lf 3162479) (lf 1071934784022118414) (lf 11208351879)) (node (lf 61026184060967) (lf 774704903049543708) (lf 61026184060967) (lf 61026184060967)) (node (lf 184723389923404) (lf 9371954891426951331886) (lf 184723389923404) (lf 184723389923404)) (node (lf 9298226494919463764140) (lf 137999715532836) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9597722761) (lf 774706001822973982) (lf 1044917583901753366) (lf 9597722761)) (node (lf 9002839869819446395028) (lf 1144006674933071902) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1007699) (lf 1144052856032051324) (lf 1007699) (lf 1007699)) (node (lf 17114783959) (lf 1062950677531951160) (lf 17114783959) (lf 17114783959))) (node (node (lf 253979) (lf 878307492130979886) (lf 8560172046994641551398) (lf 253979)) (node (lf 4094074925) (lf 918829992770109486) (lf 4094074925) (lf 4094074925)) (node (lf 876645) (lf 698139315229851656) (lf 876645) (lf 876645)) (node (lf 3326211) (lf 1130537662727225452) (lf 3326211) (lf 3326211))) (node (node (lf 8412526037914533249156) (lf 963882483530252364) (lf 1108004263508508752) (lf 8412526037914533249156)) (node (lf 14430036103) (lf 7527136367765052981292) (lf 14430036103) (lf 14430036103)) (node (lf 16040911047) (lf 85221681004558) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 9002749775282748817420) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 8707691942095406694412) (lf 1597575)) (node (lf 101716168335525) (lf 131955757965398) (lf 101716168335525) (lf 101716168335525)) (node (lf 15772262603) (lf 9298167914032467279916) (lf 15772262603) (lf 15772262603)) (node (lf 1908965) (lf 747682760227078164) (lf 1908965) (lf 1908965))) (node (node (lf 11476787339) (lf 3539325) (lf 9076861011850404134926) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 9371756723147742019612) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308438262711205956) (lf 1080976072835170356) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 1144046262788341934) (lf 1130512369261789222) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3557007381) (lf 1134993975838007326) (lf 8781397866791225835556) (lf 3557007381)) (node (lf 9076653869361651826838) (lf 9297969747952281223198) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321741) (lf 1144046259633373248) (lf 6510321741) (lf 6510321741)) (node (lf 15638143161) (lf 1107993270875504708) (lf 15638143161) (lf 15638143161))) (node (node (lf 10551960965571011592206) (lf 131953475477556) (lf 1044943972181000240) (lf 10551960965571011592206)) (node (lf 4228243487) (lf 138550680289404) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 1062934733338279944) (lf 1990891) (lf 1990891)) (node (lf 3490073) (lf 747672310303211528) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3539287) (lf 9076861010750892507148) (lf 4630814725)) (node (lf 11611234443) (lf 139654084190334) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 963870387493060654) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023324234301610) (lf 1130531059751780372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13758472325) (lf 100066027659292) (lf 882786895388868628) (lf 13758472325)) (node (lf 1482805) (lf 7896125283639350624284) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 1144046258828066868) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880243) (lf 138001057775664) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145171) (lf 11275624526) (lf 7969876235535350530084) (lf 118209782145171)) (node (lf 516157) (lf 918821190637289502) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 1135024762163740750) (lf 1826911) (lf 1826911)) (node (lf 8389566573) (lf 118757658394704) (lf 8389566573) (lf 8389566573))) (node (node (lf 1843393) (lf 123157517459552) (lf 8781532985775163473976) (lf 1843393)) (node (lf 11806208975238779568176) (lf 138549740404814) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564517) (lf 1130494775330652172) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 6051171644292049518604) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 738668409583337486) (lf 4764803079)) (node (lf 130303739125925) (lf 100066833694748) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523106831) (lf 9298077843139431333934) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057823917) (lf 85222218137622) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961593097067773902854) (lf 131952335355932) (lf 6125057705276382412822) (lf 9961593097067773902854)) (node (lf 103916265447589) (lf 9371954881531346681884) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288983) (lf 16107618382) (lf 6510288983) (lf 6510288983)) (node (lf 2023543) (lf 138005084799024) (lf 2023543) (lf 2023543))) (node (node (lf 5973155863) (lf 810742495423397932) (lf 9076770951952484466724) (lf 5973155863)) (node (lf 1466539) (lf 1135039058096914462) (lf 1466539) (lf 1466539)) (node (lf 17114587295) (lf 9372081019704308629600) (lf 17114587295) (lf 17114587295)) (node (lf 1148555359906676926) (lf 1071975466825269336) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 95119098552453) (lf 1008911876090257472) (lf 8781623064364780814404) (lf 95119098552453)) (node (lf 15369609413) (lf 819754099771080748) (lf 15369609413) (lf 15369609413)) (node (lf 7047274535) (lf 1130533258238197772) (lf 7047274535) (lf 7047274535)) (node (lf 3309875) (lf 7305577262904345001996) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13356032135) (lf 3195253) (lf 7305793436785970806798) (lf 13356032135)) (node (lf 91277957943850287122169894) (lf 9297933718055750565916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 712787) (lf 864791196093382708) (lf 712787) (lf 712787)) (node (lf 69826438324271) (lf 891802896575283236) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9530605704) (lf 878300893987373086) (lf 7969822184643240591382) (lf 9530605704)) (node (lf 101717107957911) (lf 7527046288075924013086) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810643) (lf 1080976073640476736) (lf 1810643) (lf 1810643)) (node (lf 16577650871) (lf 1130537659237564472) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269899) (lf 107214061289518) (lf 972868784883367974) (lf 1269899)) (node (lf 8389107757) (lf 1144009974139043886) (lf 8389107757) (lf 8389107757)) (node (lf 942183) (lf 738675560167014408) (lf 942183) (lf 942183)) (node (lf 3514795) (lf 1130538762238869612) (lf 3514795) (lf 3514795))) (node (node (lf 1324114368627269666) (lf 131955087138892) (lf 1108016358136594512) (lf 1324114368627269666)) (node (lf 13356277897) (lf 1080969475228434476) (lf 13356277897) (lf 13356277897)) (node (lf 15503777959) (lf 891797947900542990) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 7305658327697637818380) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 828739301008605196) (lf 90119)) (node (lf 127005338443943) (lf 117658683621454) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564237449) (lf 1080976072298299436) (lf 14564237449) (lf 14564237449)) (node (lf 197919140266084) (lf 972855593092710414) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 1122439) (lf 3277175) (lf 8781532962685419290638) (lf 1122439)) (node (lf 96218744414351) (lf 7895990175650529263644) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309182611) (lf 1135007173736103988) (lf 16309182611) (lf 16309182611)) (node (lf 140203907735787) (lf 972867689868099620) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161191059) (lf 878307491057238046) (lf 972859988790345750) (lf 14161191059)) (node (lf 135802102669463) (lf 7084333437505344225310) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827019) (lf 131954280874048) (lf 1827019) (lf 1827019)) (node (lf 135805189939383) (lf 138001863278660) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 85837127663780156267462668) (lf 1135002771931029550) (lf 9076861025044543668262) (lf 85837127663780156267462668)) (node (lf 12685058221) (lf 963869287578779700) (lf 12685058221) (lf 12685058221)) (node (lf 942115) (lf 828747552714588168) (lf 942115) (lf 942115)) (node (lf 3293449) (lf 5534689829625983565832) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 891789697402585100) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 1144031964036055126) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388921925) (lf 819754099905298478) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175145129) (lf 1130504671472320532) (lf 16175145129) (lf 16175145129))) (node (node (lf 42334217674757) (lf 734173611149213724) (lf 6125057704176870785044) (lf 42334217674757)) (node (lf 167130062790700) (lf 1008906382558887964) (lf 167130062790700) (lf 167130062790700)) (node (lf 12544308438262711091220) (lf 131953475567668) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 132507124990184) (lf 1044926383417786406) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 98966516703378) (lf 107213927809068) (lf 972867685371478052) (lf 98966516703378)) (node (lf 106115288719541) (lf 1008906382693105694) (lf 106115288719541) (lf 106115288719541)) (node (lf 761885) (lf 1080981572004003916) (lf 761885) (lf 761885)) (node (lf 135255501242552) (lf 1130522267014070342) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 12819095703) (lf 1144013269854871604) (lf 130849266335792) (lf 12819095703)) (node (lf 12953575583) (lf 1008911880922333248) (lf 12953575583) (lf 12953575583)) (node (lf 1597603) (lf 1130537656016338952) (lf 1597603) (lf 1597603)) (node (lf 3490077) (lf 8560172030501967134728) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 8559955861018387841038) (lf 10000375941)) (node (lf 1417261) (lf 756691609286066204) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 7527136368864564609070) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429788191944845590604) (lf 1130537656821645332) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 112710479093893) (lf 918823944650850332) (lf 7969822183543728963604) (lf 112710479093893)) (node (lf 64325255864357) (lf 963856087936253980) (lf 64325255864357) (lf 64325255864357)) (node (lf 118211661586583) (lf 1008911881861857344) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329300533) (lf 10402529328) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 819742003734659206) (lf 123156577386563) (lf 8560181053094384680996) (lf 819742003734659206)) (node (lf 417835) (lf 963857187447881758) (lf 417835) (lf 417835)) (node (lf 6376054863) (lf 138554572243022) (lf 6376054863) (lf 6376054863)) (node (lf 1139548161054572732) (lf 138004547862608) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 417827) (lf 138550680248444) (lf 1071957873766563896) (lf 417827)) (node (lf 581699) (lf 1144031964371599446) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 882790748511567884) (lf 15638241445) (lf 15638241445)) (node (lf 3309863) (lf 7305550241306580729868) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764917767) (lf 3260777) (lf 9076536752677232869390) (lf 4764917767)) (node (lf 846771849111306380) (lf 1134999475544096796) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644900102929465414) (lf 1144009971320078382) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590573) (lf 1062934734277804054) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745222795) (lf 1135014318951071772) (lf 8560027923010472411158) (lf 11745222795)) (node (lf 103915996881045) (lf 783718704742776862) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272279) (lf 1135024766056366166) (lf 15101272279) (lf 15101272279)) (node (lf 1684415537856004182) (lf 891813891691561016) (lf 1684415537856004182) (lf 1684415537856004182))) (node (node (lf 1261038683465875464) (lf 107213927071788) (lf 882796790993518630) (lf 1261038683465875464)) (node (lf 2056347) (lf 94569274916908) (lf 2056347) (lf 2056347)) (node (lf 6510321745) (lf 129752774959212) (lf 6510321745) (lf 6510321745)) (node (lf 8389402689) (lf 1130534363923857512) (lf 8389402689) (lf 8389402689))) (node (node (lf 99517413499013) (lf 1135012667535679552) (lf 1044943972181082182) (lf 99517413499013)) (node (lf 47834057990151) (lf 9297969755648862617644) (lf 47834057990151) (lf 47834057990151)) (node (lf 7986798631) (lf 1107970729880502284) (lf 7986798631) (lf 7986798631)) (node (lf 3506485) (lf 738667307924226060) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 972854491231944716) (lf 1138821)) (node (lf 100617059360903) (lf 16107724878) (lf 100617059360903) (lf 100617059360903)) (node (lf 118760544960648) (lf 1135001672419491884) (lf 118760544960648) (lf 118760544960648)) (node (lf 16175145191) (lf 1130533258372415502) (lf 16175145191) (lf 16175145191))) (node (node (lf 1384585) (lf 3187075) (lf 972855590743834638) (lf 1384585)) (node (lf 131403384938639) (lf 819754098697338908) (lf 131403384938639) (lf 131403384938639)) (node (lf 5570600981) (lf 7896071253637961613364) (lf 5570600981) (lf 5570600981)) (node (lf 140203907735727) (lf 1107975678689460260) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1220629) (lf 963859941058854942) (lf 9076861016248450646038) (lf 1220629)) (node (lf 105015642742935) (lf 9371729702649489375262) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056403) (lf 1080981571198697536) (lf 2056403) (lf 2056403)) (node (lf 16577896633) (lf 1130531062973005892) (lf 16577896633) (lf 16577896633))) (node (node (lf 12684861581) (lf 864790095440904244) (lf 107757508788272) (lf 12684861581)) (node (lf 16980091053) (lf 1144013272673927220) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 891797947497889800) (lf 1990885) (lf 1990885)) (node (lf 3162383) (lf 7969660047360073564168) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 972854491232206860) (lf 2483101701)) (node (lf 828755251310133384) (lf 131956428505155) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928820162629) (lf 8264952088618760306734) (lf 59928820162629) (lf 59928820162629)) (node (lf 109412288176133265261412394) (lf 891797948303196180) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9887797121270128132100) (lf 878296495806578716) (lf 738671708118220820) (lf 9887797121270128132100)) (node (lf 12282405043) (lf 7527136358968959959068) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254295) (lf 1080981570393391156) (lf 65426915254295) (lf 65426915254295)) (node (lf 1990771) (lf 1071947981182058534) (lf 1990771) (lf 1990771))) (node (node (lf 1237015) (lf 12215189667) (lf 1098968476816900132) (lf 1237015)) (node (lf 12953526455) (lf 7527136360068471586846) (lf 12953526455) (lf 12953526455)) (node (lf 15101305037) (lf 9298167931624653324364) (lf 15101305037) (lf 15101305037)) (node (lf 1040507) (lf 1130533262130511942) (lf 1040507) (lf 1040507))) (node (node (lf 1302685) (lf 107215270101056) (lf 1108004263508508720) (lf 1302685)) (node (lf 17114325175) (lf 1008918477992099916) (lf 17114325175) (lf 17114325175)) (node (lf 7852597349) (lf 1130481581190922252) (lf 7852597349) (lf 7852597349)) (node (lf 3440927) (lf 972852292208951304) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 7231799294908138962958) (lf 13221666949)) (node (lf 59926672416805) (lf 711654508266242076) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062962225558880396) (lf 1080969475362652206) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057873101) (lf 1130494776001740822) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1171471) (lf 85767142006812) (lf 7305793440084505690132) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 1144000075715428380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571270) (lf 963882482657837132) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662517) (lf 127553751547952) (lf 16443662517) (lf 16443662517))) (node (node (lf 963870386419851398) (lf 138549740724348) (lf 972867685371740196) (lf 963870386419851398)) (node (lf 1548459) (lf 8265105202209998159902) (lf 1548459) (lf 1548459)) (node (lf 6375989279) (lf 9298167937122211463254) (lf 6375989279) (lf 6375989279)) (node (lf 8523800687) (lf 135250333057104) (lf 8523800687) (lf 8523800687))) (node (node (lf 1466531) (lf 918841539252813888) (lf 8560181070686570725444) (lf 1466531)) (node (lf 1630403) (lf 138554572603516) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 85221547048972) (lf 16443547845) (lf 16443547845)) (node (lf 3359023) (lf 8781289767206029213708) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208302727) (lf 3195245) (lf 882783596853985294) (lf 11208302727)) (node (lf 1062952877763625100) (lf 819749700650762268) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750412365) (lf 9371909855430677545006) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368016167084) (lf 1098963531296833558) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 96217938911371) (lf 1144021518205829148) (lf 891795194289455126) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 1008898686111711262) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761931) (lf 1144037462869262432) (lf 761931) (lf 761931)) (node (lf 16577880279) (lf 972878684984377400) (lf 16577880279) (lf 16577880279))) (node (node (lf 1261056277933621256) (lf 100067236405294) (lf 7305793449980110340134) (lf 1261056277933621256)) (node (lf 4362575917) (lf 1135001675372658732) (lf 4362575917) (lf 4362575917)) (node (lf 15101305049) (lf 1130480481410842632) (lf 15101305049) (lf 15101305049)) (node (lf 3219847) (lf 1071986464089030764) (lf 3219847) (lf 3219847))) (node (node (lf 6641602578041397330052) (lf 112161125417036) (lf 8781623065464292442182) (lf 6641602578041397330052)) (node (lf 12027736550504384708614) (lf 131953610555436) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257863) (lf 1130493675953225742) (lf 15638257863) (lf 15638257863)) (node (lf 3473723) (lf 738667310071709708) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 7305739392490930634764) (lf 1138823)) (node (lf 8486285992611741450374) (lf 139646433083459) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127557845942408) (lf 9298122878036193493036) (lf 127557845942408) (lf 127557845942408)) (node (lf 15638257833) (lf 698140415546802196) (lf 15638257833) (lf 15638257833))) (node (node (lf 9597722763) (lf 3416479) (lf 1107963581578215438) (lf 9597722763)) (node (lf 1071952929991475342) (lf 8264952078723155656732) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7852466197) (lf 9371810779537410097204) (lf 7852466197) (lf 7852466197)) (node (lf 9372026984762366017710) (lf 882796796832153638) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3557007381) (lf 131952335372318) (lf 747687703466000420) (lf 3557007381)) (node (lf 9076653869361651925158) (lf 7896017198347805163550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956932425629850) (lf 9298167925027583557696) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16443580633) (lf 1130534361507938372) (lf 16443580633) (lf 16443580633))) (node (node (lf 1302559) (lf 963869287243235380) (lf 1107993268392067120) (lf 1302559)) (node (lf 4362592303) (lf 117659959361622) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 972862740790706184) (lf 1990887) (lf 1990887)) (node (lf 3227927) (lf 7969669054559328321544) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 8560262104693537964044) (lf 4630618117)) (node (lf 1044936279962452104) (lf 138554572562556) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928551661581) (lf 864791195690729518) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 972862741596012564) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293049483) (lf 810737553593761820) (lf 747678907372978196) (lf 95118293049483)) (node (lf 16308953267) (lf 1080969474154692636) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215151174) (lf 9298167918430513791028) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662547) (lf 1107976778201088038) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256777031044682629126) (lf 112161461657676) (lf 8560118002699601379364) (lf 10256777031044682629126)) (node (lf 12416622761) (lf 1080969474288910366) (lf 12416622761) (lf 12416622761)) (node (lf 14832738461) (lf 9372081008709192351820) (lf 14832738461) (lf 14832738461)) (node (lf 2056435) (lf 1130537660177088582) (lf 2056435) (lf 2056435))) (node (node (lf 1581213) (lf 117659959320662) (lf 882806687403638840) (lf 1581213)) (node (lf 9371810785588483047582) (lf 117659019165774) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7315693637) (lf 1130485979237498892) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 9076861008551869251592) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3539297) (lf 6789140487533087719438) (lf 1006706695)) (node (lf 90671650296583557193433100) (lf 9297870667660967264284) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523139655) (lf 7896125293534955274286) (lf 44535523139655) (lf 44535523139655)) (node (lf 130307900154029) (lf 891797948437413910) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43432789794823) (lf 963877533110681628) (lf 1044916484390387732) (lf 43432789794823)) (node (lf 101716973740181) (lf 9371909845535072895004) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061472918) (lf 1144026467752984652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443547829) (lf 130852286480432) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972877333) (lf 139651064332414) (lf 1098968476817162276) (lf 5972877333)) (node (lf 1564843) (lf 1080987066475216926) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 9372081014206750490710) (lf 15101321375) (lf 15101321375)) (node (lf 1148555360443678942) (lf 1062968269717995608) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10773348927598900822020) (lf 963875884313002048) (lf 1044942872669454404) (lf 10773348927598900822020)) (node (lf 6778626117) (lf 7084333445201925619756) (lf 6778626117) (lf 6778626117)) (node (lf 7449944167) (lf 1044920335097200652) (lf 7449944167) (lf 7449944167)) (node (lf 3211569) (lf 6124985642184786214924) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355835527) (lf 3244399) (lf 7231952417295469838350) (lf 13355835527)) (node (lf 61026184060943) (lf 7895981168451274506268) (lf 61026184060943) (lf 61026184060943)) (node (lf 184724396580942) (lf 1135039059170656302) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298240007367613317292) (lf 828752501791981604) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1171597) (lf 878296495940796446) (lf 1107967979624464406) (lf 1171597)) (node (lf 9002857884217955877012) (lf 6641602572536254922782) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 679963) (lf 918839882334961728) (lf 679963) (lf 679963)) (node (lf 17114783927) (lf 1130533261190987832) (lf 17114783927) (lf 17114783927))) (node (node (lf 1286299) (lf 918829992434565166) (lf 9002893904764476096550) (lf 1286299)) (node (lf 4094074909) (lf 95668786544686) (lf 4094074909) (lf 4094074909)) (node (lf 942181) (lf 1130484879457419272) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 1108015258624950299) (lf 3350935) (lf 3350935))) (node (node (lf 8412526040113556504708) (lf 1008918473160097859) (lf 1099005860212703312) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 864785691690139692) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 828747553117241358) (lf 16040911015) (lf 16040911015)) (node (lf 3375425) (lf 9076536751577721241612) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 7305793435686459179020) (lf 1204363)) (node (lf 92919941079177) (lf 131955757334595) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980235) (lf 9371954890327439704108) (lf 13758980235) (lf 13758980235)) (node (lf 15638241449) (lf 1130494775867523092) (lf 15638241449) (lf 15638241449))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 6789077440436839301140) (lf 7453250302387237781643)) (node (lf 35737416622125) (lf 864791194482769948) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544200349672228290580) (lf 9298077846437966217268) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 1144045712696983726) (lf 91269867634726) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516339626131) (lf 1135014319085289502) (lf 828752495148138532) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 9371756724247253647390) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389402717) (lf 9372081002112122585152) (lf 8389402717) (lf 8389402717)) (node (lf 135256306680024) (lf 1130538759554515012) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 10551960982613777399830) (lf 1135006073083625524) (lf 1071965570347876400) (lf 10551960982613777399830)) (node (lf 8523341871) (lf 139650191917182) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 1130533257969762312) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 1062924286098276360) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 6051198666989325418510) (lf 9463472261)) (node (lf 15772000427) (lf 139654083887171) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871749) (lf 1008906383766847534) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 1062934734143586324) (lf 1941613) (lf 1941613))) (node (node (lf 11611119757) (lf 107214598799388) (lf 81369229557780) (lf 11611119757)) (node (lf 31339638579237) (lf 8265060165114212745244) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415303) (lf 9372080995515052818484) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056519836713138) (lf 107762541953072) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615985488007) (lf 13087604814) (lf 8560172045895129923620) (lf 100615985488007)) (node (lf 1007677) (lf 7896125284738862252062) (lf 1007677) (lf 1007677)) (node (lf 6510338135) (lf 1144031961552699470) (lf 6510338135) (lf 6510338135)) (node (lf 68727329366077) (lf 138003205521488) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 123158188507292) (lf 123157516910659) (lf 891813886658396216) (lf 123158188507292)) (node (lf 12953575609) (lf 139649252048974) (lf 12953575609) (lf 12953575609)) (node (lf 6778560549) (lf 85221546786828) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 6124958620587021942796) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543626759) (lf 3342691) (lf 7969732108252646506510) (lf 1543626759)) (node (lf 103915460010125) (lf 864783497901375516) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232238784527) (lf 9371864819434403758126) (lf 52232238784527) (lf 52232238784527)) (node (lf 139104396091597) (lf 137998776270870) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9961593105863866925062) (lf 131951864864796) (lf 738672805482364950) (lf 9961593105863866925062)) (node (lf 103916265447573) (lf 1135039057962696732) (lf 103916265447573) (lf 103916265447573)) (node (lf 729175) (lf 138550679928910) (lf 729175) (lf 729175)) (node (lf 69826975260759) (lf 135250333057072) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3825377289) (lf 878307491996762156) (lf 8781695104366632828964) (lf 3825377289)) (node (lf 1466523) (lf 1144046257351671838) (lf 1466523) (lf 1466523)) (node (lf 1144037465621446814) (lf 1144052859924365436) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9408965512754617893054) (lf 1130534362850115672) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125905692598437) (lf 131954281570368) (lf 8707908145663846449220) (lf 125905692598437)) (node (lf 13758931077) (lf 7084360466799689891884) (lf 13758931077) (lf 13758931077)) (node (lf 7986864231) (lf 1071941932861472780) (lf 7986864231) (lf 7986864231)) (node (lf 3326259) (lf 666609716033650700) (lf 3326259) (lf 3326259)))) (node (node (node (lf 7305658333200028598407) (lf 3309941) (lf 882783597659455502) (lf 7305658333200028598407)) (node (lf 91277957880799342247591950) (lf 9371720694350722990108) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 942163) (lf 918834391621926964) (lf 942163) (lf 942163)) (node (lf 69826438291503) (lf 891802894427799588) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1204243) (lf 100066498166814) (lf 8560117995003019984918) (lf 1204243)) (node (lf 105015777091751) (lf 8264916051025648255006) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810635) (lf 9298077853035035983936) (lf 1810635) (lf 1810635)) (node (lf 140204310421687) (lf 891820488761327684) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1286173) (lf 963865988708352046) (lf 1044926379995037734) (lf 1286173)) (node (lf 8389107741) (lf 100067639099444) (lf 8389107741) (lf 8389107741)) (node (lf 843843) (lf 747682759421771784) (lf 843843) (lf 843843)) (node (lf 3547567) (lf 1099009161364930670) (lf 3547567) (lf 3547567))) (node (node (lf 10847144907794593103878) (lf 1135019264605519939) (lf 9076861052532334362712) (lf 10847144907794593103878)) (node (lf 15638143175) (lf 9298023798844391161900) (lf 15638143175) (lf 15638143175)) (node (lf 9076870068535266164902) (lf 1130512367651176462) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 747674509326467084) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548871) (lf 3342661) (lf 882782497342357516) (lf 548871)) (node (lf 100616656707719) (lf 117653516173379) (lf 100616656707719) (lf 100616656707719)) (node (lf 15637979273) (lf 9371864818334892130348) (lf 15637979273) (lf 15637979273)) (node (lf 197919140266084) (lf 1044920335231418382) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 11342520453) (lf 3309943) (lf 9076680867865308987406) (lf 11342520453)) (node (lf 131403384971431) (lf 8264925057125391384604) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089988771729391762) (lf 1144014372990861364) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 132507192090799) (lf 1044925283906158628) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013723795) (lf 918821190502998046) (lf 1044917583902015510) (lf 12013723795)) (node (lf 100617327796375) (lf 8264925058224903012382) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056415) (lf 1135012667535769664) (lf 2056415) (lf 2056415)) (node (lf 9372058511608756486326) (lf 972885282054144068) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10537312397) (lf 100067639058484) (lf 882806686598234160) (lf 10537312397)) (node (lf 12685058205) (lf 1008905283852566580) (lf 12685058205) (lf 12685058205)) (node (lf 106994141370981130044981282) (lf 1130504670667014152) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 6051198663690790535176) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3293521) (lf 7969885229540465754124) (lf 1089541)) (node (lf 101716168319113) (lf 1144031961552699459) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535388921869) (lf 7084360467899201519662) (lf 44535388921869) (lf 44535388921869)) (node (lf 1908905) (lf 882786895388696596) (lf 1908905) (lf 1908905))) (node (node (lf 42334217805837) (lf 711654507528044572) (lf 738671705970737172) (lf 42334217805837)) (node (lf 1466419) (lf 131953610424348) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1135006070466002996) (lf 1761367) (lf 1761367)) (node (lf 16175186156) (lf 1130531060959739942) (lf 16175186156) (lf 16175186156))) (node (node (lf 98966046916740) (lf 95668787241006) (lf 1044925280483147812) (lf 98966046916740)) (node (lf 101717107974313) (lf 131953610440734) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389369933) (lf 9298122895628379537484) (lf 8389369933) (lf 8389369933)) (node (lf 134155989614776) (lf 1044943975603830854) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 14966579351) (lf 1144021519816441908) (lf 134148203872304) (lf 14966579351)) (node (lf 17114341567) (lf 131954281611328) (lf 17114341567) (lf 17114341567)) (node (lf 8929278100447367282850) (lf 1107970729612066824) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 891787498379329544) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3539291) (lf 6051207674188580175886) (lf 11074117765)) (node (lf 26941055131685) (lf 6346391615862070296604) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 864786791201767470) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788191944845590572) (lf 1130538756333289492) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 112711552835717) (lf 918820090991370268) (lf 8707691946493453205524) (lf 112711552835717)) (node (lf 64325255864341) (lf 1008892084881047580) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804653068487) (lf 131954281726016) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566517) (lf 16844980272) (lf 8389566517) (lf 8389566517))) (node (node (lf 963857191810515078) (lf 123158389915744) (lf 8707755005684329529380) (lf 963857191810515078)) (node (lf 94905178124558540946620442) (lf 131951999172638) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 139654083887182) (lf 8523604055) (lf 8523604055)) (node (lf 1139548160517701820) (lf 130852286480464) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1351843) (lf 138550679928899) (lf 9076861034940148318264) (lf 1351843)) (node (lf 614467) (lf 131956429095008) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 1130511268005314572) (lf 16443613413) (lf 16443613413)) (node (lf 3326247) (lf 639588118269378572) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 7231871352502177021966) (lf 4765048839)) (node (lf 1062952877763674276) (lf 1144006674798854172) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100948774286038799349235726) (lf 8265105211006091182126) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307497500845) (lf 1130533258909286422) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671480967) (lf 1144000075715076124) (lf 747680006884605974) (lf 10671480967)) (node (lf 134702859460773) (lf 810740302507048990) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777879) (lf 1144031965311123542) (lf 1777879) (lf 1777879)) (node (lf 1684411689229664342) (lf 1130512370469748792) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 1261056275651919880) (lf 1008900880973979692) (lf 91264834207782) (lf 1261056275651919880)) (node (lf 9224227824150015983770) (lf 963864889532268588) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510288977) (lf 138004682096667) (lf 6510288977) (lf 6510288977)) (node (lf 3162371) (lf 1099005862830047336) (lf 3162371) (lf 3162371))) (node (node (lf 125906229502117) (lf 1135014321366990912) (lf 1098987168514834502) (lf 125906229502117)) (node (lf 12027736550504854511682) (lf 9371756731943835041836) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 6912794663) (lf 698139315632504846) (lf 6912794663) (lf 6912794663)) (node (lf 3277113) (lf 6789140486433576091660) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1044912086343614476) (lf 1204357)) (node (lf 127005875364007) (lf 138546787237923) (lf 127005875364007) (lf 127005875364007)) (node (lf 127556637982856) (lf 1144008871808450604) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175145191) (lf 1071941932995690510) (lf 16175145191) (lf 16175145191))) (node (node (lf 1138699) (lf 3219847) (lf 1044913185855504398) (lf 1138699)) (node (lf 131404458745999) (lf 7084360458003596869660) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241853509) (lf 8265006135112823734324) (lf 6241853509) (lf 6241853509)) (node (lf 140203773485231) (lf 91269867372582) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3556941843) (lf 963857187447791646) (lf 747687701318516772) (lf 3556941843)) (node (lf 135802505322663) (lf 819754098831556638) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728667) (lf 9298122889031309770816) (lf 1728667) (lf 1728667)) (node (lf 16577798361) (lf 1062957274601717828) (lf 16577798361) (lf 16577798361))) (node (node (lf 14832345229) (lf 864790088998453300) (lf 1044942872669356080) (lf 14832345229)) (node (lf 16980091037) (lf 105565331456064) (lf 16980091037) (lf 16980091037)) (node (lf 1876163) (lf 1130512367248523272) (lf 1876163) (lf 1876163)) (node (lf 3211535) (lf 8707529810309797806088) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630585349) (lf 3473749) (lf 1044912086343876620) (lf 4630585349)) (node (lf 1044936279962468516) (lf 131956429316192) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535388872717) (lf 1080962878292787246) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 1130512368053829652) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537246859) (lf 783715955829489692) (lf 7969732111551181389844) (lf 10537246859)) (node (lf 12148170899) (lf 864776895597117468) (lf 12148170899) (lf 12148170899)) (node (lf 65426781003847) (lf 9298122882434240004148) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986913395) (lf 1130534359494672422) (lf 7986913395) (lf 7986913395))) (node (node (lf 2080563219) (lf 13087719592) (lf 1107975676205858852) (lf 2080563219)) (node (lf 12416639145) (lf 864777995108745246) (lf 12416639145) (lf 12416639145)) (node (lf 16980386013) (lf 9371954907919625748556) (lf 16980386013) (lf 16980386013)) (node (lf 1007723) (lf 1071965573368102982) (lf 1007723) (lf 1007723))) (node (node (lf 12953313437) (lf 112163273752652) (lf 1071984262045827120) (lf 12953313437)) (node (lf 12819226783) (lf 131955086917708) (lf 12819226783) (lf 12819226783)) (node (lf 7047258181) (lf 698139315498287116) (lf 7047258181) (lf 7047258181)) (node (lf 3473695) (lf 1098953083654373384) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221798021) (lf 3440993) (lf 675618014800035854) (lf 13221798021)) (node (lf 33538393350157) (lf 7895918118056491204636) (lf 33538393350157) (lf 33538393350157)) (node (lf 1062970472097464460) (lf 9298023799943902789678) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057873069) (lf 85222217875478) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 25840603750411) (lf 107212853329948) (lf 882786896194338836) (lf 25840603750411)) (node (lf 93091568025196665124454420) (lf 8265105201110486532124) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8191327264458147414166) (lf 1008918478931624012) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664576181) (lf 138004279394352) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7896026205551422750854) (lf 138549740404803) (lf 1044925280483409956) (lf 7896026205551422750854)) (node (lf 1548443) (lf 1080981568916996126) (lf 1548443) (lf 1548443)) (node (lf 8523603999) (lf 9371954913417183887446) (lf 8523603999) (lf 8523603999)) (node (lf 69826975227999) (lf 138005219033168) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1351717) (lf 105558351282211) (lf 9002902928456405270596) (lf 1351717)) (node (lf 1663171) (lf 139654084231294) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 137998105182220) (lf 16443547813) (lf 16443547813)) (node (lf 3457327) (lf 9076437672385918910476) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355786375) (lf 3244397) (lf 78070694674446) (lf 13355786375)) (node (lf 1433647) (lf 7084324429206577840156) (lf 1433647) (lf 1433647)) (node (lf 1513262256791076940) (lf 1080987067548958766) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 8855504637150434525356) (lf 747687708499165220) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 96217938911367) (lf 92369916772382) (lf 82468741185558) (lf 96217938911367)) (node (lf 9002857885867424759972) (lf 131952670916638) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778323) (lf 138554572718204) (lf 778323) (lf 778323)) (node (lf 16577880247) (lf 1044936279022436408) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 107214598946862) (lf 882796791798988838) (lf 1269787)) (node (lf 4362575901) (lf 1144008874627416108) (lf 4362575901) (lf 4362575901)) (node (lf 123709958095064) (lf 698136016694919176) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293443) (lf 1130534364192292972) (lf 3293443) (lf 3293443))) (node (node (lf 8412526040113757855906) (lf 112163272900684) (lf 9076861042636729712710) (lf 8412526040113757855906)) (node (lf 98531217821735768159698950) (lf 1135007173199233068) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257831) (lf 747682759824424974) (lf 15638257831) (lf 15638257831)) (node (lf 3506491) (lf 7969732107153134878732) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 828739302619283468) (lf 1204359)) (node (lf 8486322021408760414342) (lf 139651063988302) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 9371909854331165917228) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 1130485979774369812) (lf 16175145189) (lf 16175145189))) (node (node (lf 11476770955) (lf 3441021) (lf 8560262105793049591822) (lf 11476770955)) (node (lf 1071961176664260750) (lf 1080962877084827676) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6241689621) (lf 7896125296833490157620) (lf 6241689621) (lf 6241689621)) (node (lf 1080995317913796782) (lf 1130511269750145062) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 237589) (lf 131951999082526) (lf 7969741127546529169444) (lf 237589)) (node (lf 9076653869361651925142) (lf 8264952079822667284510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 9371954901322555981888) (lf 1810525) (lf 1810525)) (node (lf 16443580601) (lf 1098986071620747332) (lf 16443580601) (lf 16443580601))) (node (node (lf 34636696838159) (lf 963869282075697204) (lf 108857020432432) (lf 34636696838159)) (node (lf 4362592287) (lf 123157517500512) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 1044920334828765192) (lf 1892547) (lf 1892547)) (node (lf 3408153) (lf 738665108900970504) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 8707908114877520871436) (lf 2483200005)) (node (lf 3154485291) (lf 138554572243011) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 918834391219273774) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 1130522263658627092) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835723) (lf 810733699330375708) (lf 8560036929110215540756) (lf 112711552835723)) (node (lf 16308920467) (lf 9298023790048298139676) (lf 16308920467) (lf 16308920467)) (node (lf 103366625961301253300994070) (lf 9371954894725486215220) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662515) (lf 1130538757541249062) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985488019) (lf 112163273637964) (lf 7305793448880598712356) (lf 100615985488019)) (node (lf 12953526441) (lf 9298023791147809767454) (lf 12953526441) (lf 12953526441)) (node (lf 16980353181) (lf 1008923970718318670) (lf 16980353181) (lf 16980353181)) (node (lf 2056427) (lf 1107994370387132486) (lf 2056427) (lf 2056427))) (node (node (lf 1843357) (lf 117659958689859) (lf 8560172056890246201400) (lf 1843357)) (node (lf 1581121) (lf 123156577386574) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 738675560435449868) (lf 7315693605) (lf 7315693605)) (node (lf 3195173) (lf 5460875833932270125068) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543577607) (lf 3162467) (lf 7231862345302922264590) (lf 1543577607)) (node (lf 90673421238059478307651596) (lf 9371657643955939688476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523139599) (lf 8265060175009817395246) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104396091621) (lf 1130512368188047382) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 43433863667727) (lf 1008895937198424092) (lf 8560262109091584475156) (lf 43433863667727)) (node (lf 99517816152213) (lf 1080987066340999196) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 117659958689870) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461493) (lf 138004682096688) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3825393673) (lf 783720904101576748) (lf 1107975676206120996) (lf 3825393673)) (node (lf 1564827) (lf 9298167906335885885470) (lf 1564827) (lf 1564827)) (node (lf 17114587351) (lf 1135039062526099552) (lf 17114587351) (lf 17114587351)) (node (lf 1148555360443678910) (lf 1130533263338471512) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88255274414894044026257412) (lf 963875879145463872) (lf 1071964470836330564) (lf 88255274414894044026257412)) (node (lf 5167947781) (lf 7527055302971760164908) (lf 5167947781) (lf 5167947781)) (node (lf 7986815079) (lf 1130531059214909452) (lf 7986815079) (lf 7986815079)) (node (lf 3244337) (lf 666609713886167052) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 828740402130911246) (lf 11208417415)) (node (lf 61026049777679) (lf 8264916049926136627228) (lf 61026049777679) (lf 61026049777679)) (node (lf 184724396580940) (lf 1144046258425413678) (lf 184724396580940) (lf 184724396580940)) (node (lf 1957999) (lf 882795697320525860) (lf 1957999) (lf 1957999))) (node (node (lf 1171593) (lf 783713201077731358) (lf 7305739397988488773654) (lf 1171593)) (node (lf 9002857885867424645268) (lf 819749700784979998) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 104576584825608356753915930) (lf 7896125303430559924288) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577781975) (lf 1071957876786708536) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302683) (lf 918841538044854318) (lf 891803991053746214) (lf 1302683)) (node (lf 8389107765) (lf 1008901985317683246) (lf 8389107765) (lf 8389107765)) (node (lf 827459) (lf 698140414741495816) (lf 827459) (lf 827459)) (node (lf 3449251) (lf 1108015261108060268) (lf 3449251) (lf 3449251))) (node (node (lf 1368103) (lf 1008918479804039244) (lf 1108013059601662032) (lf 1368103)) (node (lf 14564253893) (lf 7896071249239915102252) (lf 14564253893) (lf 14564253893)) (node (lf 16577781959) (lf 882790748645785614) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 6789149493632830849036) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597579) (lf 3457359) (lf 882782498147827724) (lf 1597579)) (node (lf 128104447402149) (lf 1135024764781297750) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772246155) (lf 1135039059036438572) (lf 15772246155) (lf 15772246155)) (node (lf 15638241449) (lf 85222083657748) (lf 15638241449) (lf 15638241449))) (node (node (lf 1155085) (lf 3383707) (lf 7231799298206673846292) (lf 1155085)) (node (lf 167129056133164) (lf 918834390011314204) (lf 167129056133164) (lf 167129056133164)) (node (lf 12544308438262711205908) (lf 9371864822732938641460) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 132507192107241) (lf 137999850012710) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516339626117) (lf 1144001175226966046) (lf 882795691481890852) (lf 99516339626117)) (node (lf 1515577) (lf 864791194616987678) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 131955086180428) (lf 6510321693) (lf 6510321693)) (node (lf 135256306679992) (lf 108862053679174) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10551960982613777399822) (lf 1135006070465912884) (lf 1107994367903711280) (lf 10551960982613777399822)) (node (lf 8523341855) (lf 918839888374759488) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 1071941932593037320) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 828737103596027912) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 6789068429939049660430) (lf 10000343173)) (node (lf 11745452171) (lf 139654084452478) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 131953610571822) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478797) (lf 1130533258775068692) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13758603405) (lf 864780749122306076) (lf 1062930883168043028) (lf 13758603405)) (node (lf 31339638579221) (lf 1080976071224557596) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441649815) (lf 918839889314283584) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 138001863180336) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532423) (lf 117659019796566) (lf 9076680879959936892964) (lf 118208171532423)) (node (lf 516147) (lf 1080976071358775326) (lf 516147) (lf 516147)) (node (lf 6510338127) (lf 131956428505166) (lf 6510338127) (lf 6510338127)) (node (lf 114852565098911132447113276) (lf 127553751547984) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 303139) (lf 16107618467) (lf 972878680488017976) (lf 303139)) (node (lf 12953559225) (lf 1008923975550238806) (lf 12953559225) (lf 12953559225)) (node (lf 15906709733) (lf 137998104920076) (lf 15906709733) (lf 15906709733)) (node (lf 3162407) (lf 639588116121894924) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617368583) (lf 3178857) (lf 8560027918612425900046) (lf 2617368583)) (node (lf 130304812884133) (lf 918826693429919772) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028331806735) (lf 1008901980485697582) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091565) (lf 972859991139221526) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961593105864873598986) (lf 131954482839580) (lf 7231862349700968775702) (lf 9961593105864873598986)) (node (lf 101716973625493) (lf 1144046257217454108) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288983) (lf 139650191573070) (lf 6510288983) (lf 6510288983)) (node (lf 69826975162455) (lf 138005219033136) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 5972860937) (lf 918828892922937388) (lf 9003056033251550101540) (lf 5972860937)) (node (lf 2056371) (lf 9372080983420424912926) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 85221278965768) (lf 1843297) (lf 1843297)) (node (lf 8523849825) (lf 1062977065811017832) (lf 8523849825) (lf 8523849825))) (node (node (lf 99517145063557) (lf 131954280783936) (lf 8781695121958818873412) (lf 99517145063557)) (node (lf 1026932878448541828) (lf 7527082324569524437036) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927751) (lf 1130534357749841932) (lf 7449927751) (lf 7449927751)) (node (lf 3375413) (lf 6051207673089068548108) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3162487) (lf 7969876223440722624526) (lf 1122313)) (node (lf 91277957943850287122169870) (lf 819750800162406428) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839151123) (lf 100067638362164) (lf 5839151123) (lf 5839151123)) (node (lf 69826438094895) (lf 1130512369127571492) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1543675923) (lf 107214598815774) (lf 7305793441184017317910) (lf 1543675923)) (node (lf 105015777091735) (lf 1080958479172468766) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056413) (lf 9371864829330008408128) (lf 2056413) (lf 2056413)) (node (lf 135805995245751) (lf 891820486613844036) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10478164980977407000588) (lf 1008901980485607470) (lf 1071947978161913894) (lf 10478164980977407000588)) (node (lf 12953559221) (lf 864790095776448564) (lf 12953559221) (lf 12953559221)) (node (lf 843811) (lf 1130494775062216712) (lf 843811) (lf 843811)) (node (lf 3178761) (lf 1108016360619688046) (lf 3178761) (lf 3178761))) (node (node (lf 1324114368157466630) (lf 1135019269370642508) (lf 9076861061328427384936) (lf 1324114368157466630)) (node (lf 14564253833) (lf 9371810775139363586092) (lf 14564253833) (lf 14564253833)) (node (lf 1908841) (lf 85221681266702) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 8560036924712169029644) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p39909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c38a808122ae45543c385e30d5e4e0e3f988890dc64e063a5874d22a61a7c931537f8d3e1a5a9bed365229921ee8a7887b26f70ff48a686e922661c5c8aa849126e14de63cf87aaa6ef09041b3537187f244e2969d2d310011ba61fe86e582c645322bdc6e90af61b929b7c1c126b717940ff487ba2a2453c8a0887b26b54d462f7928e90f7016c9b280810f0a21243ec87870fe6204c3c0888f10f60f149b591150bde4dbc8ab932921c64a3c899871522aa1abc39d86c905760b1c85681012246049c1dc804526a20a929b7d36b222a016c9b280810f0a21243ec936f21c64dc4181815722654dd644a9373909a15a29b8c5ef0392085c10c822304de448c9b69132a6df17bc0e4928f062244cc10c826f22464db61dc82a2a6d7016c9b2936981021e1442487c526cf07042f381fea6cb00bc2019138a6c709c40fe535ba6aa4d6c88a871126bd4d8613780f0a6bf45042f381c1229a016c8ab934d102221243e281fea6bb20449a181fca6b745342f7935526b34a3c9abc15921c54d568a6935382c644ca9a8c2511fd94d3e0c3804525594d361e285e309520fb29a5d32d0f8d4d260c3800b002e048a9a3d24310154d161718126a68721243e253418a0a112299fc5ab0c0d4cf62f887072677166c34e5339a666181a99bc607266b4b94999d2b910bd4cc613981fc89ab062433844d389a6140c26a532f8d6617342d3532d8fe621a4301532b805a00a47f653298bc612cc1f65327808a007404b82d506cd4c960d392fc863721243c2431986320d4c18d4037837e00da17bc1c105ed4c8e1378698a64307040ff92c90c114c7e3ac869ca63b070413881fd2637036498cc7c3262f220c3c85315801e002c0a253138016051a17bc5db00c607fa179c2f706960bca920c07b24814c462c386e110b2223c440530fa61a324c1bd8bdca61b0dc41b5836d17c94c2e98587650ec62f42985cbc90ec22f2a0a6c4ff09f20eb43ac4149829a005c0a453098dea4a2a983c5d70b5a1abc300885f111a21fc3714675838e011c0f64671820204822c5c6750b1619c23e5c8790f954c162ec8606a60708dc13f53018ba207d297fc3a906254bf60808146a5f71fcc43452f98b9248aa0e9c1bf0066094c0e952f78202049a97ac62f0ce54bce0e492f18bf20862977c3cb0a5a0f7a3f8c3470ffa1fc2976c88f10f50b5616a8120a5d7072c11d8024a58b016c96252e98032169a973c5e725cb0f141f552e3878a019c1f652e1855a0d9a96fc34f06c2099296ec04d02454b6e0e485f50b4d4b6634d877ea5af08842fa806d04294b5604087b78f6e4b4e4478780a5a3218c967c8830fad4b3630292cb83fa4b2634d885e904f212441347d3911a1f4a963d2b910414b161e283eb25870204404888d0efd4b0624d8897912e20b6445882c8d73169c39a86b90a294afe0df923b03ad4af61e183d8a5770f141f352b9911a202295bc5010a26112a95ac1bf03a54ace14886968d6b1cd435a52b1878616bc1ec46b58d6a145201bc2c30b6200dc0ea52af8b5e181a956c10102451d6e2ad83b30eb54aae39985570e061d62954c75706060a62953c1730736035c0cf52a58c421aaa951c7330dd61d62950c4b9253f1ddc3d6529d9a2635643b08d568e8f14cc3a3529b8e621d143a386b30b8e169a092c125001e04aa94cc1c70082173c170822703e51db6004876d0ed54a5e31a8420a52701e494952958e661bac3ac85030d791e664458798a5270f3426585f707e94a461d8875ca51f07241808223042d4a362d881d2a5170eb43ab52898baa1822943c6e7250b15d43035283856a0d9a940c2ad062949fe0268126a4fb00740a3527b8202052a3aec7330eb949e61e581c7009e009243ec5c908860f7a439c88d10e51dc63b8887ca4ef38447078514a4eb49c4430527390922012938c88f0f6d48f608183668f7b040402582eb024d1dd63ba87bc813b05ec04e47a9a47a1ea2937c5f30bf60a4a936c5430a9a3022935c3a30781495e92b87a888cf119c934c7790f5d499e2e5866ea4cb1ccc3ad52638c5e1a4a930c733043217d42fc875ca4bf17e410b525d8392086292dc107028949660808144a4af227c425525584720a5a929c3cd07e949461e6924f8bf60fd2926c1c90bf60862925c52d08954926401878b91061e2a40dc89f103521be441886ea48f0e24922c7310e8d490e4478800a48317ec10b523f800e00042da864907b221bc4418802906b227c41a481f8f3e21323bcc779103d1f2644a87c8a47b227c44847778eee20e291dc80510921eea91cc381243948de3138414a46b1f8c44587a0a4670cdc31387248eaf1ccc3ab5231800e00042d783d9245f181c916c801111e2182915c62f0cd948a62f88692a44f08e414952258b2a166c34952238b12162c34952218ef6226290fc1cb039a0d9a90ec23904d50a6e066829aa4371fdc3cfc8950f3d48660ec838504c91f8644a87e0a42f0f3c1e88514a42b11ec25c5213855a215e11c838506cd1fee0b8852b03011a6e44687be8d331a642c9869a8efb1df43fd47698ed2215c2c347cf90f21f3a3e6c89f0f994846080802491272254449520f8fea483644f87a88f63214c3d8489d913e2272905c34b06291e961c282668ef71dec3d2520982e2147c1b78180a40f05cc2a183970339481631d83610a29) (ReplayFast.packedGroup 6 0x21dc3f3811906454f46036822125e14f3e3f987c6a79306b492c53c382024f24408884910ce16cc2ec92af260a4f0c99f9289227216a48aa915122a60f2c317927f0d9a4b6a9e4c1a500da16cc2ec83c507da4d34253915727230c440a55389883a113a9aec21705f30be41b35357834a16cc2d793aea5970704944827325954b360e0827325994a4643386048f7f1efc0ff4839860205548714575842e17d48a9874d0c0215d4370449784de05240ca80eb20b64c74231880d262e03821f5c557252100e601c83c50f821f1c44787f31002204c1ec83ed07d6125c2468545083213dc41c84b8a6a74d2c9b7525f83920c4492f532b81ee06920c6c18d01954c9e0e483030bf2084a095c2dd031204aa978c1c9271120ae44a882aa437486c1dd524f878a4f4a35ac6b50a2a042424341a5834a448a7ccc1c103fd1e360e0931d04ee4d723c2c07703920c4497841a59f3216cc3c2924f094e4e448a09353034a4f243c6911502b2438c26591570bb607040ff87c70fe621a444492868f1b49049ab41a5a6a63e643c2924f094e4e448a083cd0b6617fc7418e810462072403d815921c6132c1809157249a175c137815f215a040492c8195034a068c82d80550f1a0204013932b004a061c99382dd0ce11e362d987870efe1fcc44688690f1a4abc06c9139011e4f360268024a6a73e649a98784a72316cc1e285d900b60fb4408880910922234433877f27864e448aa524f8b663e643c293d527a2493c9e4815921c6490488a85db279a1f1c3f9886902be42b408092af0c0e44e42d6915505c649fa920c1c924814f362d985db079a4f349e783f4a49f4f541e685b30bfe493c11853d1a7aa0f347cc913302ae438c03c93d100f216cc94991570bae49449909114a49f01ec92753d58b661e1426c85ff08254f4e25583eca79f17ec2f9911522a64cc60e093308f0b45342738785079a45347cc93cf00a64f4602c924f22294f3e1fb91390b664eee2d793bb0c154f362d9807b00ea44549e3905aa79301649e481c922294f2e27b88399072222c42053c980b2015c88a90e324830c0492053c78bb64d8a9e2c07524a54f062d793bf8baa18123c2d14d1f3216cc8a093c50e3245549e1886710921e149df805b078a1c4c8ab85b30e3245549e1885f111a202499490e30bb20fb4253886710921e143df8101277644e4026812706524f040a5911500e24d8c82d53c59f3244cc0ae8f99228244cc0ab90e300b616cc2ec90ad269e4cac04087870fe621a43045375a6ea20aa9e1c5ad26094e262fc9388a78316cc2eb83c500b60fb499484a721c601dc0a58101277f42b402d93bd805602029ddc02f10ce4ee6424878501014ede03d9250a76b1dfc040532da45a4c1297dd32d0f0d131e97d87868987131c26153b38f0a0a7c42487d890db223c43653b1911a1e3243ac88310e94eae12885b5086a4df29b6c7d3053d4dae078826f053d4d6600e80f0a29f068c0a347e9913e1fa41a346e584de4db22d9d14f0b661b9403c806f21c63e649ac871b26d54d6603c806f1f3244cc0ab90e28dcb16cc029914f22821b949ac806b00da438c88a85e70e361c4438b914d22ae455425593ab26994ebe2029138a6b3453c2d986e522823e649ac91150bce1c6c3888717229a455c8aa939709524eaa9d6c6370d2d4d8e0e09362a6b33e6403b90e326b24dae0ac914ca6b31c6c372d141078a014c372806b00da438c88a85e70812453425593588dcb44cc8a08f990dca4eb403b936b22294eb61e2805321c61c3c38a915722aa178c259932927571abc9c753a98b7e18bc34f866ea63b177c23192e48b6716cc7cc914f08024c729c6c1c924814c6698c80dca7031bec18c531d8b663e648a7931d0e361c5c8a69155080e4e3298ed1412752189c3088409080e453489c9381222a03e47f680f722464c7482d5381878a072410b831122ae178c25480f91fda00d407b905b00c24d344058811111e212440088870af61b9c2ba83d9086a4e048a8538780ce4e1a9d4d0e3081245340ad9132a74f1bec26953a5a5ca4e8e06e93a1a62e203298ec5e700ce07041e28271012207f498e87c10f8e065444787f30ed6204c1f684a725fa051c85680fd006200229acd35907d94e7e1ad8290a73b03dc82d47d38fa61efa9c7c811271e1b9a9cdc30502914e1e9a6934326dd4e0e1ec843522a14df63158648a6e30b8c09253658b2e1664012535f878a4ca49acd36726874d0c408487b888a10fc28a44c389861452374c1a3029116ce8a7887b0af215c49c385b3222a1ba4899871b0e2e4d7c8aa85b926e11ba602c81ff0f7e22343bf808102c64df22d9c5b326b244ca2d9c5b30dd245022d9c6e500b617bc9c391570b6645442ba857126ca02049c18786a70f1c3c9c3914ca7331a4c9aac6eb0b4d16ce2d991550e2a1c5c9aa539780b64d329cac1a325f94e4e34f9384a72302040b1815902be009c995913321c642b40c382e30ce14d6638d914d0bde4d6242cc88f10b2161a9c7c849110d20160e482168ee31dc4402537b911a21fa43dd14f26f621ea9c6c49122714d6e0e0805926b54e2e317866ea7130c0c10b487ba29e450443d911526d645349af93878e224d4a9c2c62f0d2d4a3e34f85e90d2d21ee43d914f0bde4e14899871b251e4d5c8a653858dca17bc8a0805b26ca)) (q (ReplayFast.packedGroup 6 0x4b9e34d92e6a6873e649a183eca6a3179c446534786920c72446c27111194d162ec9333a5ca4cbe999860aa657140c2b753298ae24af298ec0350bb244549a383ec892f00d488a85d9092d4c6625584ad22954c064128802a5cf217c305c60b0ae2182296bc5ad03fd4b3622f845b22914b2e2ad81aaa557154c2b752a9883a0272953ce7b1cfe145294bc76f0f894a3622d80612426036c3ca85ef042a09bc070878f262e490c40692e50ae2178c89f8ff524c310bc95e40db80c2116c7f191112416024406d925f8f1e4c5c921880d249b4af42b892e4a427018443f880d262e036c070809104e23f92905cfe3085e4442902d22d255d455e96492ae8fdf026421f87eea2ab48340ce51538bb24b928a8c05f278d45362ed81fca283176497292c708e944e64009133a68621a2891d20b0781445621792b0a1c71c9c3598724a15b450c0b090aa912b225440050618b5a182a82dc0310ed93fb643f85e704e22252741c45b08b24182740c277113f117c630489590264f3c0fe488f8bea0852446d31903f91ad690b86b49117176c9904887875a4aa2442c5db2599220e2ed92ca90f3176c30448778bb64d4a3c6c5df0f1921ae0e4926090bb1cdc902485b80ee454a429c055278d214602c936290930f2c997484780ce4d7a422c3c526510b5608182d48ffb06fc946418182e206020ccc1730331067e0b9819e8e7f1cac39f41d7837e075a0e8c1bf03a107560df81d4830705c40c1418582e206120bfc17102fd06860b981a0833b05cc0ce419b82e6066a0fcc1c103f10fb61e283ec83fb07040fe41fb838207ea3a9c72d0ea50fa61e283e887df0f141f747b38ffa1eca3d3c7fd0f4d1fae42987ea9063214c42847f390a620c23cdc8530f351d9e3f987668ee71fcc3b947878fe61e1a3b7c8490edd20464248810903321e440c47e391161f8a316c8950c591f7644a87dc8fb722543ed4817912a205a3f6c89f0fd9210e43b8884904b220c4124789911e1e22004c88d001118b6435862c8b0f21742c3484190b6161a27bc84709ed20fe42084f6907b210c27b47ed907a13da3f5c84509ed1f7641f84f6868f1fb41a347db8fd60d1a155c7db05551d9e3ee82aa80131d9c004476f8ede00223b9c773001121fe2f3806708b64b9243ec061263921a6033936690cb071c980480983924b5a0e9c5b703a5200603392e68fdf0f3c94b47478e621d1a3f3c54d254d1efe1e5887c821705e408546bd8e6a1af2121c1cb04851d5639987548eb31ccc3ac421583920852109c1c9042510861e78420832705d40c941f5838e07d20f9c1c703e507be0e381ee83e3071c0f84211839208421efc3cb07bd18ee39b863a8e8b1cc43a247438e621d0a3a0c7310e810ae60e682b8890f0f4424341ed838e07b20d5c17703551d2639887488f2b01dc92f475b80ee4d422d9c3ad25551356399875a883f01ec92643f580c2019c828421786b60d5418a40d981b2450410b80610f290f9e2ec83c526720f9a06cc1a501b201ac3df85b32526455c2eb85fb079a0fd425383fb227216bc303886110be223c446880110fe1b9c06c87bf0bf60f340d2806b07ea1324262929322ae1dac89983ff229a05848568101039200fc01285b307f644e42d783c31d023a0c35686af22aa1f1c28a841f0132169c7f685c7006a4e0a174c2e909a91f1e0c592ac8f7f44542d981a507f644e42d785db01b24a4c8ab935300be4e723cad32b20b51e462b986828ed70884920426d81c600920ffc5db03824d2c0ff426984d20d3413645858df61c8a06cc1a521c6036402e939c81b306942c2821707f603622c2d0e3222a16cc03182172246176c0e0932b20b609c40fe87c70fe621a40d287ef0b65086627b83470432211206cc5b3227216bc1e181a50fce1efc8a690e327a2455c25685d701f23fb407b803520b6024406c812f0c0204d6430885f111e22343b5887f0012161437340d98f7e453487181a5042e01bc3f3822102aa42b407c8fed007e03dc82d8091039217ec10a826f27a2455c25680d90f22220c3ca8491026a455407e93448fdf4abc1fd91388fcf44cc3df914d02b6438a3ebc09101b91efe0d283ff042d15d6317866a892f4d1c97242178b6645042ec8497042e16cc8a081c10bb21efa24bc88d10be18221ecc1c10bb24c1442f888d0f7d0c8e1d492128433214c3f74217a22a15d410c8217102221244338887064606942d9914127a2455c8a684a90bb24a1c2d94323842e204442488670b6645042ec8496861f088403681c925ae17d4143828b26b908668569141226608648a6815b2786438a10cd123215a4d5c89981a500da07242d99141078a4c14430886310ca223c441887710021f5c3f388090bf21c2c1dc8323054609bc10c830f0dea4ebc15d9357024a45542d985ff1d06062c0c481870e8a0f047f6803507b21b1c21a8d1922a21aa4317869ca2a704049c848098b6645041e290ad26ae44cc982885f111a202443288770fce069401f91572652438c08083b9064620e615d81268aeb069488a806d039216cc8a085d927a608849e89157042e20444248867110e454c8a684a9107215d28a9c5b3092f4d5c3004217834a4f448ab822100da07242d991410bb20f141f69329094e438c1808217042217d424b9152a7a7448c89985b3228217641dc860910ca) (q (ReplayFast.packedGroup 6 0x37c06d80d920a24164127904700ca115c82e845d27a24194422880d104a0c3c7419212861f37b46f5830f02aa40f401f812a88bb037c127904708ae41740ad905488af037c20290570812417c06c80f91f760fd6070911485d32184305424f81be414482c8ded1bd6036c03680d9011a093c82e84570bde101c3ad8215100a415c82a83a9060e0224248906302c240f41fa82e927c5115e06f80db011a1e54832905120b20364127905d095201b4205804308ae3a0c3548d3888af41743ca8ded1bd617d410a880505160a1c183830106ce41540b0872305d240f2127c79520ca178c24b40df81b61e4c112806d01f217bc10a826f080e100420480d9049e116c03080df08ba115c7f78091085e00d492f445780da08942f7821504de03e422d845d09123f7c24884571fe51226030845b012200d406e935d262e12ac40683e888bb018440487d727420fa222bc15b0e2e3f9a06fc24f00c2036422d80db0f26089403680f90bde0854137840708121d6c3ca80df1fde456c04885e32749037e030845b08ae117497e819501be4a3498b8035101a4d347fa445d88ba3f9c0b08fd288bb018422d809101ba4c5c249880d269a42c222bc0611fd244fc04893a326990fd603681c9007e040499292fd02ee06b414b8671069a0d8c11f82ef004a0f3c3e3424f81b61e4c112806d01f217bc4028215080e100420485ff01b20fd473c8e7d226e3fac048842f006a3fc422b845d259a0a1c89093dd228e1a7c31786930e961bd48a58e7f21c24c640aa857b11021e2405680ab091e122412793c7030139fe2df822500da39fc73d85ef042a20141d4875b060e44c41b390ad031200fc3388323071219b27f8c407080244dc112806d01f23fac06c842f012217bc10a826f1fe20a1c88d822500da100473f8e7b0bde085440283a908121d6c3ca830722620d9c04490ad05d21c827f8c22500da03e47f580d9085e02442f7821504de45247f8911ba1c2017486fc0dd276220842394ff1844a03e47f58035085e1e548a585dd224211cc4118821248621cc7f892bc901344ec25590de8f2703643c98809080a436c89e806108b6439488d514387420f02872c035085e43921a3c7cb068d439623988231042490c95c924ca1b7018422d93449fe315cc88b48098f26018406c845b01b601b44049159224e023407c8ff1012242ac8ae85f5042a201413780dd262e20341f4934d0956458418890e4a157018443e827527452236080927e90131e4c40493e501b1202603080d908b6436a3c9c79307fe13641fa93af01b2182c4309243222a4d7a3c9c0db00da03649e182210112414473d8e7f228a450c3c992cd0bea0c3c402830121c2055409590aa8f27036c07c8feb0122448406c8793229209d444692128f274f448a585d7044201b42fa8809100a09bc18090e100ba4c6406e87932762210c42f9286a787036c03680d927864b342fa9253228a44c4890860b10c64b3c04686e504294f0e06c9051228a450c3058863104a11d404693c28faf437c7f4805d0fad4f8e1438366a45b09042d347c78f8e1ad2070d22d0c15037e070800501bd4b3692892cca6432184300520ba6ae4b9288bc2750d05436e9a29158a14b17642d79336a0a3036c0369250911b1754410882510e6218c34185730c01025e31b809704850fd61fa91450812450a1fac3ff0802456206dc0db20a2036444690590bce0fd482e84978812101482f849720ad0fd606d905101b2223482c83f5214a417c2b3840720ae03e47dd842f08ee208495c8491269a418c3849064a14b179c9904fe38d363e62446c40107f6417c82b85db092f4abc4309243222a03e47dd40db81b2223422d8061092e036c88b8409080a44642ec92e5101a209407c920b08e5036e44680d9092e036c86d84ab08b601849f183e881b701ac07c80db080e4f9488c40db9fc6444401a80db032a4bf424990a4a7cb018422d85d925ca4f8e40688252427159c23a4497911a018406c887f10264f3c2f39363092d416e07c8fe4892f223406c905b092e10248928407223e484c9ecc4910e2e44b2909d0dd02b6447224bc88d01b23fb424b511b81f23fc224bc88d01b2018422d911b224a101407c8496a237223406c912707c21364205804310fe4ae442f85e708b64cfc89485c90ace4f64889c42307bd416e43f880b0382018422d83c500d603e49098fe5032a024497e8147214e03f482d488d81b22234889840100de0fec88d911901f244449058fe308e64c0488a53dd8b6a024401a8251249302b492492bca6bf03e47f5488d81b222349ee8407226e10248a1912104e2017c07c8feb006a10bc2b3847710462084921869b257a15c40fe488d88020fec07c806f27c64b9c138805f26be44f47f88091006a10bc06e878f24864af42b8888ca7c7449c88f8fe50bb6449c902d20522294f860ca93df8abe06f29eed12125ce45129edc42d25614ebe9ed83ff275d4f6e8a183fb22754f6640092c708e14f5e1d68366a7ab14bc3a053d38be6494a9e3c7ed0f394f0e26f8bb49fdb017c7f653af880a44da9ced15722a14b9e9739150a723061c092511b88be494c2f9911aa707219c305535f88be494c2f9915ca6bb438486f8fdf08b60184048842f24bf497c06e5357a58e11ca24bd127223e125c7f253538b5a181a88ac0352229) (ReplayFast.packedGroup 6 0x456e2e8804f1bd904ae92487d71f6a411c2fa812b21b2456c3e393af82ba471a8adc7d71f6a04ac8ad53a382a244323e3c07706022012095d2490fae3ed48d8909b208e17d402a8f7b1eee04ac03b8101042a20141458287060e0d9c9d79163005a16c49d180810f0249c43e381d523c20aec93f53af80960b940f6838b0ce104ae92487d71f6a426c02a910d02564ebc9dd8027005a00bc8b1889523c14eee3eb8fb5213601548d8910d02564ebc040878124e24eec8b19345272240ea9ddc7d71f6a426c02a9249221a04ac9d790470bea012c0f68125024e0e2c00b8215030e48729d7d2030b5a0aec9e1878124e24eec0ea93aea7771f5c9dd8fb4a7871f5c7da8081277700b49d7cff522c504ae88687d71f6a04ac1718157238d04ae84d91b124924e848b193a30256049a9d1c7d71f6a011481d93450f760c6c92753a18096173c17581f28257492482385f51ef63ddc007801702060854402828b050e0c5c0958366a6bf05648fe52498fae3ed484d805524924eec8f05249a6be47bc3eb8fb5213601541fb9248a6bf426c9d0935f23c14e862ec87d71f6a426c02a939d805e4e0e040831b10ce4aba924d24923f94d7e3eb8fb500aa4b348b185d9266e108c8fc845b2415492696c9248a6bb132492952498fae3ed4040802d02c649248b153458b623fba99bc5d1009e0f7a999c04701f54cc6025815d21b14cb60ab910ca63309142d481f0a62f020496cc31b27054b46967829ea59b1764016928d8b6244f2943c24306cd121e31b8242820b0414243525f8b62175473fce7f1fdd493e014920180aa0202823d24f208d415610d9240a08f497c88690552076480482391ff0baa1f5c7da928700a6016402a805b230a426c8f791f9240a47841fb91fd03461f5c7da815f02c643648e3830124b14a1e3eb8fb520aa40ec930c0290101497e3eb8fb520aa40ec01480570102493e18d88672402411c94491fea49b00a42ea913da5f6020288bc4232579415682a87d71f6a03d484d8055010203d484d9201208e47fc2ea877f063621cc43391b10c0a15cc89e9116a493086c8e35055804e1f5c7da802d22c600bc8f0802b21b241548f783f723fa05640b1910d238e48be0c3810124270b7c090514185d60f7c06081f4a0ab480482391ff0baa1f5c7da805b20aa4b94962880d004e00b4017882522c647842e891f9222611ca828c5d508b24cda823d20120a247bc8d89047230a1e4c8fc5047a4264784900905123de177c3eb8fb5208e3dec7bb8073245e458c0169140a45f013c73c5213a40241448f785df0fae3ed40179141a58a415622c91f8a0a31f5c7da905500ae01648869051230941568a0905521b145862dd8feea2831f5c7da9141005e45761fc91e0a28346c4900904723f201d43eb8fb501021e043bf92430d36452c8c2915d228240ea8aed15d009601348b1911b23c145767bd8f7707f2478488d91631cf3087c73c514b8bc24cc28a0c0f5208f46c490087d71f6a426c02a8275208e471c8a4914b0d364ae49d89141230a17bc111913d01ba023c048903b10fa47bc03d938d042a0bf414b823922ba061c02280cb084647e40408473104a1e0a8aed09b208e471c3eb8fb5240246c48a5869b228246143ad915ba21a45660a890d8a297411c8e391490fae3ed402a93b4a2931f5c7da8027005a00ac8b190d9228f08a42e2913f85be07ca823c7d71f6a44fc01791e10806411a8a2c3f923dd44fe3eb8fb52402015489d877f257221f489f91eea2831784428513f8fae3ed402a913b227e1e0c41283fd23f2484c8fe513fa40244f622f91f8a2771f5c0408fb4a26f108c898c5bd2579446e2de9260a0bb177c014905ca1c3106c31d50b1855a0c5a856c4992405419640387870101418e04092d903f9417e2ef905d88b24b1282cc71b23f941563eb8fb502be0ff48fe50518fae3ed43ad83fd238e411e0b191fca07b01dc73c4ff58fae3ed40ab8151238e0b7c86c4ff38bf608523ebc0f923f240ec3eb83ff080a10248f791e1092e47fa7f8d22f25793fbe019824b25693f7e416883e9d07173c0f94e7d855a0ea418b47d79ef63ddc73e916300823a0c037808d1fbe1f5c8c2938d1fde17ec10a832303e2173c3918e83011a3fbc3eb918506524e327f7c7d7230a46c47ef91ff1d0602340378e7d22c601040f681f3048a162410a8feb84de3fa614f8809a5a2182a3ebce8307f63f7c8ff88090fad3f9e27c84d09fbf10047414fd3845601040368e789f7717140f84e83a3f247bc741808d010a39f48b1804123623dec7bb840b1cf246147f680f721353a0e20391ff23f2176407b909b00c2116c9994e7fa4e24c8273ec0f723f2426c73e91fd1cfe0fec8f7845b080e47fc2d884df07cd39fe73f806107f647ba73fc3fb080e47bc8ff845b228139f68f0803b0b7a46c407b80f9213647e481d824b085e0244924480987f610048f091ff101247e273cc5ef0b8a37b6402821503e60c8c0f848958ba207ca440c35504d520e62e881f09013176c079920520751f5e8f0909b08a646c23e3c03b10720752229c5db2739113622684fd08a51e4e2f3806704e6116444a457b8cc21a9224bc5af265a4452247c28d091317d492e426d820209b497e445d851a223a22bc3ab062d0c3e38384850d76042a127c065249d037e36585a681b7)))) (q (q (ReplayFast.packedGroup 6 0xc629f8c65b0c9e169a9d7c38d275d02c605c80b100494fbe0ec822ca7db1bec26853eb855a0bc29f4c505089d4f9e11c80f0a7cb081c189450b8a16113a9e1c38d0a5e1d129ddc419086d4ebe297932ca74701cc14b539581d20a429b3c7a710654d7e2a680d703414d660ec82eea6af1064234532d8cbe491296bc661018209aa908d26908d1480e08a81808fd71fac45142cf905a126a124c249059d47fe1608258a3fb0dcc29080a7023606128fcc0eb052d47be3cb8164a3c320643d151c78b9e07ba8c2c4210a29458e1e984368f2f1e7c3cb5141809607b289dc201052144362e281eea1b3302c68f80a7159142b606b8b78a07716f47f74fb58b8a3de602081f08faf01c490846098bce07f210cc47b04310a3e96a8fee8257129c8ae40398256189c01c412b8fae3ed414791630256015c02c805b221a46148f790551ef2471a095d1ff0fae3ed409590d900564b6489d412b8fae3ed430491ef025640ec014931723fd04ae1479163009604ac03a83cd038e1f5c7da8095004a040488690ad23c20fdc9af50ad851e458c02581c7079a04ac03a8095004a040488687d71f6a00bc856831b10ce45028a2c1030571450630591fe8c1347fc3eb8fb50bb21824013802f005600a48f090d9207645048ff85d90fae3ed43048027005e478401590d9005240ec8fc83ed10be1a6c8a251f9a3fe1764408886722830a3c8b185d123fe4d4c8a09202890f121c1b351b180e6123a8aec1a300e24d640a74609a2760c6c43391ff0bb218228a3c38b02514516253828f22c600e409587d71f6a451c8ae910d228a086c8e3815d272a43628aec0390fae3ed40ab91c710d2086c8c25147825601cc8a2c8692309411e01692d526890a3e3eb8fb5051e47bc02d92cd23fd0a3e0959047051d42b63eb8fb52137015c0405047a3fe411c09580750fae3ed401681cf007246c49a2823504621eec247831b0602020402b910c9ef304ac03a90470be6494c3eb8fb502c6055c8fe84bf221918de2ed80591f3100e68d887d71f6a411c095845d230a016401c9163005a02043c092711ef218dc81d8fef268a16f48ae91fe9feb176c7f1c5b10c093dee1d9855b0eb13de68f7803922c6411c095845d230a1f5c7da802d1eef01649b44f758d3621a231bc0f502550a3e07a903a8353154c3ac40399fc6411c01c91ef0be6494c27381a921b24e8490187d71f6a012c8fe849123c217440f982df02c6471a0d4cfe3007247bc82385f324a61f5c7da815f23fa12fc9d140399fc604ac01c91ff0b8a3dd486c8f7903520a3c17082db240618dc0f8849923c20f2c93c92eb012a09aa31bc04f21350a3e7bc8f7521b200e48ff85c503e6013c8f08717215906a67bc87d71f6a3dd486c803923fe171482385e902563f8c0e38f7b1eee003c0f982d305c20b6c9d18023003a042435e85a70c6e0d9c14781a901e13de63eb8fb51eea4ebc86c4f75807247fc8238fe3025611748c2804b228e451408085e70fae3ed402c812b229e0f66253934280731f5c7da9047025611748c280590072471c0ae90d927424b5c9014039a08e04ac22e91850fae3ed402c803905be43649b387d71f6a00ac823812b08ba461402c903c80731f5c7da8ff507b243640af91fd00721c649014039a08e04ac22e91850bce1f5c7da80591eea3de42d691f903e6013c8f080391f3147e62e8909b893247821ecc7d71f6a411c095845d230a01641ec4ff58fae3ed4823812b08ba461402c815121b20f6602583d89fc71f5c7da9047025611748c28059001601d403891ef221a3f8c8ff8ff507b307cc2d483d8a0b31de441e4fe3825601c4886800b0b8a3fd40f9445d80e61172095c7d71f6a426c02a8fe323c200bc040877f0d3604ac8c293c323f21f5c7da909b00aa3f8c8f0802f01021e049389059025646142b885db23fe4cc49969162a3f31f5c7da909b00aa3f8c8f0802f01021e049219059228a4d5c2b892bd269e40ec21791f8a6af1f5c7da909b00aa3f8c8f0802f01021dfc34d812b27864612917c5db255d45169dd91c69fc704ac8c287d71f6a426c02a914523fa100c8ff922f22c600b404085db00aa3f8c3bf522f825646148a291fd21364cdc1fb842323de47e443f845b26ad45168a293e52076416402687d71f6a426c02a808102b2058c016910d238e48bc8b15145825646143eb8fb521361dfc34d914523fe214c8d851458efe4ae40959185213647e443f9144a7cb04ac8c287d71f6a426c9f291ff0bb6493c3bf869b10a246c29f2d09b0fae3ed4014812b230a0fe48f785e723f24f8e22d92c4a0b31f5c7da90d920b24eba9e1d3632361452616181d0a0b3436482c91ff229246c28acc4bf24a5452609591850fae3ed4015909b00aa40f48a850598fae3ed40af9058a07b4ee43e2412b8fae3ed409591ff207a471c3ad910d229245623dbc7b703a9452609591ff207a471c998914922c54cc60259146a29304ac8ff903d238e45243eb8fb52136015496a812b23fe40f48e38717240616ec8a4932da3623fbc0ea903b05764e4281ec7d71f6a4cb43eb8fb5236240f48b1802d025647fc84d805522761e04938816302ba47f486c840323c24d3c2de8fef207540f63eb8fb5025647fc7bd8f77043e4eec998903ca7771f5c9968fb487d3116c1f45249843e07ca35bc6b70571) (q (ReplayFast.packedGroup 6 0x16ac92648ad84e62d823e9c04b008205ec0bc9279004e22b412888f11b1238a447a8e950bc309cc2f08059053e1f4c0fe48f582f605e493c821b02ba3b82478c4350b6a21c69d58871116749cc95e48ad8c56010443acd6b10ea51646dc487582f605dc13985e100b207f43e188750d0603c46d5845f1b99028e1a7836104d6144c0bc83570a0205ec47880a3038e073c93c896128f2009422888ad11660944a308ddd1b72517c14982731baa18944c148b3879a1404289845106c205d41ab8dd91eda3c3c79588f505263aa41398977014e22ca47ac5df006a087410f8d9b1ebe016c9c148ad869e0d8413580a302f605e4280851324f211444af88ad1bb23c3c2178f42915b0d3c1b0826b0a02144c0bd8179014649e422881c7004a51e40e788f106ae518414988f4814723c41a7836104d605e41ab817b12b25134a2d895f29020a4c0e480250796518ca2d8175115a376474480a328d15206a2d817902f65174a4088f51eda3a2413980331d520724a34802491eb51740bd817701e205e40bd947d039200941e588f4a90351740bd81771bba51fe13a80f11b55516ea3f945b1bb151364ac88f1069e0d84135851302f20d5c280817b08a20f2c01281c9052651eca3e945d28fe51346ec547f84960944744547da8fa09d41388eaca8fb144c28485010a1e37bc1399276a8f705ec0bb80f092b323c41a7836104d6144c0bc83570a0205ec0bb8ed11b7a3b54738947b04a611441e5802503920a4c747945d04ee03c46f948f1869e0d84135851302f214040bd817712b23b446de94791ce2094ca3d8451079600940e488f11d1e248ca3581d31d821ed42f380670d3607f413780f112c6035c6f9547b9ce2094c4af84311d8951e66de8ed1069e0d84135817902f6071c93c8961004a3af41e684350b6a00d476092bd011a201c6c0878728cd51de74a82711bed51366dc8dab1b6e09c4126945c92c305e40bd944c92b325641a7836104d6144c0bc850102f6258412682511b6e071c93c802508a20f342c781f128c627eca3ac08d0c4a103aa39c02f28e305ec0bb80f104de418aa26c1f1038e163c0124961869e0d841358959289a1404289845128c6257e0bc817b12be25840125463a8c610c42168dc4a8c7373421a8f0291eb05dc4b2896111ea035c6fb84351b5551361a7836104d6518c0bc817b07960094a26892292b30d3c1b0826b28c605e40bd8dd912b200940e38e890496248c1a7836104d651362cf85990b4605e40bd808d289a25a2a35c3fb07f208c26b2c08d046125661a7836104d6518c7548dd90cee05ec0bb83cb079a3c3c79580350bce019c4ac8e89049616f495a8d650f69256675483cd1e56019c2f383cb1e1e00d42c7817b02ee07c44ac8f5f0456366c040877f1acb1a6c9b181fd26c2382a4accea9079a3cac03385e707963c3c01a8d6506c205bc0ba83570b5e51ac9398811257a445497283ed0a4210ac23d85450fba207423480cd04e20a4445980a712b151ae2f39290a8c705e40bd81c9004a0f2c1e6858f28c637647878f2b006a51ac74481f1043a087c6cd8f5f28df016ca36c5d9270551ae1e58f0f006a092ca34d4691ebe0f2c78785bd049600d41e68f2b124a0894a328d9aa8d30f3479587fd124a1eec046831b1b36519e02d8080a8c7140428983cb08a25184280851307961144126896128c637142168dcca8c70f2ca31546580b60a3aa30c58f07965184128896128c710d42188f02a8c305e40ba8db703e2086c10e8dc11ad605740918daea8bf37746ec85ab069e0d841358dbd02f20d5c0bd8db9052609cca2e824d1b6e071c01283cd1b92019c442545d82f205ec4ac89570049516e1268db6a77305ec0bc92791b8a17540e49459004a0f342c78dc903e208743028d6b10ce00bc02d93b8a8b305ec0bc92791b8a01040258d6b1b5e12646f085cf02ba370410d9452a8af04cc0cd54558bf601ec8ad545385c207baa28c203040a494aa27c0a7030551363128231038e00940f185a68c9b193432c85a6a3c311b428d80a70306478421c544b8ab21bec0a084d0a8930e3c29b942b248a1b2ca1c54478396072414854458a3e480aa21c139027e0092a20c5410e5a05c428f87dca87f0baca13543d847e0a5aa1dc3cb079e112221cc51b087150e632b864b0b4d1b3e36786d70b4d50de29e85411a2150d620a840d0bda494aa19c60f28630fc420540c5818a064aa17c5410a862ce2a16c24b05a1225e29186c70e7e225ca14542b871e1d12a14c47b09ba127a9fcc53727f1095e1b6829d04ad4e561a6834904064e52a13c5cf03e9509627884250939508e1d882998de6155c3ac429585320d5414a54218de6134212bc23704ad507e32e8448a83b11ec3f6541b84020c62a0cc68d2825505e1009415842e0a4aa09c3b124c9084e2fc8212a8231b1c166540f8906042aa06c3832489502e27d84d0a81301cc10854078b9607c2165c37923fa1b1c3d3889b27fd091e12382caa80b0c0403b9258a28b1aec8a25403813e09623e8c6d305dd09fe3e8827ea803172c0f747f38dea1d623e8c7b10fa11f7e2e785cb0e9113d616687df0fca1fa43f984f5093d4ffe32185270e7d4fe61c792448f931f243f093f8a7fb1a3498453fb8c4608d221cc41908714fe612b834505994fde3698744a7eb171c9c553f38db6) (ReplayFast.packedGroup 6 0x3b6247ac04b1c3e01046c0817902ee05440ae8e4f1d72051c10d84bf1d1e21a476048b38096387c0208d8102f205d40bb815102ba393c75c9315028e0c9427181bc88a3140428983d308a2024c6de8ed1086a028c1a7836104d622cc02588f517be077c5b148f592b2387a459c0931b7a3b4405180271ce210d42da81d310bb22cc3dd45e192b24afc95e40938146024c2f080891b35178604980a30bc23c3c6ec802710ba3a2402588f51ebe2bec9268d5f1ed94936a3d828d25f63aa26afc5d5240a3d0a57dc0930146178478780271bb22174744804b11ea3d7c705924f0f02490c88a8f4291eb3c3c71e84991ee21c5471e8f0f09263d5242ed03b0f7649cc88d8f428bc3009c0278043009a516c7448d9b1c7a17840af8f5502a2399442e8f5f0ffa1ed434d817902ee057498a81471de612fc1808f2b10d23aa242ec02707fa519c79545e19bb21e0493892b5268a45242dd8f5f1de61c5c7b845b782ea16da049c0a30112024a2dbc11714e105be04880ac8127028c2f0885d01263654128834f06c209ac28985090a02113c6c884310ade159c6014093869e0d8413580a30bc2217401385130a0202242278d9101f6024c47a8d890b6e100c1fb8d971b1a1764302927503a5024e128843102ee2bec0ba8a711abe05bc0bd85b5257a200c3c592cf012603c242ec0271ad6010c020803f1b8a516c6db885d28b2375242ec7fd0f7649cc9ed8dcc8bc31784051802710ba49346e493ab1baa16aca2f944d28c349c4174545f8be6009c0bc817b24f2012c6d78dc50b5637349ed924310c218140af85d724a6374425e8de4a75721749268dc90146009c0bc817b1b9a4eac93c8dc528c616d495e8803104a11dc1fe85671ba14eae42e807f0146009ca2d8db70b6e4eaca26524d90ba028c013924d1baa016c040878124e2517c6db85b72899517e0bc817b24f2012ca2ccdc51b5e124c24c8dd10e2a3782a26d45b256a36da9eec05b02f605dc078828d1b724ee62f39470a49b016c2d585d92279217642e825100fe028c926843128c63cfc02780d9268a4eae3dc92cf27070a7c137947b01f549362898501089e21741a7836104d6493297dc0590bb651c2926c251247f1aac6024bd7a4f2103a42ec0a3004e21742db9465004e16dc7f787b90f1609441478005015a10c4a3183f91e3d2176313885c92b305d408a8a7091e3419495e485d84a20d3c1b0826b0a26140442e844f01b210c45b1485d84a20d3c1b0826b0a2605e4280817b24f21144a318b62891b05ec0bb828d01e10a8621a93dc81271494066826f015a0a846008093072e0dbc2a6819f0f561e7c3ee848d03011f4e07b82968bc30d842f0826f01460d3c13587d3004e21744ac8d6b008601046e2945b1b6e16d4478495984a20a7c3ea886d24e24eac0e988f591ea013c0218d7a91eb36240208e7690bb144c2808ddd1b3e0944021845111ea3c4a3e9c36106ae1784149826f0146009c42e945b0fa616dc478d2b525a21ee242ec36106ae178414980a3069e09ac28981790a0205ec93c8451009605ec0bc927904de009c42e895911e12f4e180931492b305ec0bc927901021e0c967829f04a237146d785b5092612646e88de127721c546ea48f184de37747898251086a2d8c10f8fe91ec5217602b805b02f605e493c817710ba23c40a3814512b20c044adce2d02ba3b924acc05711e241544ac84bf02ba058c71a48f18c5636cc4788e5092b318ac6e08ee111e3094421a923e90bb015c02d8e411e5e39a40ae90551ded1f4ea2d8db71d160a7c3ea886d275639dc0268e190cfb05e40bb815d02a239d47248649860205122f0c0a3069e0d8413587d328b623c44ac86491af619f42f08e6e8cfb1f4c4ac86491af60d3c1b0826b014623c4a2d802702f605dc42e895b24ba2f4c1118e7517ae1e0c96789830cf92f5e01385130a121404287808100b6058c95383fd1d092f4e0138d7b046a3a1c1808e4900ae02042ea85ab25f5256e2e985fb0bde39ec743805b0b5644f242ec17b02ee2d8413a867d81e237aa324c67d069e0d8413580a30fa623c4315945b0b6e074c3dc886f0c9210c4967898302f605dc0788dfe8cfb25641a7836104d6028c3e988f128b6140428485130a1e21740138db71ad616dc95a87b50d362f5c33e8db900b2452a33ec62b1b6e16dc01392b50f7221bc324927110c21ed49df8dd50bde088c92e94631b8236dc0df801100260d3c1ae804d0b8636bc17685a705861ab44ad8bd30ed2177433e8de50dfa2f9a5ebc34f06c209ac0bd817728fe2d824acc34f06c209ac05187d311e2516c4ac8db70b6e010c315802717ae4ad24acc5010a26028c0218451069e0d8413587d311e218aca2d89590b6e074c5ebc7b910de518c324498384ea0a7a4acc0431cee23d621a808716c523c6a2d8e8b1bba009c289850103a61ee43c5844f1e8e10c428985090a02143c0bd817717ae2bec05680cf01e249da456c43525791f4e051834f06c209ac289817902ea14040bd9279009611443e98f131bba390421a825114e22d8c0ef811517bd21d62f782148fa71404289817b02f249e422880a300820d3c1b0826b0c561f4c43a817b02ee0944456843517ae23c4078947c91e32f5c2848357042a17e43ae8c070cfe3002456c2511b1222b474a82150bf617bc77e8f0b00b6))) (q (ReplayFast.packedGroup 6 0x411c92f92d92756380a96cc08b0ce2411c92f80511d0a03649b28e8b0baa481496c5365811603640288e850ce2411c92f8de90f02490c88a92d987ee39da823c02902f605dc2ec805b258a411c06c905d28bd39b6045867100a205ec0bb936500524b64a2c925f0bb2016c73692c501b21164a2fc45b1d1637aca3880f1051a39ba92fc5ff0a261424280850f254e411c92f805900aa015c7978e991bf6395422e848f060208d2a2dcefd1cda39daa2cc5ff02f205ec5eb52d98ce2022c02893650bfe05e40bd92d91c063a1493c84149c07411c92f805900aa3d64750848d1c054b66028867126ca17fc96c86a8a89b166c33953b590c2490c0a8814f27693dfe1e68f7f10c2490ca26911502a2053c72d4f7fa7824abc2e985d71bca3dfa96cd2d91bd151360bc817b038e49e4012804b1c62445471453b582f205ec7248e5b24f244547284de98052493c040805900ae053c725848d1bd14eae1259345208e1ee402a8057259e0a7c137814f28f637a29b2cdd1257e4bec6db802d25b24b36040805725994bee95f83cd02f205ec0e38025009636bc0a892cd829e36ca95fc17902f6372495f85d900b649e49ce8dc4a57f36dc6e48e6d80b64b32709c09108c642aa338cd6b0ce236240288d951b2216bc88a924310c218042e985d70bb2369c6c68de5897a494a338cd6b011605e40bd86708c930f740124051811605e40bd80510c9235ac6c48671a4f2357c6bd4649811619246e2860b00522184433927106364d140408e7702c6056402d80591dc2394477e90551d291926045817902ea05ec93c86491b6e16c4016860b10c249c40ea82bb02b2057c6d98daf009a19c2324c6491abf51849a2464982f605e493c92d9005205e40bb808102c6056402c8e751c92192473748f59bca3a34823925f00b201547bf8eb5091a384a028c051011522a602d83ec80a34b646af88f501c200bc1e98493092201446e091151dd10146040805100b205d475893711c350146040805b02b205e40bd81c9257e086c7368e2d00a222a2736c17502ee39b295fc17502ee02040ac805b257e39b6a02812505c639b295fce2d2482385293ac17902ea012c0914d5f91ea35ac6c28d5f0ba6175c2ed8da71afa0c0c978925d043609bc6bd924d84963fa26afc5af02f205d4303849310c235cc93884912076368c6bd82e3009604a247ac5af02f205d447a86070926218493881631ad635cc81d84911af6368c02582eb025123d617485db0bb205e40bd92710926058c6b58d8d1afa35cc81d81c91af6012c454c3cd004902b631792da8117022c47a8eb9015a058c6c044518bb24aba056c0ad1d9a23d46de8361069e11440e381c904ca39c4747822f006616c42ed88a90c0e248c430885f014e490c6af92bd1d820fec75e4451815a022c22884d902f205ec012893587960f3420548a982ea22a247ac08b015a3b340bc817711ea051c0a28301060a3a3c49a924d03fe01642288d80926b143c26c8509099a0f340bc817b004a071c73885b103fe016402f8d8101ee37ca47ac08b1c9e23d449a8afb82f205d409148f58116393c47a803f126b055470f48f59c9e05646c04451808600fc2288ebc829f05e40bb84bf028d022e0568ecd11ea49340138dbd0a2605d4280814f0086010401f8ebd1ce2387c762844b222a10bc403877503aa04540458a5e829f02b476688f5249a009c7648dbd1b02053c040893515f63ae2926c5af0b623af40278e7095f72bec3898edc95f70c6c43389f78bae181a49ac78124e2490c49a8ebd222a3b1249ac04f009a39c401b8e1e829f05e40bb805b00b2015c7608e8f1c9e0fdc25f814f06223af47628edd085e175c91848f59d9202b4766817902f623d401281c7039239c474785b10bb624d4302885f0d36101431b8d80926b3b146de92051d7923d676280ad1d9a36f41e583cd1d7a3b0420791151006209421780f708e6116c6f940ad9b7a024c28981790a0205ec0568935004a0f2c1e68ebd1d823b14225842f13ee3b242048d8100b62bec34f88f51da92bee764859d0b7e0d3c2808afb0cd527de26c8ec50a1214042b7856713ed3db676483cb1d7a1c5c2488ed895f71c543a249359b7a071c7388033069e0d84132859f0392024c2df89350c4a19bc95b946b080e3b046c0805b1abe4ed249acafb1b0236f40e3834f06c2099428981750a02248c45480a7080e112c49a4d5f83923dd47474afb9b7a071c738803303923a3c1a7836104ca05d403f8059124622a4053893501f64adc1fc93b91d8125660bc817b26c923d622c90e491670a4c07841ef8b2619ca056c1ef1d9202b475e8dbd1166360476288f5004e05dc0258e712236201c3c3808102c6056402c8eb91c9e501474748f582be387a459c0ad1d7a07bc764803f08a3124c70f41ef815a024c6de8361069e07bc01f804b1b0209942288ed507fa3b0482e8ec488a316fc28985010d3e18bc129c44b0cdd07be0568e1f1d7a1c544ac40ad88061142051c17902ee051a049c0a301263b446de81ef1d7a013c73882530086360401381d30f721eec3c5831b1d8a10c40568005010111460218d81009a22cc70f41ef812636f476880a3069e0d8413585b5086a11441298e710082012c6c08e1f03de22ce0af8ec883df012c70f802711664af43ff869b11ea07bc2e789598932) (q (ReplayFast.packedGroup 6 0xd40bd81771b3e11642ef8e13022635bc411882101e2490c439826f0f224af24b2c34f06c2073c13280a11ad6022c125809300a2094c5eb817902ea1ee46b9896527524b7495b49659b1a05e40bd8d9f08b230044b18965279a4ada3dcc34f06c2073c1328d6b0116092c01982531b1a01445eb835702f605dc08689691b3e11645b287b9116722cc07d4969869e0d840e782651ad6022c125809300a2094c5eb817902f61a7c9d492b707960f744b480248c9305ec0bb8983053e4d846fd40a1811601441298bd7014219246e44e5588b23772324c05b02f205ec3248db724f2497c6e280810f021e0c9218825257a044c2b88ddd258a2d8e22d93dd1b55192602d80930b7e0d841a781cf005a099404087810efe1e0c92192b9104a44c46e281131bba18bc34f866d248236e443f85e728e236aa050c08b00a2094c5eb80930a260d841a78501005239540e7911b04ca02842258efd0b6f4ea4247d05d1e250286050808b1caa0d3c1b081cf04ca1924129817516c629c44af80fb009a16dc2478e2c96c70f2c1a78361039e0994045805104a62f5c0bc817b07ba00943128968891f00a40bd817700b6417414780810ae21e0493881d101e251c408d8e1b1c820804247464982f205ec4918b63124a192495b4e55811601441298bd70126144c1b0834f0a1214042878e5504ca4a9c02d80290b7e41740408e8b0efe18bc34f93a9257219b495b92411ec53956050808b00a2094c5eb851302f214040bd927908963954313817b02f2071c0ba8b6314be24dc012804b03ca38b408a8b809c933c4c7248df69cab016c050802926ca0202724c45d1d29044e22c8472814300a4045809300a2094c5eb85bf0a2605e4280817b048a092c72a87810efe1e0c95c88250226392493c844b275239d41148ee500b6028273ac17b02f249e44b0804b1cea11cc22c8ee51dfa38b4a2984991e6539d67898e611dee1264a298f7c9c93144c28485010a1e4a9c73a805b1ec6088c3ad92f11c9221147464f6380b64b32089ce550efe4ae434d87810116092c1228029012601441298bd70b7e3d8c089905d01423a2c317869f275219b495b9241259b39bc43f85e728e237aa920c3cb069e14049d592da814341741e29243048a00a4289817902ea1424280850f02f649e422593a91e264af42b885790b724b147be845b1bd249dc72094711d5a087c0504113a486092c122851302f205d4280817b1cf649e42258efd27520f0c95e8f2f0af216e48a58f331d3237a410f8e2d0143297c05081129ec7022c028825317ae016c02c8e991cf6087c4b0804b1ec53956045824b048a01441298bd724c2016c02c80571d3239ec72a821f12c21d6c025895a9ec705747164e619d163bdc9988e4097af05e40bd8dd51cc2092c5eb411382261db2730cdd51b2e3cfc793817902f639845ebcbd71d0d3986730805b005205ec0bb905d01020a3c7b187810ae21e240b78e0728e203c41468ea49cc3016c014817902f605dc2178f0b24f23a1c1258081051e1e0c2b892cf258a116c9b58e0684a7014412992411b2e39840bd8179079a0724012804d1c720fdc9664e618116014412992411baa365c79f8f0b02f605e41e681c9004a009c88d8e87009638e420a9251097e054473054598d961af296cc1c92475490612985090a1e0fe496c822324821c6c97884d128694b661fe834f06ae0f0428085090ade05d40bb81bc9bc338d40b18e228f7335cc1118d8522921ee4428d2cf07720a92129cde110a20f340bc817b04a6071c93c80251b12012c6b983fd09263652129c09310a24b6434f862f0b7e144c1b0834f0a0209941fc8252a5b337846be885101160d841ab82931b3e09cc1fc8d911ad6144c280844b1b1210bc5b9862518b148ee2df835d0a1e18bc2d387170e221af26f0c08b10a217b404985bf079a144c1b0834f0a0248ec6dc805925b2112c92f8dc501021dfc34d914b1bba18bc34f866f0cd60ff41328dd1038e12442d386cb1bc14ed60268e30a477022c42885ed012616fc1e6851306c20d3c28092d9089648ec317869f0cde19ac13281c70b4e4eae3658744a47700a41e6817902f648ec0e3802500964eac02c80810efe1a6c8a58f131c82124c1fe8f58a75748ec0bd8179079a071c012804b2707386c0af83fd1d4148ee01493831d3a3a54737911ba07648ec88d53838052016404087810efe49c434d914b1d1640ec78952d987f22146028808b02f205ec6ea8d971e7e3a94014805910a23c2c93c8e8701f60a3c2b8947090a30164014842f01021e043bf92430d364af42b8885103fa4b6470352fba07a452a966c15f1ea14b0e6dc8ead1d32384c6f752bf852651ea92fc029005e3712886c5bd051d3dfe02a903d10a139fe1a7835d0bde087c8868961100a1b4c025832905e139b601680291b6d380e3f986929bd3012ca1f4de58d36214470348f580b64b0c9cb46718b6239fa028c08b0ce201446f48dd1257e4bec6db85b1005a4b3418d88670c0a174c2eb8de511e937a670194590a2614040bd81791c0649e422580930b9619c47368f7f0c5e19bc122925f1bd24d963c192cf2706022a96cc26f28f5497e2ff84149eff05ec0bc8e0324f217fc20a86711c0605ec0bc81c7079a00940259279039e3dfc7148f13276a4a22823c14f1ca1380e045867100a2) (ReplayFast.packedGroup 6 0x2843e985f5007e022c79f8225112e2012045c0510142072401f817902f604a40458041004a05d4455811724ea38c2045c03f011604a40288361069e09943248089044d04a602880a10392248c01f8f030b5e3734045817902f6087406c8fef24e221840438025079a114478f403f80a202840e48923011605e40bd8129007e089410e85e1079a22ca2f0c5e11e163a1c2178035049616f442e92b48bc3144c28485010a1e178488a9205100e17643ba9345254d178677e8e770bb219c201fc5e1007e02843e985f5042a09bc094867700a2072449181f70fb23bf472485d900c2024422d93a48fb305ec0bc80a103921f6401281290a2614040288923089610bc49b47d9811201422f0c0a100a207240bc817b079a1f6201fc0930142144c28080510392248c22587d30bea201444b845d011604a41b08179069e05ec785842f006a22bc1e68025008200fc1328e871c72092c2de85e0915f381c0bc817b1e4e116c4f787d8912f17d4317850906ae1a7c701412981421f4c094845d00a207246d5817902f6022401283cd1b921f5622d893c8253014405081c9124637141128221043a37546e08db7010e00ec2d7817902ea05ec01283cd1b921764302886124e2075401b82bb025236ba3e9c51300a2028428081c91246112c3ea87d3069e0d8410e82650126021c44b47d380a202841b08357115e01044ac87d2915f014405087d50a2614040e489230896024c1b0834f04ca022444bc17902f600942c7859d0d5219ba3eac05101420d841ab82250bde1f4e3e982148c93373412580d884a71bec18b41e58232225a050c253069e0d843ea826501420144045809306ae0a4432481e528fa123c457824b124a4d143dd9273124e4454a3b49278086023411349259c0e09c475248af9cde09c46f5448f8c5e4a3a0f2c08b0c920d5c1b08291091e0d3c3ea826500a205d40f28957115e092c0538e7b12ea0fec95b41e580a20794491c17902f60f2c021802483cb028424780510a2605e4280817b089607943ecc089004919261ab83610522123c028808b1b9236e46d58271079a05e40bd80890fb20092247c0a100a2022c1b0817906ae05ec2478253052219246dc8dab08b609c45ba89791167021c012464986ae0d8412982910a26123c1a787d504ca0284028808b0a02248c2258649085e02240bc817b004a257c45989ec924705e40bd8043004a0234491893b1167092c22d8dea8fb3023449346499cee37dc74a824b08b609c45ec45b786c20d5c95f448f84a60d3c1b087d504ca024c28985010796112c050808b06ae0a4424785b728fa4ea432447d58142014404580930a260d840bc83570a0205ec0e392790082112c4ac802503ca094c148848f0b6e51f49c2869f0c9319246f78e950f73116c03090e48c93179c1388df7240a381a2dbc97712f610bc22d8df6891f36e46d582a388b609c44bd425381ee01420f2c3cd00a2022c6e48efd085e03dc1e68e9906c20d5c1488dfb04e225da050c05102f205ec0508f1f079a07940e380410049079674e8dcd00a2022c1b0834f06ae099406c824b01ee0a446ff827116c2021ca2e40a19d3a01440508dcd00a20794045422782f205ec4918925004907962f3806702f605dc0788dff04e24d8c3e192cf053e0a8c122824b077203647748041044e2582050c36106ae03dc148405186c20d5c0bd817703ca22cc0508d9104a63c7c02d848f011637340288bd706c205e41a7817b039216dc13280d90f72088c7748649004a0f2c8868f028c93016c32447b981b2092c78f81c902f21424287817b124a00943dc875b25e2135c72d8f4d09662d9a3dcc0d91e3e016c77486498496020414787810b7a49c47819149276916de045805104a62f5c0508d911e3e123c2f781e51e8e177c02d821f100a02043bf92b91152129c2db86490f2a396c127870f1e7519260bc835706ba05dc0a383168b6f1d6c9788e5b108a3d320f2c0930c5e022c028825317ae1a7c2f486970142364478f805b091e0d841ab81e505224ee474e41e5812618bc045805104a62f5c34f85e90d2e0a3407d41db8bce4b12050c1db091e0284045805104a62f5c04981e50c921e442178dc916c616da3c8cefd00b6116422d8f131bee18bc34f85e90d2e0a349dc8e948c9302840ed848f03ca022c211805104a62f5c049851306c205e41a7850906ae1404287817b02ee0f2c93c8265275216dc3c892a71e5e092c324845f0faa1f646fd878924e20c6c07881d101020a4c00281c90152009408a804d1c591e4628985090a02143c0bd817700b6116422d8e8b24ee092c078808104de4eca2dbce551b91123e0bc817b1cda49e492f41e583b6094c0f28dc9258a177c6ee93dd01f507960ed80a10846022c028825317ae024c21787911dfa16dc045805104a62f5c050842f0f22076c77e809303ca1a7c24741e5869e0d8413281c702f205d40bd8ac9141a009402581e51c520454652479181160284211805104a62f5c1b08179069e05d40bd927904ca188486c41db8142108c045805104a62f5c049836102f20d3c0bd8d6b1b1a10bc6c483cb24f209946bd93a90496367c22c8963004a01343dc8d728143024c045805104a62f5c28981790a0205ec0508d6b12ca35ec93c844b1b121e449d4869f038e05e40bd89fb004a076c5d747919b1a))))) (q (q (q (ReplayFast.packedGroup 6 0x1446d987bb1b4e0f344b08dd500d2111c21187810636490c43392b11fea3a523ddcda7079a25846d9805102ea05ec06582451b6e1ff43dd831b1bab020402c805501ea37ba6dbc06902f605d40658261079a25847388e6f00b2176c040877f06361a6c4338853229a4abc6db4db39b4e0f34028807f00d205d40bd8027005e00b40158c5312c236cc22380cb048a098473792e71fd236de6b5826f124936ce73b8e290b96259413081f505be08ca6d3c05100d236cc0008027005e00b40158c010bb2369c6db844728b638a4130943f1e2e03d46fb935308b64cd26dbc17502f6032c1308e770b920f7a6d3cda700d136ce6db8db300d205d40bd8f1f00b602043c0924324e2375406582450ffa51bc6d34dd588464ac46cd4db79b6636dc3c0808100b6373602a80f51bf536de034851302ea1424280850f02f6490c9388dcd1b6e4ac421180cb048a09843fe946f254d373603485c91b8b111c1ef4db98bb216b489e4db780d2516c77e81cf0bb24b1407a845b1ad536ce02380450092516ca378e2d02ba12642498ee51e661c647914dab8846111c9588ebc98a705d40bd8c529b4f366c0ba817b0196098406c4d9b888e3c0a600c51302ea1424280850f02f64a9c6008efc9ad705d40bd8df7180237aa629c02718a5217642e92c498a700bc0168ebd1ce23006223826101952f6602c800b004e51c25ebc447081d2a0e72788451db9257e2e4840e80a300fc4af807100162a0c0148db302ae01446e04a83807e014c541895f00e62f5c5ec93691d492f6601f8053262d2f5e7938dc900524c5a5bac34f0a022d9e94d850906ae1d625b2c245053d2d8e6f5887d1d152d8623192c4950700fc03f897a93db3a9475693c11d2925ee03a80fa8fab37fc74e897b04e21f524bdc081249e01424bcc62f0d3e4e624bbd2c31d1d25d6194814892cb011c4b2495786c20d5c99393a325e117761ab850912ee499476a875b1c9e06fc2f781c90b7e0d742878edd12ae1c5c2ee874d1d82135c76c86bd078a12cc35785bb12e925de2f781c924761c6c7b64975a62228a431485a692d317d49c249658b9609840f842a3810a01f210ec12305e9024e0bc817b0b3a167c012407d81f200fa034cf4300fa01a407c8dd880fb366c0348dd9043a012403e8e891da2024c7058055005a0f2c040877f0d360a8c79589611d5245441fc8f5e92c305e40bd81c900f60092151c07d1d1200b40498e0b00aa02043c1882502f601a46ec821d009205d41b0834f04ce032c211845b08e5087603e8e891e1e140428984490126382c0348dd902ea05ec10e8d9b00aa074c12280cb008a38f40ae849309323bcc7aa87191ee108761b0834f02ea05ec01e82670195074e2de803b25aa4ad203ec0691bb205e40bd81c7008e074c754807d24f2009478783cd1e56019c2f3821d01e651cc6cd421d80d237640bd804702f201f476881c7004a0f3479581d31d520d841ab8e0b05220a8a03ec07d1cca2584768407d843a074c096809300fa382a4b0c21d1e56074c75480711fda382a03ec0cd010a01f210ec05303a63aa403780751b36382c10e8f0f005e3b4413880810fab07e43bf421d80f201d40378d9b00a6382c73281d31d5201a46ec804707f23d7c0ab8ef31da209c442987c30f8a4b3c18d829f01020914015886505be38f20e9c21d00e601b403d80771c1639943ea8d9b12c2074a4b1c3b91741258699881511c791f567958f5f0bb2366c22d80691bb24b1401593491c7908760348dd9008e071c0bc817b24f200941e680930faa087410f840e8fab05ec0bc81c700d237640238025079a3cac3ea8e0a812701a407a8dd880d3027c4b08e0b12ca01a46cd89611c16027c049802900b202043bf869b00ea258a4b2cea900e600fa4b1c8691e5501a64b08e0b013e01a24b0c09f12c2366c4b1845b1e5601bc049496392c63aa406685130a02027c2278361069e05d41ab826b1da20a441388a8318a6029c5ec496392c2366c04f806d01252586066809f12bf01fc07d49578eb617bc284850f00f64bc492983fd09a107e634d81f89277176c94649278a9e067a034c0690125249603a947a92474c0495e48b38c421aa2457cec51e8e22ae8a58e9c912f0d5c932485d9d8a116476047d9844e117c22d8f2e8fa701ec7f9477589d215ba324d2f109a1089e28985090a02143c6ff927708b237ea112c7190e89074e0ab8ef28117089404586231b02089c1a7836104d635ac6cd82510a2614046c8844f08623012045c03f0016022c6b78073044a0d3c1b0822704d6366c6b580751b1a35f47dd8d7b03a63dd43da45e184e64db48a542279b22089401f808b1ade01c46bb80731afa01d46c68d81108e1e4c6d38d9f0bd61a7c31780e90d2d089601f808b1ade01d46c680731afa179c0388d771ad6360400c8d97044a09cc6cf8d91108e48146d38d890be2089c31788491b4616b43028f7510bd089e6c88d811ad6144c1b0834f0a0209ac6cd844f04a210c491f42259ade01cc6be8d811b2e01d46c685e700e2014c00c81fd0f821f0c34d9243259e217c0948d9b01d208946c885e70c0a1e4c88a85ad1b3e36246d1862f0be22122112cd771b1a14241ab835d0a1e369c18e84d7096630ea094c251053d028621587ec8117033407d405182f205d40158e6d242636ba01fc0510126) (ReplayFast.packedGroup 6 0x2592111c0f504460f8496282270fb2123474e41a581fe01a402885bf0c5e1a7c0d2866b018219b20d2c0510bd201a434f862f01fe016c01385bf00fe0d840ba835702f6076c14780810f02490c34b826f01ea0a4496d83d9019639fc211847122624af46f581a50ae24f8a238c3cb00b602043c1882500d216fc31785e9051e0f84781879108e50f6602d80810f064b3c5b280a2851f006c97441db8bd21a7c31785a10b461eea0a7c62f16e903fe01f806900a2009c07f814f00e201cc00c85bf0bd2006c31785a70d3e016c040877f25721a6c34b869304de182472588450dd63ad20a7c5e90c5e1a7c1b08357256600fc00c85bf0bd2006c31785a70d3e0d74287814f0d7a1b34365924925be19b20a7c0190b7e17a400d897881ff016c040877f0d361e0401f83c50146014428985090a02143c0a781db00ee0f642b8857f0bbe377493b8e69051e02443b680ff02ae39821ecc5130a12140428792c507b249dc22d8f4687b311642318dfe829f016c040877f0d3600fc039814f07b2116445543d980b602043bf803f00e61a6c4348eac8447177c2f38eac83b70f844bb947d0c11053e0ed92c50bbe3ab2063c019003616fc317869f0bd2169c349850906ae4a8a051cec5004e031c7608051029e100c75e802f014617ac1118958814701440a7870f00a2053c2018ebd005e031c7608edd0bc6028c42e8ed48147031c760805b00d2053c762805108063af4017822301463b742f1862f0d3e4b1422d8697051a37ca051cedd0bc63a3c4238e4f07b2028a111cedd0bc6016c04092c50efe116c95c8df300e22a0a0a7cec500d2031c760805b00a216fc03f834f0a023b2420683cb029e00fc6de80190052417404088f51daa1e0c76e862f0d3e17a4412929b0ace19ac211847108b61a5c0748df2829f01a401380c71d82016c028817502f6314c22380cb048a0984738808111ea1e0476e9271256a16ec3848ed8818f01440a780c700f2088a063c05107f20ff476480c70447056472740c79d923af401f8493269e387a013c00b007e01140138e1f00923af402880c71d82124c0a7c3fd1d91031e005803f008a009c70f80471ce201a402885bf00b6057475c80c710a63a3c76a85b70f1a37ca063c22325e21772013c00b007e0114013805106c20d5c0a786950bde031c43f8297042a088c4ad89ed02ba002c01f8045004e39044ab8de693db3bdc6fa89578bbe2d8249dc7810efe49c495c92e50ae2177c95a8e8a90ff002c07a803e818f014434a85ef001600fc03485bf0c5e1a7c06346958d2a053c005803f00d201442df885300163a640138ead0b6e177c5b08dee8d2b053c005803f00d201442df869510a718bc34f85e9018f031c317801100261eee1a7850116ce1a4a34ac1f7004e002c2db848d1bf637fc3c98e0e891b01640fb80810efe1a6c95c914b115e21fc797414f801600fc028848d07fa01642f68047008a0124013800b00d2053c34a8e190102074c3c0877f048a490c34d91312296108c9d48e408d2b0164023802700d202043c0877f24861a6c8a5869509264af47428f590846074c12293a88d2b011c03485710b7a07f4745826f0022004c2df834f0a0218bc34f869516ce031e33580c70cd9053e0a78e28891b014424683fd10a61eec0af815d1dd91eee287800b0bda004c03485090f75214e028800b007e1234034804507fa17b400985090a1e38d40b18e230f77088c3ad92d912ae1344928448d80a2002c01f80452705053e0af8f0702a2411a028c051029e3b342468f0b005e214c752893b1e4e1eec2f3805901022f646f2877e8f77053c4298ea500b201442468f0b00fe01a43dd8e870b96259413081f504660b7c1708e3909323d9a49dc14f10a63a9402c80511d9a1234785802f00d205d40bd893b001601d43dd8e0701023a1c3c0877f04c2490c34d80cb26c6108c994493b879a053c028817902f624ec74381c7008e009249dc05110a6053c75280591275214e0a78051091a3c2c4f683cd10a625824f6c48d1e1600bc034817502f63c9c02d89ed1d0e098402380cb0846020479f878124864af407a857127c6381a4f6c05b1277123478587bb10a7011471c815d1dde12642498f670e323d423ddc48d1e1619f62de802f02ea05ec04081d30f02091492191170195123603482e98b9201246e242c980b222120a7cda700a236cc3dd800b0092011402388530592123417485af0c16002c0bb886110ce49c418d808100ae19f470a8bd3029e378233ec93b0cf90ba60bb8e771c5216c478985d50c0a2184938803702a23b845e98e50859301240238045079a01a41748e771c5237dc2d8805501021e0418d927110ce075430282c90bae175478b8f1b13da3c4a174c047008a0ba42d792710c16219c18d808100aa37ac49d8de693db18bc35985c725b524ee08c81d490a701443dd8045001636cc6d388530102016402b8e1b1c96053c0af8ea090a701443dd8047008a01240088db31b4e0c6c433885313da016449d49ed8636219c1e680691d2a27b470d862f0be612649578eb10bae171c75a86b30b4d214e73b922f1cdd1ff62ed86048f7736cc6d383cd00a201a40bc817b12c21eec21184470ffa36dc04087810efe490c34d8dab256239dc74a81c710a6009403a8d6a9b6f05e40bd805300b200940e38e6e8ffb)) (q (ReplayFast.packedGroup 6 0x366e20d841d0485365e90f922d06cd36561cb8b249b230e5461e4d8d80e620126c4c2b106cd36160f382689b03483c1dd4d7d803a052a6bdc415081601bc9294d7780da08423aec55b07661d726b9c3850a6a03240c982df04d135be34885a69ad71bf42d34c53847a4382600c38b019209aa5ecc68f21c12f4e34686a296eb0eac1b34b678f66144a5b2c83903e2010420a4b638b4e2d8410783148d831b0442c4b618dde1be42d34afb83c208ba22bc2ad08ad2a0e1c281e713db08e4133497b8d0e1a2c2d3497980ce4d424bbc5db267d25a6276942492c30de48f0457f8a7a15fa4adc5d5267d25662d689f692af016c97241e586ee079221cc46d087124ee2a49456924b0dd490148af870a4d62455c071229d1cbe02f936285570714155462d8e5e18b23b3c1c50ecd21fe1bc87c28a1f0e24287448d86fa123201dc03b22611826033860890cb17cc9ae485d86f64ffa16cc0651089076e2e581da818f0b6406340a38b9a028a429c3cd12c120e602788388fb314dca15422b84563ed23eac04f10c91f161d88691040a489a3e1c529289d1eee294921b289d1e46291811706fa06023c6c20125fd1ade37786f90c991a562a983ad0eb11a0e296856e844f188c113467d8d1a1352336cdd31ba21452334d2a1033917761aa834904cd16de2a48133033915fe26d92148ae70ea489d45138832148427b450f8da61d0a246c52b030511ce334874688e30ec4346875687b315343ac8755072619dc908819e86bb1bc49aa42a38766156c26a87590d124d52113c0bd0716076419a9219046a0d6c041808705da0474975422387664b2a0edc04704c207d20d2c43d088614520a7c5c7015903fe2ec85af260a217c95c84dd1151031e08186b6814701341ef40938c5e17cc349408b89ce1c92034c06720a1014636e8858806f4d2c0fe402780e203c2001c003004e0a8c01b8d8d01260fe40348afb1b1201446ca406981160fe46c48d95008a01462498d72806f024c15180031b2200dc6b780271b2a3604045806902f21424287817b07c2116c7f68d7d0392028c6c483cb0092009403b8d77099e12ac5da8625040e080c0288c3881470f841e9840c81270a8c0138413004e000c1518d971b0200dc6b7808b00d205d40bd83cd012625846be827108a645446c487c3088e4b3c5b280ca8127022c029c04908290146137827504e2367c4b48d7c806f000c1518052804f00dc013806f00f900de001802707ee36241fe8d97079a01444b0808b008a35cc0238d7b0932368c0498d9f2782218493880370e323612049c0030116009c1e6805112c202ec0bc807b039202c403483f71b1201146b984991b46171c31792db0d9619ca028c3f71b120ff46cb8d811afa176c22992af1ade217c03a869b00a217cc492925304de12fc0fe80631aed014603a85b6804f0a8c0138003011601a4174840e804f188400184091b0201a402880270c5e17a407f80030812014e07a808a80a3000c204808b00d20f6438d84091b0a35ec1a7835d0c4e1c541778da3058a2e22013cd8d1b22367c3c98d7c8007000c051802700a201a40638093029e0f6473d802d03b63cbc02981a51df9014e0e4806902f205d40bd83cb088e0094065805300e609140408dfb0f0609d496841db8126000c0348051018e053c1ec8e7b0bde072401385bf0c5e1a7c0d28efd0796111c2d381db0cd506966e6867c829f028c0018093018e009c03480510b7e0d3c0ba835702f63a6402c814f038e073c4b28261180208a4065802f1dca108c04087810efe490c34d92bd22964dbc2dc8f2f1e6e3ccc317869f0bd21acc1dc85a7078227820a7c09300063a6402c80a3018e01a40288e7b005a02043bf869b22963cbc317869f0bd203d407fc36106ae4aca049c0c701ea0f3401389610126016402a8dee81270d5c1e6802712c20d8414880a302f605e40a78025038e024c063805100d20fe42f6937f01fd053e063805100d20fe41e6802712c2028c1b0817506ae05ec029807900ea0a440a7947d01fe259413082290196108c0d2802f01021e043bf92430d3621cc95e88af0ae207f46f78ead0ae6117c34141a59ca2055c770414f8bda4e4a07fc14f01fe3c0c457802f2079053e0ba817b1d163c4c01681d3010209143c080cb248644da07fc17502f603fc12280cb0846053c8a587c30f8a209418d84730102117c0178df6829f39bc74a802d20ca44c207fc5e11cde074c74a40c780fe00fc4bd80270146000c01f80ff018e014c00c801b00d201442df807f1b9200a4040877f0d3603ec0398e9922963cbc317869f0bd2053a07fc05300363c7c4b0807900ea396c3ea81571dd1031e211803f00fe25ec01f80530006028c02880691b92031c01480810efe1e0c34d882500a63cbc8a584731d3201cc3ec400380a203fc014802b0006497c7368daf08064cc46e881631b81000e0348051004e03fc016802f0006028c2df81a501b239dc1e5844701ea35ac7f6845b215639bc74581c90bde18bc34f814f8d26053c33541a580d2014401380ff005e028c0ba817b04c20f6406584471b363a547f680f51bed03fe0d280ff00b60f84051802700a201a411183d901ea02043bf92b916c611c411387d910fa3d1a238c05b01021e04921806902ea05ec962893b0bbe09140658423088e44c478943d9843e) (q (ReplayFast.packedGroup 6 0x35f629e84b4802b00546be4eed87663bb2965c399072e2d62123c1710236091c7a152c3873616da95fc7d927ea4fe295bc5c70cdd4ad635f8744a56716fc2e3871e9cf704cc73d52a7865e080410b8572a547173c36c52a18b9607d2243c01d0566121a70fc3351c3d3bce1d981750e660e3c779430b8766395414c814a857b0c2c15e529783e6005c2c682b8a51f07340108019028e0c72946c6650da21d0a8e3d1c728021d02776c1770e66487c77642bd820e0af235dc4dd19550af635d82b884ab171c36c418582e20af412a818481930e2c06452778d7e1d0293ac193274209920b2c165033949ce37d8146a4bf0e0c872c3a121c949461b582cca49f012c132521585664852920c6ed2481492637686f727e1490637b864c8d7317dc35c523f823250a291dc7530db63d8a600c661180148d61bb873ea46716242e5806ca45b165499d5215865e1e323cdc79b0599484e006801d024d480e27392328c27184c11751ef871a4eaa8f0c38d06cd453e1978314a29b172c3354dd987661ccc0bb921f248a194c6ec5149874e3fd27a3c3751e8648d47a3513d8cbe3a0c3a1513b856a0c52242c4850d7944de39a82b706cd44c62a3854b1a6d448e31e911b8d7e1cfa239c38d08e5445e0e381c9045d443637d8724a1cb0cb41e04f63868a0a9c7b150d98cba1d02304c3c50c1142ae1cc8ceca0cb04cc0b44fef8a663fba7b3c22f1ece08ca823c5491a9d40f61d18ff5866e0f027f9c3830e893fbe3318f7d8da21d0206fc5330e8e1d14328866301bd3a961d0832b078117b61048318868f17b42d342c386960c5a15fc3ab1d49095616182bf068e095215ec3730579182603392970c1138d61cf854f074608041958f7d0f62228c1e0834b069a0c5471a82929f6b189c1194f7d86560e7c2a78927033a03340968f6d9eda15ca7b8c3a10dea448a7b6c35b0f193b7676e87a0848f1e743d087e90fc6091a15ec79d0f461fa43e582bc9ecf0104a134f63862a07dc13d42bd868a0af412a47e58402085ca0d81a30ae51e6e3cd87e49ebf1afc38f4f59841a0a427aac30705213d4615983669e9b17140f942818c7a1aaa13ec281068209f27a3c11b28213d0e1ba85252405225602788949e7f22643bd89249cef14ac1be8e7709193a0e1358267008e3a0a79dc54f03390116023804505d935be3478d6e9e6f0bc402582ee9e67153c1cf819c924f0e7c4934f2f8086113278fcf1f00820bb2129c12d04a53cae6d2873b1b393c9e1f884129e4717142e082f283d7171c339411f823e07ac1794f1f85da3b640f84f1b840a0a5278bc2ad0daa1b345b14f138e6e4dda787c13d026e0092785cf0300ee0a42783c37f24d5362639a8d889e070a5c1488efd8bea201277bc38927ed3bce90f8eef8a6e05d49fc8dd90c5e1352776c5330e8e19446ec40c58a6a0e1c0624ee589061452770c7ad1dbb1e640b442138756084a3f9c3ad0fe53b6617685cf05e13b561d583149da301e40a54e5b8756396a5bac2ad16e93a162a484dd1d093b3617785cb1b7905963d6879902c93b2633b8ec591461d4a760ce350e3d01b6117823500da49726cdcd9b06cd189631282329d7b15640d54eb98dea0c5a75ac545103620d423484f109713ac631087269d5b1e843cc81669d5301fc0b34ea58ab205040d54ea18c461aaa73bc7a71ced3a761d383c09d331a243ab466988f6152433447978f2e05b2747c5251d1d3a56292836f1d1f045c0c04dd98e623dec26a855b0be23762746c11728513a2e1ef933700920992744c5970b3a1a4a743c0130046048a36bc3850dae19943a14e7b9cf61eb23fdc37d0ff5370624086ed0d9a3702742c47b0cd139fe15683129cf71e640b54e7791361cfa73ac37d23de1fea16bc2d706cd39be0d1809c9cdb0ab437a83149cd301ac0a54e6580da2012730c235045e01b4979448980da122272dc13d27c9369e1d88da69cab1bd47bd4a838cb62a0a728c4dd2429084e37d8141062d0846109841f042201dc2694e3d855a37cc19187351c7921ae2ad83b310d5393e096819c9c970e2470a4e498cbe143a71ec2ad06460ea439b8b629c7317c43834e358db619dc3a94da78d221a3c6d34e298dea05343a24e238da61f6270fc6d503c20bca70dc66104d10a8e26a86850545386632f93f89bb3485c94d486b90d637643ae4e158cba1d1a707c2010629382e09683129c0f188c3514daf839a36ba701c23907621a342388d8d0bf2489a6ffc20f244d37ee21a91b49bef13e49f44df58e6e08f41b34df3870a079c6d1c6d505dd03260648da28f531ea439f4def82f20abc42b4dc981de3722062c11f0189095e12b87cb0f4537ae06682229bcf01dc10a4de5823a047c012428f875a0ab43108db326121bd46d585b30d0a1a247bd8315062e0a3c96d8023028d37861ca8397160d3776317826690d71e144358073044537668d8886b00ee06aa6eac09f0919374e1ed8d7a9ba30d6c1a683611b2d37361ad834d05dd372607680249b8b33840998b249b830ac435e4dbd85de0bc402581f09b6f08045e34a2b945e28ac2d34db385621b3494a4abd8a4e14ac55e43eb8de60faa6d7c2af004936ae36a871e9b4f0e1442b921f0562169a13fc7e7073609fa6d1c535032535ae34686a88e031c046b54d9f9af6002c0219253082536361498d8d052d) (ReplayFast.packedGroup 6 0xf2c2e8946f25b6081410485f91b4236a4305885f257221f416c8d711af2364c22c812b257503fe054821f01fe1cdc39a86370796174496d8f650dca20344128f41266e108c08946e581fe02a410f863728de17e47b587370e6a0f2c2e892db1eca082410285d3115221f416c84a71c12457473146378152087c07f8ecf04363bc402d8f0d005e02043bf878325724b3c31b8f650bbe4b9422c8f408c6f1cdc39985f50dca1a72228c4230ce503fe3058451015203fca3785f90416082410287370e6a17441e592db0bb2217c95c88a9094e219c18d86370bb2016c42f92b925ca22a4253845908b6055c708915d1cd518de02d8081005618dc0a581011c6518de72e82d91e9d114605480ff0e6e1cd42e883cb25b6176402d821b1df2182c42f92b925ca116477540ff8bb2016c054821b01fe4e7477140ff8c6e176402d87290f0200bc07f87e51ad2057422847e58fca0bac07f802f0bb2016c394815d1ac2114622890a510c2217c92192b9256222a4290847b093e10642a28fde8fcb173c39a87310db11e0631b8f1902ba055c71587bd1ca51ba639a87330bf20c4438346378bb2016c054821b0c6e4d4c42f92b911524b942538ee30e6e1ccc0ae81571c56394c42d807702024bf40a588ab0fca08246fc869d08c63c5231bc05b005e36e2054c6370dd202346bf80a91d2e51ec43c8ea30e323acc3898eb712b2219c18d878090f31cd439884931c3a0b7c24892a31d651e0601784991c3a012c16f81270202426c72640a9811a18dc6bf947b0dd21e0474d808f811e0fdc751408fa8de17cc757804f251221843c4815902be393470e810100f20b7c09092790faa05f40c3808f048a36ec01480a88f03023431b8d7f28f61ba411483e108263a7c38c8eb30b5a016ca37804f20a24c14757885f10ce17c495c831b1d6e0b640408e4d0056387416f92f68c6f18dc0468d830dd21e0442f869b0bb607ec434826f04e6363ca398da08c6f18dc34d885f10f21ba27bfc4230b96211e1308672898f1814263943e8c6f18dc37447818c161ba6a3d82291d4e1ba47318335045202346cc80591d9e1cdc39a81c71efe3c3401780810f021dfc921869b22963d944238f29079a17cc2d385a90b964af47b0842d1e81211e42381591ed61c4c7a94f7f80b23b3ca3787d528fa0914794884728fe3daa374d47b065e0cd41148ea7011a366476786e91e1a00bc7bf943f079a02346cc80590e6e1cd40e3877f0d36452c7b285f30b4e51c40f192f71c753dfe6cc8f0d005e3a9c7678f290bce4bec9cb8f7f1c114e5e2f3802f00b21ccc038943f0efe1a6c95c81fd25c609bc253933d24f63dac71d939709323d4c38c8f68a5f73a9c02c8ecf25f63d92374cea700b23b3ca3787d5048a1ba4a3fc5f10bc23d92374cea728fa3ca4a3780591d9e17f4a3f8dd71e8249847f6877f1c124ae497184a70dd151fea3e8f2928de174c02783cb038e098402c8ecf0e663d047f68e0900e2025401281011c7600ac040877f0d361aac99181fca8fb51bc2f98f65048a01642f08ecea8f702347da5133a2664b8a1a3c7370e6a0f341a3534ba6964d6aa3cc4bd0e0d51ce39b873328e551de74f80671e4151ce2f9869ca8e31cdc39a81c728de169c78685cf09323da2a37c7370e6a071c1e585d10b4d51a6137869ca0c30f3439b8735038e41842d385d30be64abc9448f14a0c3172c2e7933f0bb64184759533fa67e4d4c7b954678bb2176c74d54658b5e16b478c4923885a16d44918476a8c7017c1388036a8c30ccc935545f8bd217d4118545d8952178c373545b885a16d49728001257900de2ed80369d8b153c1ce87e70cfe1ec47624f5586b63d52a2bc1171dba3a3aa29c6610d4d369e3998da6a7ef0e2429793f6a89f0e9c3ac4857870a215c6fa8696a89b02fc2265445805a0202a1fc059010112ee9e584baa5c7179c9714871886a00d4438542b8ec632eaa12c3a706fe0f02a08c17f2803207c2b4536b86fe4dac1e053ff8a5a4d042b753f58a3214f49bad37528514fa63fd937903394f9649293790b6d4f8e1c18e14a7bb0ec43ab53d78c22102a9e6c65121c14ee606b9210a6c70dd40c04eef871e3bba736c3291cd90a3e194828ea51b0dbc9b15131871a4a325ecc54122612af61208bd890cb147455e448586ea511215bc2b709090d8603c8864869f0d84001863d069e09aa9dac02d01b107e602e81f88f930dcc3e4426d80e209b23ddc3790f754e969d287aaa26f05e489b53b38df613329d5c37903054e963cf9358a7470d2418b536386f24d8a9ccc87f17d14e4e2a085430a7a2d4a9c1c5cd07bd4dfe1cb85b6a6ef17ec2d3536d8f2a13329b5c35306920bba9b4c05911154d9629b8748a6c70df45fe5361883e08ca9aec39f16f52dd60bb8b74a6b30dbc0c153558b9619ca9a8c5c10b8a0bba9a4c3a10746107a99dc39b18854cd62c6944c9b5f0e1c6d782f105de071c6f253298a6a1122978c1c725e12be657c887f14954c4605d8024a5ff16442cf86729ef3172c7bc41ef8b1207ba979c51d0a3e146c5604dfb9bf6470a3e1c37b0f854bc60e4822ca5d30e6c6224ae395c62baa37ec3ad0dfa44ea96fc36f06da0dc453d52d9a4ae067296ac733055a4f5a968c35b069a0bd2039c07100e639fa966c51d0a3633f2572c39b18692b8e572829d15c5)))) (q (q (ReplayFast.packedGroup 6 0x1f942d385f90be23a5c0348f148fcb125c31e80570e2b1aac4a544978b8a015c39b8735038e0986310894b04c102be10f80570e6e1cd40e384970fca1714057842d10f902be3f280af10b61c5438b8f3d02c23baa42dc4991e951f9642d8497043e015c3f288a9885a2eba3f2c0af07c2015c1a883590e621ccc20584990fc9216e1408497815e015c1a883590e621ccc24b849309323cf43f2cf4b0e321f9224bc0af043e216c45485cf092e124c39b87311eae3d4c310866a892f015c288850709fe143424984970cdb3d5c4b2866c915302bc10f88a890b702bc10f885b115322a4086805706a213fc04f842f0326045c52f48a9893207ca42dc7190dd3015c1a883590e621ccc3f241f380ae3dcc4b28de2815f1ba4057885b1b26016c01781f328da3d020f9d33100ae07ca43ec93704c1216e05786e910b6015c9d0804b06c60d4443e8f411f7603e4135487d9e8a3d2c2dc85d9267e2184921887901f2373a43cc0351159216e02b85cb089207ca3f2c3c10f0713a437241f386a2141c1ac84ff0e621ccc1e087750dc902be02b86e92742087c39b835106b21cc43c1842d085e02bc2e2933103e61f944b2866b1b8636fc34f8ddf078211644b147e59ee610242488f5683e7012c02b8fbb0b8a1cdc39a81c703e625946ce802f20be3dbc2f485a7004602f409141f38b8a1cdc3988d6d1bb600bc335869f20be377a057c42d085e1f9402b93a100960f8420781f3015e4ab407c8de31bae36d42dc806503fe414442d8dbb08ba377a42dcdd71b5a116c85240af885e015c9d0804b015e163c0f881b7017a251c07b8dd71b5a11b403090a483e7012c02b81f30b96211e07c8dda8fcb015c22482df0b9645046ed80bd02491e0e3c1821f0e66015c5d98731176213a43af8bac815f0d8c28880851b5e02bc07b809c8f7b11ec7ef94288f07015c10f893707c21cdc39a81c70816171413046e9843e0f8471987830dd21ef471b840d09224a6472247bd80ae1cc45d887330e3239143638b8109d20ccc372478380ae10b421787819c7e25946d846e9843e38cc3c086e91c6e389402b835106b21e0c38a8e3b092e36c44b28e2107821aac1dc8ba68f0738cc1f080570e6e1cd41a8835f038e0bc40f980130082011c2d38d75081e36c482e85e91c851e0602b83510e620d7c2e585cf1db238fc722842d17621b1c5c046e987c2015c0e384d90dd2171420546e989b20f8439b87350a0e143437484cd1c8e12a44a093d70b4d1ba637484d907c21cdc39a85070a1a1e0426787951c3a1e0c9718e3b1022219c91747838e12124472247819282169c2f5840a8dd313642558e170f2a387489c8e330e6e1cd439984591c8617c42d386930d83188449a46798cf2252436046e5a6162eac304cba50ebe2ea2224c04b227d0d1e94c872484c318442d3421f80ae144427f844b12ca11220f6c1c10c11078e02b836306a207b40f985cb04d504ae08981c70ba21304753805728fa20e207fcda11afe0d8c1ac829301fe360a089c1c70b8a0d1a07fc27316e102a639a87330bee51e202bc0ff0152015c79040a98152086c0898057038e13042e7812b03c6078410f82608c83055c73342619dd6055c72e421f9e964bdc105c4991c6504ae09580571e0904ae02b80ff0152071c2e884c11e41015e08980a901fe071c02b85cf0982086c77381571cae05743de8e2e80af044c054821b043e02340e3812b041609842fd84c128de16a432080570c0a218492185811dc6055c72940579e1a398c017842d00ae23c2322c60510c2490c2c08e2b02a2394a320c07b0bf6456420a46379dc63bec24c8e2484c3082c31e812b022603fc054821b043e3b9c794933f10c2490c0ab8e5702ba38bc1308f010b0300bc9ed42618a2213fc99b934f089d082e08980ff0152086c1b18511038e09841e5804f0ba251bc260820904163b9c0ab8e5702ba38bc956810124b24d3c93f8e6f1b5d098608980a9043609842e581e303c23bd47888f730932055c71f92f71ccd0986130812b022603fc05487370e62071c2608f351e024d4c017920510c2372c92192b10846211c79644c18e6e1cd41e6937684c303fc054821f0e6e1cd40e38f291ec20f342fd84c08257044c07f80a90436087c39b8735038e174ca37812b04c23ca47b083cd0983172c2d342618152087c10d80ff0226174ca37808d038e04ac13087370e6a175c22885cb0b4e0f3420744519dea00e47b9849102ae3d5c1028e66825704ac130cee31e1a3c042eb8f1d02ae394c26586e88257174c2b8802f085a4af492188610c163bc4794807b02c6055c7a991591cc5044e07f80a90436087c04687370a221cd427f81c71b32361c6c783cd0bf651bc2d38d8b0b52172c2e781dd03c236746d2860b10c221b49768d93089210b40898f2b0c89044e1a883590e62160408986c91fea0c8467e41138d8e19045ef40ff811a03fc0898d8b0256364a102c4c10dd104ae054821f011a03fc6cc85af0bb24c14902886110be35b492192b9040a3684130945b0256172c6ce42618bea1cdc399845b0d3a0a346b8412b8bb21cdc398915328b600046ce812b25610816054821f011a03fc6cc85af260a217c95c8861248617649028d6d0e6e1cc422c905128b600046ce8f7f256104ae1308450822702a410f808d01fe36642ec87370e6a) (q (ReplayFast.packedGroup 6 0x21bc057824526fa07cc79840af80a23c0405480371e5a10b4000802f0b6a4af43ff869b0b8a015c39b8735038e3eec00985a70bd617bc79c935b1d350006054821f00a21cdc1b1873506a2071c00085c502263c046c7822b006e3cb4135842d03e63cc405780f3054107ce39b87350bd2169c31089fa806f087c3108636800301440008d8f015201447808f2903e63cb402b8ec3006e372c1288e9b08a603cc6fe425180a2015c0548f011e5207cc7968ec3006e372c10f82511e621a9407982c70543117c6fe425180a2015c79481f308ba1aac34040378b5e21c415080371e6211746fe41f380a23c042d780a9043e015c4b286751b96091401a842f222a200c921878b10c205bc6fe803708ba4efc7984037a8ce4812000c0a900ae000412880371b3a362c4b284331ada1754902403783e610a4219884703e610a41ff84330b5e02a488a924310c201bc30085db006e3aaa219c3cd0152015c39b8735038e25942e585a70ba617cc9028dde88530f3439b8735038e3c4478a85cb0be6169a0f9c21f038e07cc78885cb0cea130475f82451d2e09cc7f441f38baa02a402b85af07fe18044309243222a10a4249849103e64e843c0442980ae144428384ff0a1a19b2128c001079a02a410f80570e6e0d8c39a8359038e3d8478689650b96375c26085a71d9e10bc75385f31eca0a4c094c27316e50006214843500023c3407b8e0901f23b3c1508dd68003000478a85ab04a23a5c2ed860110c64b3c75f85ab28c637e4a3980f304de04a46e3425180ae1f4c1378ebf1fd2094407c8dc680030ffc000806f006f071c26085cf00ae4e342fd92530b0a015c283850d20aa1922000c0a9085a18f41e6821f00ae1cdc39a81c7086617cc2d385cf00023acc1ff84911d4500062ed85f30b561cdc399860510c2490c9ed800128d200da21ac63d0152087c02b8d8b085a1aac5d74429815210a46c5842d0cee18f410f805708671a945d74429815219dc31e821f00ae10a421986a5115216ac33b836306b210d407982971bf21f4ca318e96886b18f41b1835104d6371c2188251180910ce21985cf1d7e3b6c1ff84911d9510ce02080a90cee18f410f805706b21ccc0e384c103e23afc3529227085a34cc62c867f1a3d10a6054863d1e1a10b47678f0d0cee1a941ff8f530852173c2488f688853087c33b805706b2071c2608b651d4e489c1398c588433016401b420b85be45020fdc26f04e61f4c6bf41e7a5a650fa0e1c05920c502a602887370e6a1cc40e3821f1e423c141e681131e82082c0548f450b9619ac9f884c11d8e174c2f98e9f1e9209cc9e0885f0d3607ea054c20b048a3c140288f2102263d042d783c3079a015c39b851106ca141c27f81c70c7a10d47a580a91e9218ac2ea895b10c2217c43686470d4a25243b486af0d863d3c5c481e70d7102a610581c70e6a1cdc0288f21079a17cc2d381e903ce044c7a081c3086a091402b860b10be3b1c05485db1d3e3fac3e940a99e963c1424c8e33043202a434942199e823d2c78285af07861cc47a786af04324e3474f81c110ee1da4918863f173508661ac835f25ee0c5a0e1c0511e42044c7a084351e96082c1228f050b5e358c02b87290e2a3a7c9c69055060639747a786af0bae070c7a4845d1c020174300885f10ce4dec18d86e7095a3cf41ff8d93005e02020e1c5d70d5e16bc1e1862b12b64c1c430885f0ea21d3c436885926f64df432381c3038a1b9c21484330e7a086238ac0511e423c140898f410b5e1ff4430924310f2373c763946301ea380221ac0511e42044c7a083cd1e0a015c39b85110e6a0d9428384ff038e173c9d084c10d72169c71985d31e9e3a7c2d7934b0926364c1ff8f3c84173c140288f2102263d042d7821f00ae071c1058dcf0cea3d1443c924310c210d47a585cf098225dc74f44359e0a10d439d8731176119d639b873126a9082e7828057008e19d40f885cf1e961c5416f820a8e2b01447908057008e07c42e78f4b12ca3d147828d63043e1ca439887331dd61c5426c873b17a22ec41ff84e9085210cc2738d9317922f0c2a0815709164f2c25b47159e963c14349c4911e7902a61a887310e6602a487287828d031cdc1b183590e661a4c34c85f5052118de39b873122990b1e2168d1e815f347c4f7860f0b4d014602b80af1e0a014471593a1092e3c342ec9465058e371c302885f25720f9c07a8df887cf018422d9152858f02bc75f809f092e015c05780511c564e8402581e305be0b1c1228251280e3c42163cee31e323c342ec9353054b21444314051815e3c1410f83e100ae1cdc39880511e2225942e586730cd6371c1228ebf0c423c3420782c71e2a384c15242c78e6a1cc41f3806912a20b1a1f3c7350e662554163c0ad1d2e3fb4152c0f71bf101a63b088090549014605784971e1a16ac2ec860510be1a6c1f0840b081e01a42e780511e3a0b1c4348e96858f04349e882050c6e054c7294051815e173c78c8589092e3c342d585d91e0a181442f92b9021a015c1a8835f05b23dd40288e531d2e11743e38df91db218dc22d82c7170501a624b80af1e1a16ac2ec860510be18f402b87370e6a01a478e80511eea3a5c38a92da80a316ac2ec8f050c0a217c4398861078a3c5422c862b0d020f9c49c805080d302bc24b8f0d0b563c1439b8735038e) (ReplayFast.packedGroup 6 0x50ea10cc5590379082e1c09148840b0dfca3041fb879a0f2ca3a41f38f4220b424e41e78ada070e3998553242d05f691087fa80a7154c341403d807a014a095d1ad096643c2094c5af005e4af4969920082270bf417c40ff8c5e18cc14b40af8b12164c3374069822e296202bc2e90146064a028c52f1fe500de027800110a65152000c50d0a0e1cd439b805700020f2c41c85d128de00dc0348f3d015e3bac99b8ec7092e3d0407f85fb25b617e4790857b1e9e133402840ff81fe0fec0b18d9281ff3a7c7909477270e220c7a785f11e9102be03480371e7a015c00088950ba20b842248f4b092a38ca047c6f7099901a6374803700ae0004a3780690bf23d3c39b83cb0e6a174496d8f490bde20e4399874d266e15ec5e74069806e01a438d8f4080d300dc02b8001112a0b847a58e9f0ba2112471985ad0ffa219c18d840507ee364ca3b93bc80ab2f3c3af8bcc806f01a42ff805500ae000441c824528de17441e587370e6a141c399850d07f64cdc202803725b617e42bd84cd179e2ee45e0808f015e19fc7f440af9e623e042548f5c811f3b0c76f84a91d9500de000933700aa0fec03485ff28de015c41c836306b200dc14985fd0af61b6c37b87290e621ccc5e78bcd17722de45e085230a9619fc1ce847b1e62359c3a984550fd500de0008055080a0fec03480371e4a078c75140378a0e00042e8805507f61014286946f0be2133499b80690bfe00dc02b8839015e023c9d084490e4502be283800100aa0fec202850d099a4cdc03485ff006e015c41c8495068e02ba047ce2f1c7e023c72340af9e6a3dcc7c1808f8cc20142034c0550002101c02b8ecf080a3d4c0348f2928de174441c83cb0e6e1cd4283850d011e3a9c96d85f91eca3dac2668459095234e42bd9336811f4e1c3c98f6b0be23d92034c3fb0001015600085d100ae01a402a844901fe023c095800128de174c7948e2f0bd217bc0158ec31e6202bc74d408f81fe015c00085d100aa112444a82e100d251bc2e98839048a0f2c39b8735011e3cd471785ad00563b0c09486051d36218c96d92cf1e620a7c4c1815104de37f472b83012811023e0e380010ba2130407f8055011e4da407fc057000201a441c824528de363c08985f31b0636646d081fb1fd10156034800128de17441e580570e6e14441b2850706b213fc1af81c700aa363c26086b90be60c5407f405580d2015c0008839048a51bc2e883cb0e6e1cd402a85ef0bf64b6c7948ec31dce3cc4152928881c305f40de405580d2015c0008839048a51bc02a812b1e523b0c74d85e900b21784798405580d200dc02b80e112ca01549b48e9a80ab17fc000946f0ba6015c41c8245009e071c2f9805503863aec77c80af1d25070e1e593691d223abc7f482751be2055c0ae81631c9a387475184bf04d9038602b800110720914a378f2d1da63aac2f980590bc23dba034c73700020f2c39a85d103864b6ca3785f90bde1ccc35481e700d23d940708f6a80d3015c0008839048a1cc43998bcf00d22f320f3c6a90e663b5c0708ede838700dc000946f00ae079c10281c31da63b3c4b285e91b7e417476b41c3800251bc0f38205006e174c02b88390e6607cc2f48f611d4e259402a81c304de1a64330933683e707cc00085d100ae1cdc39a81c70f2609847b2420586c60d646c18d7f1b3217a41498da108b209cc3078c6083e700dc02b8eab1d5e259482e8dba83cf17fc01b805703ce016c0f98eab12ca015498b41f380b6222a02ac02900a9079e6bf81e380ce222a070c4590e9a351a054c45b08b2384202acdd726d236ea028c4a9178100de000863d00ae20e41b1835104d6015c000883901824cda000c03700aa015c9c6807b0bf6044c000807f06b20d7c0289253082a12fc25e8e63062e054471d804b05be4e440f1405180a2000405481e701c216020f3c03700aa01ec2fd800103ce3b8c0ab81631ca6456478441e78152000475f8051038e00dc02a84c10b52015c3e9826f271a41541818f1d0bae3fa432282450415015602880370226000405480550b56079c75f8e9700b20864442826f28e63c520f3c0a900a2000401b811300aa1604921886120c101567868ea7005e16d421681e72579014601b8113000201447888f61005e16bc02a8eab0253176c263405580a2071c39a8737006e0f340948f6f0be6169c2e78f7300023c4401781131ec2015c22e8e0d00aa020418d8867092225647ab80390e261142094c0511e2200dc0898f610b5e0f0c02b87310e66071c33b85d502523aac26085cf1ee61a949578bcf179a218433c8bb882530144788803702263d842d7800100b22214769405180a200dc08983cd000202a410f80570e6a071c4b285cb0c6e19d49f884c10be604a42178dd71bbe36fc6dd85af059104a60e380370b96130408980011e1a10a475f8e9700b2220a028c037043e015c1b18359038e014478884290b9619dc2608ebf052604a474b4051806e044c1e68001043e1cd40e3802f00a23d842e586370cea4fc42608ecf0ba617cc7538f65015f09cc0e14051800200bc03f8037022610542d792b12486218402893bf086501462d780510ffa3aaa028c0370002071c26085cf1ee6256401c8713040a190477a4037800201fc207800100a23c0401780a9043e071c2e280371e5a16d421692bd1006))) (q (ReplayFast.packedGroup 6 0xf2c1e7852d0896027c214848d0f3a483425889eb12424dfc2728a28896310a43b08905073e16dc27289d886af079c484801f03f61a4c10f852d0c7a000c0e18451118623943b088ec803f007c0f3c1fb11e1007e0f38357119214ac00f89fe86af079c2938529003e23920f3c1e7118607ec349890906ae1a344b989d3036624143f387ab0f3e23ec9d789e71baa1cf21abc1e7007e24144f588c302e227341ab839f0a9e1cb40fd8693085219dc3ce87a7241a22740ce875313a6106427b84e3096227621abc8c303f61a4c48488fb275e1e444f341e783f61a4c21481e7007e007c27283570e5a1d8448e89ff144618dc5094357940628a44908a43142e1cac31b403f83f606cc349401b803600fc90b835106c60004132401f83f61a4c214856b0ada242400d8013003e1cc49d79217019600fa0f3c90903f61a4c2a9842903ce0d5c00187590c7a1c3c355473d91aa10a2320c47b022e25a43f641fb921224440fd854110b61d8c283873d0ebe19040da88e50d8221644d085e113911906484891103f6150442d87630a0e1cf41c181b521ca3a1c360878106661902360c4d90d811e062b4884d0f3e262c24288bc8a0f1cf41158331139a1b0426c85071c4606b448288cf10e1141e46188591322141c72480a712b91cf639e81b50f01216e0fd87631222216c0da84c090b707ec3af87631222130442d89ff24be26ba467c4e70d81216e23688cf03f61d7c48887630982216c743893690b706c47438909079a008c00d83cb123a497c08b86c109ce18840a2885b1272103a49bc1fb032a1d7c48483cd0046006c1e586c109ce18840a38937081d24f619986d326d524de49b811712730f2c07c8fd1085e427a49bc1950266216c92f8a22926b049c0c949339b024dfa0fdc909045607ec4aa45e186fe1782497ca1711da269c29f8858925713842834911921208ac228891112a21d7c4aa491183f62422198c33114861d944f543318ec60cc2484ce89115223fe274842891f7230c4ae887f139923c60dd869291ab154c399801b007e2352133c00104cd23562b69216915b0e0c1e048a98b2e1a4a34bc15d2145165e45483b3053222a472a822b11520ecc2ad859d0b2e008c00d814b035613540758696915322a411589c2915308ac2ce85970046006c1d686f505321d5c0a3869710fa252a445c51f10b1221638c87d890fb0cbca0d486f86de515a42dc9b9026623fa3fece2303791e5e3cf8e8e853f0cb43fe422b879a008c00d83cb0c42103c115855b07660c2c07b81aa8457157c14f822b0ed30edc0de46819d1e045c3cb422b8c920a7c340822b071e1da2115c649053e08ac2d287698ed206b443e4769853e150c42d8765142508ae3b4855b0a76192414f822b0d7e1f6443e885b90b60a7c442846d053e200c3b28a229007137c401937e84571924437822b13e64dfc3d5882b110a388c4c981190a3250a2442c76513fd08ae29d84f9079a0f2c28d846d110a15a426c822a910b008c009884b109a483440b87651106388c9fc81270c7a064c04f843891074dfc511486f92122444236886f10fb1d9448e486f89be388c43788fa8c8f0ec4323487986de21de2708569103e3a3a1e8c3b305310a7e1e883a70532008c00d81b1028e214449785970c460a7c19b86a90d1a01b2263c7090d550f461e88905098e3dec38783b30ab60f341e58877035603dc20748778046006c18543d187a20a3c4d647818a3a146c4f3845113990f463c083d090e7200c3f343d1832a0f44438c9d913220654011801b0026051c093811902664282437c11927e921b61a68e9c90b7147428d89fe90b315a440f84849007495c2b447818046006c40187810b6606c40a38851875a0cb437a87fd858643923c0c8030f0219243fe88c30a3e0eb498482990d1a39544ec8973120a211e1cd93e490071e043fe880303f624ca401c4510c920e9c40188e505324a9446a88098c7a0792401c9b3090a1e7490681b111661a344b787e711fd1ff60fd893312561fae1bf87e5874e1e0a3c0c78103f624da3c9c37f0f051e2e19294248f070ccc1e0478188da1da60fd893c8ea304540b444c1898227323a7c09f27551d363f3841901ae11b4908473d8a3e146c464473b800237b2394c65d27f11c561c6865f0e851ba61c6932c88a314cc22846e79e861ae69b3849e8d27251c0fd8a2e8d030a641d983d089af023420743d1879a008c00d83d10b66155c379814509ad19e69bf81331dc119d614e866d846e09fe06b827e8c930f3c1e58535017e112a323c68d052d191632f89ec8c83173c1a983c08c7f0e9c14c46378a9a05cc23d8b6726fd18ae29a80bf032517e61c781928bc30c948a145d58a663bda2e7c6d30b6b0e2417845ab855a0eb475c45a58e6205d429b92168b430e841894585866a0764179419b819a066a2c0d20d033515ee32189608a1b0eb47364507822e5042263c6c113c1130623689d2893301fc20844978f4e144a228c3cf0796507a21ac5090add10ce219846308b241a2219d17f08b641aa214c9350b4a16742c783cd0b420f2c206808d04c10d7e2a884cc86b314bc955412b825646621a3c551099d0cc63af89e685f315442b742c993c21d8c51f42c7870249aa152c33128490a7e2c78013041645241bf81f484a328fc3af8a3884571884205421f8a5a) (q (ReplayFast.packedGroup 6 0x274e0088021039a071c09182ec8fa307340e387d1130d27360ba8731071e487a4e4c5532831270e3b08952937f150c2a7854d1a8518ee939831489fb192c27e926509f21414922834d0c7513f61a48355248a13f431d49b98d824a2a4d9c3a904720a5c0ba838b06ce0acc15a80a9016a030c01249af84024a024d6c42911aa17a420549a7855a011439a800103ce053c17749a18df64a9a4c9cedd0ff5264639585230fb925ce663876519d2331c5938105154e25cc671898ba6fe260e3d589778f3e3a524b9c5530de6513c6638105154e3dec5938299076230fc74a8cdb128f251c3ce455d84824f32082ccdb0aba06dc67481b5198e1d8c3b2897719e233bc5938e23071e0e5c641836b0a3204142368cd112e611cc61f8bed06421f9c14e8d808abb06d466381b719d2157405f8cd10eca33bc0c3818f1dee320c08c8cdb08da42f22aec1b719d206d466387630eca33c467787d927f2171c05f8cd1017a2fb4337829d0c5e30fc2ae941292f711b466d4977836e33a40da8cc7137e1d8c3b28cf11dde33ba4b9c1b719d206d466389bf0eca33bc06f896f8de21a449ee495d864225524a0d429125e16da082c94117da1d8c67889bf0eca33bc7778b270a860e3c3ec86cb27f2171c35f85370e6205d40c9810d020a334406f86f112de338c4ae86770d2219d461f496f89b64dd2082c4230aba19bc31786310eaa1454379810492831d8c67889bf0eca33bc7778b2727f21f642e38653128211cc1ae83b119a230fc20c80d70aba0f62054c2390151258e11c925501530a4490e80a904c925762ab875492b714dc9fc87d911ca4ada2aec5210a76336c20c855d164e15542ad855919d233c4671846d08f6136c2b4884d28822a9c0d789628abb336c2ae8ce90aa2256c671455d99b611b40b984190a4214ec2ae8cf10aae338c23d84db0ad2212c90687ed068616da2aeccdb0abe06543a5855d0aa233a4270855719e21544674846d0a4214ec27c8569109a1e7c4ae875f19dd25764ae8aa7036a258e3b18cc692bb3d0c77b8c8292b7154c0dd8cf1198e1cb431b49598a5e0be24aac39712a33b840ce46b9822e1ae24a5c3890e89252661f8947a41a1f9a4a0c38d137e11cc668894719d244c414c894119c6194c23d84db0e864fe428786bf154e1b9c64149478aa614bc3ac88df24c9250639989bf120a0a641ae86cb19c61d643ab85490aa619dc4388cdb19d21d3461f4939a7721f9a373c52502361b9a49bc1331d0924be41687ac92431d6c3b5840a923b0c046bb425b84b6097c1b34911974e2f3c3b08bcc9213154c34c49058e8a13e42808759243e0d7247fd32f269911be23792c722a523ee5e38ba70eca2f32478c59306520ab42ca85890c9923b641c8f79089923961c691ef22624914329842891bf17c4922862f08a11a5637a869491ab18bc2f98428919f13a4310871c9193188c35448c38a7e2d2a45ec47b0a7a12da3a4c54325b215a216cc2d909664e3a024c04905d20f7c2e687488faf18c404c84208027004c3eb48ad80263792454c0131e1d225e0099240910b004c92440df8026037a441c0131e2d21c60098d6e90b7004c6e447818026369a39ec0131b2d1c060098dd08547004c15146cf802638f2360c0130e010d76009835c8d6f004c35b40ad802602b20a7c013029d089e00982268d27004c9f8464d80262d8a324c01312f5169e0098b608b4b004ca21459d802651222c7c013287115b6009864c8ad7004c36740b1802602c2136c01304d9141e00992ea8983004c96d445180264a6a214c0130b4d00960098024879b155c379875486630cc484c845b23d90cc622c845f211505ee194928080e7045c0bf404580260ea411c82ad064637bc0bd834f008a00940398f5885930d6c1a682ec8457162c2e4844a83f7004c059931080d3046403441c389c213745df401f89c2007a054c0130b9602b201fc00f2625008e07581bc803f1374685401b81d60ebc92a401391fe1a4c0e18013045607ec4e98763142d004e47f8693038608ac0fd833111fe1a4c0e1853f03f6114405481c308a2006c27c88ff0d261464115802300261d8c77b86c11406049c4d3846d0642046449790c3110a434a00dc8ff0d2614fc0e1822b0036145c00f803f08a20b243b186c111da280c08b846d28024822164c1c3007e114447f86930a7e07ec054c4c10a0d00fe47f81fb0d26070c1158330803f23fc34981c3045607ec2d283308037070c00f859d0b1e0b240ba85a50c92485c05480f5003600fa164c1c311fe1a4c11581fb037a05dc90b8731066102a600f80a88387007c16483cd085215b42b5889703850f3645482c98046004c1648429036e15b42b58123079a045c46f43cd879a1cf442d92171c5a1e04718485b879a38cc717878188b2283239ec01f1c82390c90b42c983f60b24349470f875e47e2128c5530ea907ee0fd81bb0d26094492f89c2879f0e841e74597874e22b2258c3791d1d0f3e19290b084a3165c12843cb873e16da1abc33727f50a86310872484cf0e0c7fa421f874e1d5a0fdc621003e1aa20f3c36304cd02a60f380a91e92118c70041e7803e0f3479882a11e4100fe33986a6803f07ec34981b703ce242400f81fb0d26087c330845106ae4a34296863d0006070c01f84290796279c48e8e8f0f3a483427288828797) (ReplayFast.packedGroup 6 0x24361d494470472235c2b98af10ec22bbc3238af291f3225422642638752495447c86870472191ca238291041a23840f380b102f20d9c131838106d2030404f89b311ae15cc37281b30d5624345d58bd114ce2bcc24683970f3a185c90685a7062e04b447e819c921b24545d88a6515e214a44868182922b1d845758a5d091a243630b879d0b4e4834494831691fb2ef42a6853f15e606cc5e548f98752511c11c8291041a23840f380b102f20d9c1c088d70ae623be47d8695122123a634a88fa83cf0ea439a873324aa1cdc11c82910982079c32d922291c30ea41a582b3056a02c44b148d7875208e4148820d0e620e3446b80b102f23d4246bc38d0e620ea411c834f2506258a468c385134d232e86281511f411b6619486d8917b136c45e425b8002096a039c52500e510d62808434918b0d4c7aa48bf800239e22d5c3290b55168e1aa85a28faf00047e94441820a2a9a1a8c4410fad079e1a881e6910719546294783800239ca16ec2dd03120492123c379048d06161bc81848e170cfc7b1464d87521932243c179090d1c061c592748db30ea444146cf8b7e48ca362c3290d9d1b0ea37915a8c8b0e346ec463b865a3dc22d1c3630e01166615a86bc8b2308e46004587870e18aa0e4c1c9251d131e0608e1a86271cc48f04277871a19120e6c76312a5071e9fb86d880430dbc294818080331b14361858680230044272801900221b644e98349004227140e481cd0df60c52010c6d90032274c1a480110ec20a6451d895912a500660e3801104ee1b6419483351386154400c802107a2051410e42778b461b6210ed40b0add071e00886d9066a1bcc49f40118c760c4c2a987830fe606cc10e80110eb21b6c13b8915126e286a008c3490db2154c3f982770a56004401081cd038e048c17a86bf122a286c08b8940843b0c4c2a986d9002200840e3821d06920e143ac84c702461c2a263c5990aa616440088021038e014c2b792ff25de048c26382f30e2235ea10ec6d90aa616642c88011004207340e389d3043a15bc977812305ea1c5c6bd421d93a6004401081cd038e1c6410e48b985ea1c64176470b8e261c2c17948a588f61b9a3e8c327135d09fe33b827e8c770c4c34a89c48b470cd44a643138db216640e480190042168c0e6863b0e0e0ca44e98349062606cc0a3463b8db218ec3e8830b12a51f463b089c48c770724194863b06311e0e47087d10f0614b43b088e90eeb154c3ba4783918a06cc45c88a50e56006401087610f0623a40a285530ade13ec46586372842234245cc8a50e561394468863711951f463b288d68f071d943b088d70d2a23a22fcc29d07750c2e18588bf0392071c38b8d648b3f14cc86c4277872e23f213ac27704ea459a185c8bf00fa0cbc4d4807d117e0cd436c830b037a0cbc3ec89bb0392071c3b285a114690c2e45f83350db2167c2cc85910392168c0e3830b0bf2168451545f98392071c3b18a3b0b43188c6b2430b8392006401081c706163dec111871101ee08c21d2c5370bf101f603e83a507420e9c4e582bb06920ccc3e889c50ebe26ec0dc89d2877b1a7c89543a580fa0ef403e83a50b4223bc4ac89148b4301f42d083a1074625b22d0c5a10f3e01f41d089871e8606d445c45a180fa0e843d587e71361072e295892480fb01f42d0833703961b643988733129a254c3af89428b4301f41a883c0839701f41a8878280fb168447c81cb003207341df807c8b4323e42d081cb0032073403ec07d06cd168645f85a091f323e41df92f10b4123e61e08337065a24b246dc0eb052122fe31391168b430efc0d885a1125918ee0e48019004207340a38ed5029516860e48019004207341d0863b039207342d048b58a4e446a36cc1b7121a06dc0dd81b30b22168c47c86d9004200440908919116a22fc45288e1072e148c36389410ec2234447488db12fb1bcc4674919923226344c388f9133a1a543b089a2923316442d188f90db23d0c3ce920d12fa1b1c4f1891926fe287c4e286fb119e28d24becf430f4e226c29285910b4623e436c897d06ea23e44d489c506421d8439f90cb139618f44b98ea1067125f62928f430f4220b4a14869512fa275437d88cf13b925f619090cb065e24fe4e1894c91f313a447c490d822e046445a49018266255247cc1b711f2004401081211202243449f84dd06ea3a3c3ce920d0a5e15bc1ac8551144a26d450289270fce03344be83a9288d24fe29781bb05f2046c0ca80190042051c851813313aa26d419090c5065e24fa486c90111f206ec45f83210a5e0464486856f0a7615444aa813311a1243626e82f911a1240648081b3114924060108011024223e40d98901022a14bc17c890d09ba431447e832f11dd24060d98321037624024acc623222d24a60968f3291f324a44ac831f039207344c386fb062a084c47c892912b206dc18f8349072627643ce920d130e072434a9381134604b479d495992520c7c0e48019004226540d988f912b227341c98147126e4fcc4c34959916a24a418f88f912b227643ce920d130e1a541e589a293b322d439881cb039a27641b38e95131a0e844c349d98a5e10d24acc34906d20e0c4c6839712b21e5e3cb87aa92b315240e481cd033a382c4c3492992b227644c3832f125127664ca852f003200842b7855511f2051c26e813321f5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x218438d8601123f247c1fb83fb07f23eca48fc91f1f52100c7d5491f880a101c8f5471b878615f42bb83c50c021c6c8e58fa30802476238dc3c3078a247c8d9871b2399247e1ff83fd1f4916d619485b4920f272c483890b835a240a483c3b7036a271245dc76313c920fe41d883f11d606e446c85190a7a20ec45383c307920f147bd86db1afa20dc3bb882b109e12742b48119116e22ec47183891dda231c23688cc917706e446c87650362230241fc83f117606b40dc89130eca06d448148bb9482246c0dc8a310a320f0c1e483c51ef61b6c6be8837105612740868119133e28dc1518e1f129d20fe41f88bb035a247a45dc5190a7a0f0c1e487d91de61afc24d882b109a15a4485846d122e1ca4483483f837228cc7798912907706e41e483c702e622ec2a48133132a20ec3bb87b3033a0d0c41f851913b323640da89da93ab206c23542c3825a0b0a4e9c3c9078e1cb42a387ec85f30e6c17c49cd8ff614ac9e349cb82e205cc4e2c8c1135b06c445349a387920f144d1497d8d4e1b2c2d348f7872a0e5c47b490f8a9e1fb2479cfdf093922ee2a48995253e4dfa233c36f0642486c49242f981ae119a0dcc1b3117606e448b81b9036e229c29282f907860f2474a89b1022e1e8426e882d121e25f425148bb837222ec0d9890a917706cc45d81b9123e26b448d48bb83720f241e381b3122e247c9d7872d0a9623cc0db88a702e2269c45d890693871afc37349bb8d7e126a4dcc52f0add26c61e183c903e7149408b81f31d2926be1568212935b1d8417c49a392b620dc25b42f983760be24ced2c10e7d0be60dc81b3120506e617c89a3037213a41ac899c85f306e4274835905f1119e1e283c70a9a119c0cf42f9872e268c0dc852f09d226b42db82f9144d26b64d181b7130623aa4d1c4e9037214bc2b785510a9e0e7c0db89a30a4a26bc46949a78c42197435549a389d206dc0dd81b90e5a05cc1e483c70a9e13dc3d987ed0f3a0e7c297856f0aa216dc4eb8e9511a522ee29493c710fd06e64d884e91176268c395817307920f1c0dc89a711a6148c3c8879d0fda153450349a78a9205cc1e483c709ba26444d641b98e5614c40dc856f0a76154c51389e90a4604cc1cb89b4934722ec4d8872b02e60f241e3854f134604cc29187ed0f3a1e440db88d29347153c1cf89b10e56148c4da48bb89d215442b785310a2e13ec2a889b10e5613a40b983c9078e269c4d187ed09ee1e743d988bb0df613440968f330f2223aa45dc7911175269e2a889b10e5613a41e183c90c7e0a64379839309a204b44da854d13a2233474a81170f4220b425189a7141526d60b983c9078e13dc3d9819c936313a40b983c9136228842a8856f0a5a14c44fe88e3022e06ec4f280210f4e28442a685130e5a271c2d98a409367153c3a949b1837627940db937f1306238a4d7c5b70f5a1ddc26e8994935b20dc4ca49a98db6269e35f88ce92fb1afc4be49a38a9a153c50a499d837627a2167c2cf107d26561e483c5026612da275c37f25c1128625084eb094926361c486d31c51061e0c3924f024d261e27282f88b6b0ab42da496d8472169c7038e8292c70e047fa495b878e0f243ee49598752505a4a9c3a90656505a4a6c6612471250e32f86a6926303046fb490d81d60a52008c011121903b600880ec91af004446b492d802226e246ac01111a923c600889ac91bf004446f48e580222392456c01112b522a600888f0808b004402241fb802207ea009c011002509860088260912f00444564885802222a2438c011112d216e008888481bf004406f46d980221b62424c01110e11b16008885a8547004415146c180221b1235bc0110d810d76008835c8d27004435b464d80221a4a324c0110c99169e00886488b4b00442d3459d802216922c7c0110b3915b6008858e8ad700442b64451802215aa058c011016109b6008826c88530044424430b802211420f8c011085100960088024839b096c0f8406380c64dba0e4c67f0cd9071e2a8925280230c2c008407d8c8600e2008c01100fa24c2008c011038e073449683ad0391004600889cd036e07341d6892c8023253403e893100221d940db8942802301f4498894d00221d944a141c7838e00420e4c5b30dea39540e441cd839a250a12bc0a704ae21fa49fc55109ca1a0a494c4e90d0524661d7831283bb07744f64915a71a4db2486c38301bd03be354862f0d5503b607780ed004a22a490a48fd8c4623be1198041045d23a6186830706cd238603d88be8893174422441f983f21ed2468c6ef056a0c5a2e0c527083213da1a7c38f26c9098e2e085bf0e81094e007800b0295079e1d4944704720a4410681e711c2235c2b98263069e0d9c1c08253036623f437242538752511c11c8291041a23840f38263069e0d9c1c089b324aa234446b857311de2bac5bf8a5d11d22ea45d5839f0a9e14ac08a93e527d2094c5d148ef8752511c11c8291041a23840f382631366495446888d70ae624341cb88ef1716299447e8bd10a9e03ec08a832100fe05940968133062e1bec5e148fd8752511c11c8291041a23840f38263069e0d9c1c088d70ae623a632388e891df0e5c1d4944704720a4410688e103ce098c1a78367070226cc92a88d111ae15cc3b088ef0c8e23f45c68a670a5603ec03f811506424f940b282531789) (ReplayFast.packedGroup 6 0x15c28f83c707921cac0b8853d0fda15de3ce87908237015c2bb89ab138e270431f84bb136e262426d811a8aef0f141e386f50fe63954984853b0cee15dc40a8a37142211c44c287e701ae21c240ac6f5029a16cc02b80070792263438d8a1d13be266c7f986bf09b61b9a38dc6f50fe6140c376814d26121a24342856d1efa07c2376c2b528b115de481925f123512ee3988ef70a1e0e2436984fb09f2195c325890506ba0d4c35e87550d1215b208dc057000e3d0c08d87a1105a149a251c6f70dda07c221dc057000e13844d841b9847e221202bc057037215dc4ed84bb14661cb4003817107860f241e38761146228b438d89f50a521fb43ce88151052128c4cc850f1c9218f44b380a70875128e0038529037222344b387150d7e128a446d1fd000d1c6e0dc84bb146615dc4ed8a2d0ec228c402b872d000e05c41e483c70a66197477b87410a4a266435f87ed0e3515de0dc84bb14661cb4003817107920f1c504854b111a27d4294857709ee1e743d981b112261f9c492897f137a2664453c3251e0d22360dc84bb146628242a5872d000e05c41e483c7114e043408a899906fe2234518852b0aee13dc0d8879d0f66244c24689270fce027c0668a2d12fe26f44a68e35064a0ab478f80fa911b06e444648a7837212ec5198a090a961cb441d8a31111b4f8c516483b800e05c41e483c71399015e0dc84bb00ae28ca2bbc1b9097628cc45885768e3720a425144bb837220ec50c84dd037226f40dc84bb14621c6c4ed8383000e0f244c68e291386266238dc1b9111a244c1cb883b1432152425d8a31000e26f44c6899914123d0c3ce920d0e360672446c1b91caa26f241ec0af270920ee0dc85b313791b8634284fc897706e450486e10766156c3ac92650db61bcc33b84bb14311b860dc8913141206e437089db072e001c295872b02e20f241e3854d0fba26d43d5871b8fce25fc09681b9137a1bd443e89448dc3001c29587390e5605c40dc83c9078e18fc50c86e1122615243f687dd0f3a1eac504848d0fce027c4de897f0fe61bd41969309029a0b1c238850512ce21fc4fa844b25f2113a370c1b90c7e286426a8f7b0cee1b6c50484bb800e14ac395817107920f141e38545107a12ec3bc812d1bd611aa25dc0070a561cac0b883c9078a0f1c25d44a3800e0f0c1e4811b094515de0d88912800f06e42bb80070dc2137450c46e18aee06e441d8a310dc228cc3b089d88dc306e42bb883b1462148c395871b0dc2244a41dc1b90aee236400384d90a6e0e3c41d84dd143218ac77b80df0c221bdc1f8840b111a134a41dc1b90aee1c6c489817311b20f0c1e483c5078e27d441d8049116e28642a488bb14661f649fc88a70d961b443f68eff11aa4c244de48bb837215dc38d8913107627d446c88b1114d22de41d8577037227d438d891311b24fe445388b114660be441f8a2c916305cc1e483c70e5a243a453d3f90c7a1f6435f83c307920f1c40a88290876128c04f810d07491c6e0dc85770e3522261c580bd032521c6934846a905f15642ce81aa8b0718843928871254915de2708006886f4fe41f882f9871e0f3406f858f0c5e22b2167c62f11e1001e00382cf0ebe0be40da8007059e22ec00382cf0ec610da293c3c30792146424e4437886e043400382cf0a821cb417c834f02e6242a21bc527086e277a293c2f9000e0b3c2a0872d0786388c39480490ec6263c08c8e27069d10de1678763000d0b3e00382f9037206d44ed81ad1226153c0b9872d07860f241e3876114621f6451686bf0e5220ec16740578a962822003c2f90aee06e400380570a4e160c21b8a190c7e276a21bc4370a3a1cac1e483c5078e155c379863f13be50641e68f7b13a225c433b89030a7e035c0b9905908d5160e510863f13c9149e2938a21146e1bcc2ab81b914620f141e39419079a3dec508898511ee19dc48d853f01ae11ac934819e8a4f06e43958765143206b448985830a4e1b8651681730aae06e41e283c728320f34504897f0cee153406b895b103a11aa2c1c1b9035a244c2ab8a2d28320a641e68a0912fe0d241aa867725ae19d44b3457d878a0f1c29f846480af15dc0dc8a3305f2001c52081b50eca27a2003c05727f2001c500865d1479001e1c78057000e27c470a8a1c800f1f649fc85371dee1cc40ba80070aae012417481a5074a120c93f4437836a275a02bc38f0a6e108c21b93f90fb2015c51e8a1d000f1b2c2e385830786001c2be83c50de60f3446a814f23a245b43708889279e3e6221bc42303720f0c1e483c727f21f642c7863d009220ec35f849b105e206421b88a7143220fc51948a788da281c2739432907f1a241e642f98aee06e446c88d3119a20fc46087650ec6238c47588dd0aae5064379829911623dec1a488a71c2a231c23682f8907f15dc469883f0c7e23aa41fc1b911b21d7c47188dd27c6231c28c872d107e05cc4d6483f919a06e446c846d0a7e0f0c1e483c7107a0d3c40c8119086e22dc31e850e8a4f06e428e852713e920ee0dc85190a4227d2071c0e701c600921a7c3c307920f1c28c88f280930e3c29b8049074a013405183df0b920d3a2bbc577037220ec489871b835a23622bbc83f0aee20ec3b189068aef14642a3872d0b060f0c1e4857d0aee0f144e989a31052127424d811902a605443af86c925da)) (q (ReplayFast.packedGroup 6 0x1d8c5118a2714530e545668c0f053a095c233863d0a1e32a2513c51b072a14fc51384e114fa15a41b6829d10aa1df41dd8321155626b454d4a278a7e146c43c4a258a7e146c50f4a238ec62884277853f0ac22b346a387151c921afc3738ca89443146c50b8a1f90f22b7a50cc569103e3a52495ca19189d023e0d6808f1256341c1e8875f1a1124ae047892b189e0f4450cc75f18a124ae047892b07a22762495c4e1259a0f4429f8569109a1e7c425881b113a10642ac89c5073a19fc3a984650ebe1b6c1f08ab7288211e450c408f835a023c5568cf50a3e14fc49584e10ad221644268c890f3e39242588bf2925733ec047c51b011e311c540853f189a13844958859014e286e6138e4917a9023e1e8851b011e286c5578ab909c214fc33f85691096206c50380cd057e2a7250dc3d10a36285c50d8d0917ea15044e14a1b87a215642708a1a943b2584140c6210501286e20c853f0a3615a4425884d113a206c3cf887f17fe0e7433f94410ea6119423c86db07c2286627384cc811f2ad428d8d050a7e023c5fd89c3814e24aa047c4e107a2286429f851b0ad221644258c911b823bdc4e184fb011d286633f8d1a811f206c20c853f0ab211941f084e7011d26163b68984942f197c9524a159b821b540f8404b83ea012c02383a486ef4b7c1bb930e94274a5c7814a038d561a9c3068f4d14061a72508c4e7078d28363e993270602134a505c04307bd17f61f886110bf92826273840a8bfb1bdc2fe4a078a7e4d5a1f7c5e707dd28162f989e2940708f46ee493589a6133498a89348e0b083c3824a0180e2496a4ffc157220927f627c934093f70d6c085850693f32e6c3af8b9c8e0b1c1418c49f5a36208ca37fc6ff03e1133e3c284ce93e70ff41ff9360846308c4a2f925c93e327b439349ef9a8a1d7c6a349ed8816104c4f5c043270527a60bc923c93cf07646e6921893cb2bcc3af8af093c71aa4077869c82a3434c7d681512209046e096811a93c3128c39249df84d6172c1324655a26e19524eec20d02864e024edc51d0a36316a1bbc37706ea2ada4ecccfd0ebe33fa4ebcc950ebe324a4e9c83f0dc207c21ecc41901ae0f624e8c9d10ec61d946ae49d19a361d7c68c49c595721e4468e45cf8da627142e749cd8816272e0218412938f1aa4353860d0c99271679b92ac9387246c28749c187322caa16cc5e305b1246611c8918937b0dc41b78ae0933f05e477240b7933e02dc01249b7882610342e183de857326dc15c931e936f16542cd931e936b4cdc20849b18eca34c24d7c543167526b619489ae8ccf13ec7f346558cce19540f8499f933e00924d5c71d05c61c9216bc00105ad24d627d848312692696308861b03e1268e1908c8685730ae46fa499f8a0e4aa24cdc4810d79266600e84832309030e0068127074902d605a80c2932f197c90e499596721d7c59b43eb8d1a0faa4c7cb5d13131d7c5ad498590160fb2189c7150dd21c34a054113822623dc2d38292843f1adc2384017802e002c093418786ba1a2410f410382ea08e40c381030625260600e8103250d25fe2d386a692e319dc336496d82960a424b5c38d0cbe1c5489886cb12d913f634684fd283213e423886f10dd6256c2b68f7c92cf44c41ae495b86ba4f72061c0c30049253e89888e523de212437893dc929b388c093494582123b4248dc6650ca607c248bcd0d0ec6354a3e2c7c50d1a0ec43118bd30eae1bac32649138fce3402487c3dd0899241e2a1890692171dbc42049078a7e2d12481c6230e3d23de39a9282800f1dcc00340198ec2305a003c00700311dce00387728013001c0044841800e21023b7c0070edd1db6003876c826b001c09a48f184762212475c7611aa510ee355863d0d2610ea471c4e91d6123761c090e491b3148c363923491a7045c9f448cd8a5a1dd2463c40b0bee35ea460c321170922ee3b28d0c916f1d7c56a48b18a3e2b4a446c75f0eca344241dcd0f0ec6355240ed379090920562a68d368afb487413280a9056a096a293c75f1aa1126e31e825688773d7c39f43cf8a8211b420c87e701ae19fc908414b820e01dc0a543c98be24e1428743c78542188435590e30d5217c432643c587ba50d2115c5f704550d3e46a84cc82371bec1e740578c321aaa003c00700ae147c0b883c9078e046c39685410fda20a427083c482370d3c08d8007148210ec41987a70f2110ee08d834f14821cac003843b022e20ea21dc057000e15841e2434f869e1e84416805709c210ea1a7c11b000e3d0c1a789a50a1e3bdc2998a0110fe25ac32f8a3c8877001c02b83c5822e149a1a7c0570e5a1504003805702e20f1408b834e878b138402b43c3829e0c62115d253252601d4111411b8876001c02b851f02e20f241e3811b0e561ce41be88150dea1fcc72a85b326120534282853b0cee1fb427b895b0f3a1ecc40e88370306027c1e283c313be245c50587e70afa11b44c089f9058e37dc115922a87871fcc29d85030dea4c242d983ad08e21a2434283c2878b015c19689d71206137c4ca43c3800e015c28f83c707921cac0b887ed0f3a256c41b882910e20f0c0f886cd078a3d0c4cb43c38d7e001c02b851f07860f2430b872509b2126a1e2c3c9078a234489d812d1bce12dc31184d90e4921c638f86170b3207c240ac43b023626ac31f89b7000e) (q (ReplayFast.packedGroup 6 0x22a601681b511521d2c167c4e7059d22a6454802d0ebe270446e8b2911ba0f3c66e49cb866628424e0c9c114aa2d2450e8b0093830e743968173079e3034565823710fe0de43ce920d0fd23ccc1538cdd025a0e8437d832d062d265e4928bde92d71bec4b542c3865a439437d82c292ef06c45a1496b865a0a82493c621254a07bc4f1491d985e1214544491b9626121452648ad90fe295213ac65b1b0909ce456827520de09cc83446398c721082485c5f51bcd141e1c186d30a1e39243c9833306a63b32135c44110fe2fb20f4c0b1123609ac134823d0a0e07a40f844cf955621fc5f844cd899e1332307c60f0d512386581887f14ad230e57f887f14a50b3e31092a51166195c91682cf11aa272c1ef46398c720d9a456d1a522fe09c484848a9836200b22e0c72b0b8107362e581cc8423283410842e588da281a16bc2e505ad061e2c9818689d70e84275480393a24a723e8c39713811d561c689968ddb39244b545638dde1bb2252c85311c111a6110891c886f0ea43e843f3875222a21f8c4df27e90f662c788ac808b0e1402243138a92200a118c29d08cd023e1ca8397161100b61f9802d011e1d8c3b28d31046234d2047c3f3005a1d8c04784371a45023e0168763011e159c2b183f309ce11a431083d9062608c462e8c9f0fce0c841b581190f5625543cf8cd5025a3a3c9d38ac307e2163a189c3f3062608c45a144698ec634cc2d98cd087e700b4047846d08d21d8c3b28d451a9208c631084e70aae1bcc3aa871d0e4a16cc41f8685142a0ce44f6808d07e648dc99b823088d3146c047846d062600b427385630ace1d8c21b8b4b18ca351c31083d919520c8408c895519be04b437d93a70cce0fc4374858f145110de27386f30b6611a466d4313862610dc01687630eca0f4469a4313886e1564016808f035a0f4427384a50aca159c3b18c5d158634cc310811707b248240928c9f0f420c842338799218a05a414e812d0626301a252c3950732317221bc437011e11b401684998ec61d941e88d48886f0f4428d808f08da00b40d6876318ca351c50b8a28805b00b4047843713b216cc65f443788da274c27842d1822a4fa20e9c46d09e101263b98812805b00b40e993df09ce18842c7804928610aa643f8bf4805b0aa421b8cff0a8231141ce81d319ea06b433f8aad0a3e139c31083d909c2045c644812521ae12141ba879d0f4222743f1882d0ea61b6c2eb87250e3a0c7c35f868105a212942d8802d1fe111461c484510e8910de04782a903a611b428d8d090e5a15040d68aaf02e2139c31084e1022e0f6464584850f3a1e8441689690fda11e4a258cc087b31b4c6e0850f0e3a1bdc2b642a9811e16cc4e9846d197d074e047816d99f604c62368d04811f04c40e987630eca023c63c85b31881023e0e987630262023c21b8b0d18ba31dc2a1851b09c215a4426884f0f3e1e6474a8a8b0b1e388c024860d18660c8408c816d09ce0fc424c41d38262023c6228b050552313c3af81d318a10aa62a1851b03a631441cf8c4d09c21d242b4812d109a30d43cf8a1b1502163c27383f1274d074e2d98c348263023c15487630eca04c40e98d3516be35244e887e701ae1ebc3bc8a0707ab19dc45941d382621d942ab85b303a61bcc66983d919b9074e2d98b2882631d8c27083d5118604c428c85430ad2212c4268855241a1e7c3be87e7072a3a545668e231c3232a44858c0e826334cc28d8543072a287c27085370fb21d242b48ef70d7e04c4426884f10aa32ec3f0882b0f321df4190836b02320eec25082d102da0a740e948c396862d7428d84e1124e230c2b44927872a213442a879f0efa3a5452b8e231c322c74581890b86420dac2fc43d58b660f54485883f0b1e146427085430ad2212c426920d0f3e1f9c74a8aa0921716cc28c84e10a8615a44268977088111a6310871d0da228ba1eac55f146616cc59342a9811e0aa41ea942f132a13c44ec87e701ae10643d7877908d219dc45989d08fe3332c33dc75f199113c6684875f1a0d0f5615492cd011e0f542a18a3d13a50f562d98b1e8553242c2a182a90a3213842b4884b241a1f9c67a42a9921628dc51f8a350a6e1f649fc8ef70d7e18f41e7851b0e5a0e6c2a181731a0a273c645858f1c32046427085d317ea1d242b4823706e604c4097884b109a21543f8920d10560aa449384a5093e033c1ea84f10cf618b242cc51b155e341427089c310b22fd47248c8a947f33fc684851b0a8628f63f3920d109628ee2708568947321fc5ff4a37921616cc65f86f30aae0f644e9c5b31981242e0478b2d0a3610dca178b3509c215a4426884f0f3e1e644858b1114620464024858f09ce18841f886f709a610440968ea8886f023c2ab85b30de60a641a493df0fb24fe421b8e230da21b2c17c89d3015e02f449ac4e7126928d604793de943721fc7a18a1a921739247118af887ab0f5c1ea890a946720fc2c781bc9463292c4928b10945f1b2c4e94a2d8a7e150c59749c38a36270a513c87f124a2f7250cd3991539023e04787650ec6289c1e88d351a92146c29f87630eca138450c81ad15c128ae65e89ad19e5289e04783d10ec6289c62e8c650a3614fc2708569109a1e7c74a81ad1515289e047876307a2289c691853f0a3213842b4884d0f3e3a540d68ac2944f023c1e881ad0a36) (ReplayFast.packedGroup 6 0x2c41c69225015128760d88248897f132c25f871c8b9f173c5ff87651845173e3b1875f17f90b2e124802d01d606b40d882bf07d60b2c2e78a1d0a7e337a50ec3eb13862aaa2e7c7630b9e2a7242cc6570b4e22ca2e7c3eb0b9e15043b18a1d10b1173e3af87631486287468342cb875e03ac75e813f027206b40d882bf07d6146c2e78af71446303c29f82ca94471d941f58239144602c47818d4915c24864270853f111632f257bc3eb1995173e1d780eb1d7a04fc09c81ad03620afc28d87630a821d7c57b8a6f17fa1384445856917ba21344278dc10a1e1e7c3cc86570b4e173a57bc75f0ec6291466441df83be08d257ac53f0a8234220f4c5f51d7a04e409f81e88b9f06c45138389035a0ebc0758ebd0e1e0d6c2e741e9871a48940f445cf825a289c08b85cf063e05a252fc08d01f52916058875489031204a2c4a2f98421d8c5fd48c594861d94570448b8d163c6a0cdc20128360c54096819b11890b0e1d492e0849300b4a1182c30a3609242458a4d0a8629143b184e1145e15a2245c24914be0b0c016848b005a150c57a87630eca277c28d84e114692bd601689df0a86146c27082d983a615a2124ca5f058600b4425884d241a0b6452682490ec6481c082812d13431bec358c87d179d0926082855f10064fe43ec86cb0da21afc1c785371dee1cc40ba802d0752040c057873d0d620a9c31e82488d630c8c5d5424982e6205c3f0872d073e32445fd8d0506e6046421c82490fb50b6652f82c3005a0b64245c9df13290b6642a877d109a205c3f0884b241a00b42af854305b20e5c3b18765033e03342458cf30dda388c3ec93f917e2321c4d186bf0c7a0db408c83bb19be50b421c448b93be268437242d9805a0b64665875f13be332216cc9df09e211b44ef838b109648342a1817310362274426851b0832122c396839f1e661f74459867708ca1d4c35882d8891710642a181731126205c28d8d1d17fe1cac321885d0fba122c9dd49df8b1e183e345860e87170ea40ba838b047202f490e89df11ee19342d38dfe95e7039407480248afb0ea40ba838b047202f42be925486470cbc100947a82070e3c39883a902ea02f4191810307492a9e05e875494bf0b0c9ef4a4d966a1d8c5ae4995932a1d8c3b28b5e948b146c27081310ad1290e55b875f157128e61948e7c808b0ca4022487994722ae2167c87f1d2a2ffa165cbff10f229f2161c1b5005a0e8c165863f0f260b3c1618a5316ba15042708b19111628ee2368b4685870b0c56e8a1ba4be1102161c3a30f260b0c92f8c830a8613844bd888a85870e8c31f8d5d0f2632e4242879d241a3ccc1618cee859f00b41d182cb059e286c52a82671489286e167802d074618fc1658a1b24be099c5798541005a1bb457b89c308da2c8a50dcb29074618fc37d832d21ca0d2c18a820113c90b3e016863f05960b3c50d8ae124be2aaa50dc63f14761bb492f8a1a947718fc4e98cf2859f00b41d182cb059e28ec92f826714b528ee4e98aa8859f00b41d187930a360b3c376925f04ce258c28d8a3b08da2e4a51dc5431475258e426879f124a21fc5ed42cf805a0e8c3c982cb0a36290c1678bef143a3372167c51b059600b41d187930a86290c5268963059e2eea526c84d0f3e24946424a4391ba1bec19690e506960c5c0968f330f561e7c520c92510fe2f9251fc84d0f3e09aa51ec543146f222c6414a35931215a2519c92510fe2bd2493c5e1197922a646b80f50ea90b2e01683a30c7e22a43af879319762b7c678832d058e0b2c61048a9805a1d7c31f88a913a62aaa454c75f0c7e22a44938b031397190c4b08b4a924f1d7c4e588a9840a18fc28d892714521e7c42688a917e2190c4b08cde9153150c102863f0a3628cc23688a90ad128ce60782cb195128a6492887f17cd249e2a182050c7e146c46e824519be0b3e2368a3a848b21343cf8925190d00b6016863f048a00b449382cf24be30fa167c2cf124f0914493896b98ee1d7c63a4927848a00b44b5892711ba310a4b5c02d048a249c3af88dd188124e649c8d20848b146412248a989b225aa122c02d0c7e28a412288a9005a497c6784a2f88da351a514c02d0c7e0b3c1224a1b8a862fc44e189cf88da337a4bbc42f0ad1091612288a9005a18fc69a81b5158625dc1cd8543139e3352508c7ab0f3e1e424e7c3a10df60cb487285e10696273c64f4245915200b431f8245142206c45ae4a11805a18fc12288a9142235741cd8173184208dc0da8adf143632ec2f08cf094370dec321872b10fe029c3ce87a31cee1fa43e591fe942318fc503c38121ca33c2122c245005a18fc4548927139723740d8863f1655091601688a90c7e272c122892693a7139c4b549cb8c7e272c45986770e9a35224e5c39b0a8618fc4e989271396281a506c3d50e99281e31f81b5190e2aac492879d241a1f9c66f49d38c7e0e8446e86fb065a43942f081b506962f9c53e89cf862e045409693e8938311b4445474d8a861d324c4c46d1a9122a6454875f005a26244dacd3124be33424c4c74b059e00b40d888a90ebe2d040168d211d8a1b6c9018bb0853f04b466983a10df60a7a454c8a90ebe00b44e083371312497c2738627011a08cc11a841f1369270601689c1115206c492f8aef079e336a4e0c8a9005a1d7c4c4c9c1036226224e0c3cf1a89)))) (q (q (ReplayFast.packedGroup 6 0xf8a232c2d9005a011400381b1030650dc2328a9d08722972232c4df0a36289c3cf884d0ad211b466084df0a36289c3cf884d0ad21e84416879d08720f8c3968baa8873188c19786a90d5603bc32b85a50e3e1b2c0a78f6685b300b4022800703622ac45fb887f0f3e2134a1b84990a36157c00f8568830750dc28d85cf14860ae4053837909be060c3cf884d05b10f8e0b88640800f011400393de858b0e24369850f06520ab432b864b1d9a169448140d18b4a1c7a003c02d2726001c068925f01aa2c4c67340d1805a497c06a80d1058a292426f872d0a3605c451989630f421e9c2b4882d08f6045c1f142c589be146c0b98133073e0f2c3a487ab0f661e7c41582c510fe2a34396847b02320f8e4b484f6858b29b40f5c3cb13ba1eaa06ad25f040a1b4c199893d0a0e4cdc311872713e6135a068d25f150a138428d856908da497c66b4007805a07ac9c9851b0a02001c1bf820506661e4c2f08353072603445818b5f14ae2c3432180a7046e39dc35f86b881a3137c28d8133160a1d243d5846d0f3e224c607887f15c2217431092a50d7e03bc76686cf0ce5001e0038b0316be272c52b400789be146c4e784df0a3643941d08369069a001c2368c0f159a04cc514879d0f4648343e585b7068232a46a480a5814e190c73b8259022a0b144c94007826605cc26f851b0ad21d24425884d06820d0c1cd920d10361e7c40b889311e224ec51480cd15c22a6c53e88e7159a0a5c321885d0832034406a867708721fb43168465014a11fc1f180068a03355460b8ad50c8628e20f5c75f272614040f585e116711ae61bc837f26d60bc40e7810d02fe1e8c3e5825883d7146c3af86ed0d72188495280ef03d51bb6587879d14822aa235cc4df0a361d7c35c856908da0cb45a4839f07961ec445186211d8222ca35cc84b109a48343cf83cb115a2c02280cc1516a22b4c43f839f0f3a483444e8f33025a339419690e507420d2c18b86db07aa1d4a022ca17008a06b4280465f8d8e48fa280c65f005a01140d882b9286e290c2808c950a361ae426f81d3148634742af8569109a1e7c3fd810d0b0a1b9235cca4309be1afc4e2847b0d71197e016804503620ae4a1b81ad1486137c28d82d913ba213222bc38502ee0eac19482ad27d63cdc1778df51be60b5c2d284568a03137c0e9888a857322346874045942e0112007c8dd0e2a1b2c3768e490dd2140427c838d0cbe1cc44a18ea10d5638e489e8a030bd20d5400782b8808b00b428d8045124e2be426f81b5132a34740998b3b873e074c3a44af9836a343a493c045005a157c57c81bd005a4e4c46e8b3909be146c5af8ae11a9204cc23689269673137c28d8b0f10962c562b4846d19b92c3e90683cb16512be668788dd19c90116016875f008a2be40da899509e204cc26f851b08da1d241cd8c510716332a57cc1b51a2101163af939315f2137c3af8b0f162a290c278846d111632540228cca962b23741028b1389be146c4e7c9cf048b15a41228aaa961f137c3af851b161e265462884f102660e6c2368748961f137c28d88dd161e273c2b44b0f91ba212c426920d0f3e2c143c88a56960b4cec2db4af99a22237467349278e92222c1cf892719e52bde370821f0cae4912050c0a114a52b1634481f095470a8c32dc65b00ad2a4e1db93de8f8b1a343e293091c052a2e2368d3890e3045c08c8a9286af1fcc196863b0dea4c2442885030bea11c4342803f1bce21c4a13808d06ad2a1628d896315450b26425884d241a1e7c164490588da2b22329c3850e661b4c28791310ca62412527ca49124a2c3a522ccb9090a2b72164c2c90fce12ba050c17108f63a3c039811701410b265628925194108ee1b6836b17cd081e05e832703b24864164823b112e020c10393ee9473258469e4a2588da34f2478cc33090a2a2a22bc8f108ad06e65ba83290c66499c6e640ed865e080447e80ed0ae606e47b645b58da616d2511c6db086d028624e833d0141287608c83f093bb20ac3cf84df0a3611ec08b8073288210ae215849c936b137c83246c19856222c542436586ca1192257ca4f124a2c5224cc46d1a010f3e62483cf1a010d9625787ec853f158c2b642499b12169a022c6c106ca0112016c249005a1264a11829f0ec61d9469a89df1a650a7e14f8249005a508c4ec849913be33ea4d7c53f135d265e1908c7c823f1bec1d48175070e0ca41f982ad1b8228e44ee8f1303e204ec36c8ed9023e0094177823f05ad1266124802d284612643b18ac31d2a1e749068997168603ac15f8cd4932f481c66a812d0df621f45d94499805a092414f849901d60afc65f481d924a322224cd3df053f0a7c124863f1a66092414f875f13690a7e0da802d07d6092414f89d319a90a7e0d8802d040a092424c875f053e00b41d1826704922e4224cc02d040a092492f875f053f2b045a0829f193a207479942cb932e29c2124c2cb143a09240169423026311b409887631a8d09260168a1d059611b412483af01d63af409c813f0932291415f8a23025a06b41f58567144a1d8c66f4a25955e1884952860f09ce0de42b69457063e438a511c3eb17ea1d8c607449987d61264278454187a2200a165c249005a0ebc0758ebd027e04e40d68a1d0596157ca118803144628bc2a08d1b144a351a2a0c7630a82270c55a4a23a4aa) (q (ReplayFast.packedGroup 6 0x2820f5c1eb0b2e146c19288dd12f50c9609984df0a860c7c2b487491096213419d839b241a1e7c49d80cd064a515c2204325864a235c48e41eb874e2b44270865311ba2a2c51e407d800e011403e93de82d722ec687407d83d6162c016816b09be14f428d807d014b230c3cf884d147615a203ec16b074e01f43c980a485534c24286890b0b550296236813309be146c48282a91a8a302c65283790f464f943e5834101490f3e33b82d880fb137c28d853d0ad20e9c51f86f5261219dc3c984df0a3614f42b4884d0f3e04cc52283cf159229e416c807c879f146c2b4884d0f3e222c43f8be283d700b40b588dd164e137c28d813312f607aa154c46d0a3624144928ca483d71d241cd8c3f0882081451e416b969e0aa40f58a8b02d507ae6a88ad10f86304a0b5c5430a361e7c3d3884d1136338c2b486f5065a136439086bf1aa221746094045800e01140b581b51a3505ae016800702d601140f587d90d7e14dc28d81b5149a0f2c77b87ab19220d5e415923e868704644a04245943a2c620f5c1b5122d0116016800702d613849c9851b03d60d5c022824516ba2b7c610887f0f3a1e84906882d0b6e0d0c1f142458a361cb41228a5308fe230a122c17307961eac415872d0a36277423d87dd12d2110408681190b6a2a5a022c51b048a15a4426879f10f223841c181330089091628d824502660e7c3a44357a7260af66098ad11516270a0f5c00703d6293446e8b2683d700b400382bd06ae346c0f58ab486af00b415e8a0711ba07ac22042bd922e0aa646e8ce2848b146c52989dd26e505ae2af8803036a00b400a939302d5073e56f875f15b905ae4c7813309be146c0b589ef08da15a43a4884d073e1e7c56f887f184105ae4c7813309be157c401851b070227bc23680458e920e4c87287930e920e7c12240158a4e354a003c045000e005477981b11ef61354342851b005a395425d896709c205ac29e8cc108da15a4426879f143105ae680853f06ad005602281ad000e011426a8685005a39547bd822b0362098c00a8421025a0d7430b867d10d61b6c2ad81770e66146c2af8aa302d614f426f82bd079e15a42368c47155e341c5fa82a9014e0de432182370f461f2c12c8ba1039e0cd411743cf909620d425c847906cb14e428a42a985522aba131cf7b09aa1a141ae861704c50af672a84d50d0a19f47bd83b302ee1ccc016839106ca005415e928686cb3dec26a868506ba185c016822b04c7088c07b895f0d5505ae5588d0117ee15ec6874045800e098c25d8007093200b4003804504c60d941478149036a119426f853d0a3605ac59b8b2f0e561064236856910963964a0e416b89be06d4283411182d205ac015811100b601249724365893206d42af801f0849098e0168007008a06d41318501079e12641b243cf836a119426f851b0dc24fe43ec86570d7e163c1ae8b1f0d121d5c1c983cf0b6d0d960da846509be14f428d836509be141e28d8cc108da2b943a44501836a098c9fe83ad02ea1ccc2808e190dc20e3c9fc8657018724b434484870ada23dc04b80c30485140626f853d0a364c2433b850106cb2cbc5888b3708da15a41b2884c8a03137c29e851b0266140423682d90ad2212c41a8e508a03146c6238c8b1a0e12be1cd85b70f560d96415865e85b305cc29e851b083211b42b4874910960d0c40d836484c7098c6614045800e157c02287eb0379011616c8045000d11960998b1e808b00b428d846509fa011429e84df095e11b42b4884b241a140428344af9646146c5508c7f108e30e2022c4e10a3601142368cd688cb00b423284990a3612bc2368b2318720e6c2db87ab105618b4565865f152118b62db87ab0f3e4f943c88ca6895f137c29e851b0ad2212c426920d0f3e12bc2808a4e8a0f146c26f853d0ad221343cf8a4e8a03137c29e87e7184a222c53f44af909a1e7c425920d12364b0c61c446588ca126634688b288cb335c236851b19ae106402284d908ca283461d4465895e1e8c31088b3254a2064344863d22c635ea16cc007005a157c16c85e103791096516851b1662340462482c988da21ca131c6f5261211c433b82c8843f1b843469419043e13e432b82630d450d5e5588c8d1382340216cc51b03a628b437a930908e219dc16484df05b215a42368aaf165e322c4238c4685b3212c426920d0f3e28c42db839b1502249461342c9966234043a68c4883a723741ab41838c8e221c4364045920e1b041648568800f001c0d68007008a00b40da81831c46173c3f88e23057226541c3939306520b6468e81d30266137c9c9851b0ad21d24425884d07260e6c41a889318a2394442e86db0d7e42c494093eb041a4bf216cc47b026605cc26f851b0e5a0e7c1e58749126e1eac36d882b0fba188438f84251375060e00381b5005a060c16c8b1f1996137c28d8133073e1d242368cc085b300b40228007036a060c28d82d90fb2277c35f849908ca325462884d782320e6c4a0449988722baa232c4df0a3604cc1cf83cb079f1d243d5846d105648fc64542d9805a011400381b50306173c4ca89d705b2347432181e485b304cc26f851b1675060e68882b91662277c1e74007808a00b400381b1286e060c16c84650a1e0b1431e8a9d09322ffc4b08d088933137c28d872d13ba21342b48be910fe11fe3ce87a1105a) (ReplayFast.packedGroup 6 0x2b0c69a800f193e39241628cd4801f137c1908485022a1e843cf8679105a1fdc5a18cd5001e301c1848c5d01da2eca007c7150d7e48fa003c519000e001400781b113b239241628cbe808b094c956400f801e001c00281b113b232240228cbf0f4220b491f86bf0e2a10e45cf4131847e0092022c81d1559003e0038005005a06c467b40078a3200140078007165a2d0c06a875f1681001e0078005000e392416280d5197d001e0078007000a276410285e1008a34d458287ab0f3e1e4456140458ebe334a007c005001e2cb45a1875f1682497c590400f800e0014022800f155a497c54f400f800a001c022802d001e33fc92f8cd4801f0e7c1e593e50f5632243cf800f09620b2a022c9d9008a2b0c3af8ac0808b04cc26f80451a6a327c2428115108e1e744c98c5d19aa483418f893b24d62ecc066834d0ae501161cf875f27ca3272003c02d000a34a467b875f1a4e497c6664005826206b4098802d000e0014022876502d209ac9fc87d91c461afc2e386cb020a146c122846d261221240478a3b06863292122c313048909ae0038005005a0114098876502d2146c5ad82e5062505a66a88b4f27f21f642e386cb19c64c2469c867710921d346344131805a001c002804502620ecc0b482bd1caa0cec329826b09be14f428d879f109a25ec2b4433b9caa0c963b28cee85cb11b46a242bd9caa110472a897b05790b3e6418c3f04622fb215ec4df0a7a28da0b4c02d000e001402281311caa338a098ca93000d01163b183b70abe245c40184df008a14dc77b8cbb0642046433c81ad1499011629e83b70ec6146c0988a1e800b00140228169053f163c14dc689116509f6190836b077505a60228005000e0edc9ef81118546185c32b86aa808b01140d68110808b09f4022846d005a001c00281110536137c3b182bd159a1e843cf87990fee05a41628cde82d3303c19d8ca906120284632812d075e03ac66f829f035501160168007000a0a6c26f853d0ec60edc28d8569109a1e7c02282cf000e1d8c016800502220a6c26f851b0a7a15a4426879f008a21543be82e514522a6c19083af09be146c29e8569109e1e64426879f01d604640b4812d0356133c14fd2a50c1e140c14f42e5876e0b94167c2c5059e2aaa172c51b14522a6c47882e514f90af6566887f181d01160168007000a0a6c29e804485371d8c512876315aa0a6c60b8d3d0a7e270a14dc76315aa1c545108e490d7e13bc2b086e71961044600280070ec6146c0169393022214dc9fc87d90dd218f435f8e2305360af42368b4b0d7e4dfc3d5882b06490cee19089a308722e32192d23f19510af626f8569062621341ab8b1c8537388c9c9851b182e32c419084e10232277c636829d06121fdc3fc882b0f9220c44bb84a0822300b400280070ec60444236827d05360af2172c32106110a6e5a58acd0536303a15ecce7058a10e45e2427d942e0012088c02d2726001c3b1851b022209f426f83130ad2207c470427da7262b544e18c16822300b49c98005000e01163b18a20800b01140d68111008a001c3b2802d04fa11b45a4802d000e1d94088804504fa11b40028d3b26fe48343fa82bd0932318a15ecc0d06120c84653828f19b907ae9078308800b11b43b281eb1692159c23687650ec60e5c9bf81330f5e1eb43e787990eee1f146318a0f0c4222cc35586770d1219343568937117a178c002880f10861b8a13ec51b04fa0af429e84df062615a458088550efa0b941848b0b0d1a4c24594430986da0e542fc42e586422c6c16cc28f16510af660a849916a231ac69d829d0cda19dc9848ce484fb07ac28d831316922ca428d853d09be15a4425881b06264c2433b82e5019a02f452f8af083d707ac5a84111800e00b402287630eca355408881ad16bd04463b287630a3626241894005a5ca200400280d302220ee413e4045800e1d94016804515260af472a82a30cb62aa426f853d0a362c54426879f004221fc520810d1c3e2db215ece5519c90a6e43f937926fd07ae3e28c6b116634ec33b874c808b1d943b180451aa902861908750808b1d8c1db88c509be14f43b2851b1d2a1e7c4268a34800f001c0d68038800f028402280070a3600b455a8d0d17f614f426f81ea814302840228039000e00b455a8d0d0a7a137c14d83b30ca632440b6888a8537137c29e81710a36346c396847b022e2774426856908fe01cc217842711e507ae43f879f109a07aa050c039008a001c2af88031caa331a03ec9611a7101160d88039800e01f40da8b35000e011403e8039036a4fe43ec85c7071e05d401680a10cde18cc3178d0d02da04cc26f85430e66146c2b48749109628fc1c9839b241a4a2c1b38c4d12760c2414d40a1800e01f401c81b5005a34343ec86bf02da02f41d2810d07e100e6003804500fa06d459a802d02d604cc26f853d0a363464050858b17f6190c01c8a3f03d705b42b440398dea4c2468283cf00710286003804500fa06d459a802d02d604cc26f8cc70a7a146c984816d1a0a19dc2b482d90e9a212c6268eb5019a15f203ec045000e157c03e81bd005a028415e802d03d60cec236832519b50cee26f85430a3615a41928a3e857b00b40f582bc864b0e0c3f98e29261213e4368938b28190af62a182bc83d707ac050cb4f1476137c29e851b0ad2212c426879f1056))) (q (ReplayFast.packedGroup 6 0x2e5a10fd20d187a1f9c66c4127836a012e02581c917d5012e0e48c8100960724662404b815e0724025821f0642065455285251e861e7c3fb8309187a13f423c80eb079e42ac667872d08ce091c5cb82a70916090c09392a484871cb46708bd905ca336210fc04b0379049e32586570ada128c240404b815e277c0d680af0b1e18349fc864b0fb2012c1c7853702ea0724398829f076a049c0c980f90d52163c306821f28be0ce2093c0c713020d9c1218126843f2e5c11a821f045d09ee346830b08e217ac354421f89121aa20e4d25f04f602bc0e4821f04fe30743968be113be29dc0b8811508f2300c29480210f3a06f407582bf18220d5c60444798a6619747f7897d0e8109fe25c8b87015e12e40e4821f04fe11e407582bf179629845db872d17b22efc0e182e508f62eb437385330cba49da23cc1bd04ff02bc4ef81c9839209ee25c8ba4839312e45b481c90972133c26980af0e3609fc276827b08f113b6299865d0e821aac09281190e2e42e213fcc2d04fe2a5223cc27d061211e213dc7f70f3e09ea269c29d16ed072625c81ad0391133e1908b86839302bc38d8b6917962ddc576829d03922eda25cc439015d126e31e9402815f02bc6898451978e0e0c7528ce887e30b2c0f8427b975a21fc53040af99d20fc413d80af092e2f1a057c769015e34ac2998ef7071e09ec0578d2b00962f1c06f8201065e184a1f8c0af1a5606bc13dc27b19d109fe18487f70f3e12c213dcc1918de0fc40578d2b0a6611445aa83ab04fe34fc0d68ad702e235642a5867f0e5a08dc1ca836d09361fd444e87cd0ea609ec36d81f70fd20a9c8a78bc688a3306463783f104fe11446ac449b84fa3bdc659427f98de0fc460c823704fe34fa24bc0eb040215cc953890d048248a223cc39918e511b62a790468787152440a41af87623fbc0d780df06960f0c424855d03e10f0e3659294835f164c348895a830b0eb437a8e2911a24c241e19244815f33a460c80af15ae108c0c2873108da32cc1c481ae88db21fc3cf87f706420c245e3832318dd061660c8ad710fe1e749068b55072e16dc6a5846d1ab206147998ce9025a1bec43e8bc688db16cc67440af815e0be60d68b54815f33a421193f9257e02bc1ec863305f231bc1d48db705250be61cb82f91ab230641f88451839234fa17cc4231c464fe43ec8cb3015e0be435f8521023225046a5442789ba515a212d39f0639012e1c785370fbe012a1f8c29d18310f8e670847b0a2633621e7cced0cfa2c92185c6e108e2506427c830a8793126c287435788320cea0f5c1eb0fcd06161cc872d18322b5c6378237053a095c0c2863d06ad0ee6269866711aa49121abc50f196509fe72a930904fe2d521a1c3b1129e13e4a0987590d1e259a1a0cbf9014e2aca19dc54528390c4e34684710de23632172c17123fa11ec24b4243801a090a165c3a904020cbc2d2913a857b1ecc2e0426b89d21c920c2c529014e06143dd426389aa3dec0bb86d70f020f22128c29d0391080e11c8203051644dc05841dd871a19940ee42458de609420b6c0050186028408840c3800e05b425d8005000e01140b680c31de600b40508ccd04d6137c4d78cbf18fa2c844cb81b982322552061d3f90cae386429b86e1071e05d439983ad048a2bdc061416d800a02840b68343197d05b6016800501420b9429e80071caa0a3c9848313067619dc346816d09da14742b2893913b505b60dc87ad0f321eac415816d023226d20b6c3210cbe33f2050c1b5008b001c002802d0596011455f8cd10fe614ec72a8d250222263459f80a1193504464d88cfa8143137c28f93e511160e5c0b640458596001c0028045155a1d94560871b153d01160038341022200b41a080071ef608ac33e851f0596001417284df1caa0a8c1ab80a106760ee402287651761011600282cb0a3e00b417284df000e0d0472a8f7b04560d5c050833b04c6011415e43b98c2e0cd40f08e60814324943d08799014232fa1abc12d04c50d0e3b28cd286830b2c9ef433b993a1d94644431396821d9459642e59a4e1d9467b42cb8596001c0028383074e497c7fa8b90859706c400383a70f2600b4002800705964bcc1728c7d153e2c844238cd1186e2e4434688c885cb00b4002800705964bcc0e98abf19361bd4492879d167e4834423893b019a31649538bae85970e9c6938abb167a150c6928793199a325c9848851022a1a3409693e90736315215ec2a31c3e2e7a135c133164109163708451030716240c141b9a6fe4ba42db41838d1224b2007c68d0305001e00280071a66001c002800f0ec633ea007c1b1001d06be36981b90a1d003e003800519a206d40038005001e237459f8abf180a05a61e593790961003e002802d1a49001e28c800f000a091400385370dd2301c1c787450d7e00b46948169035e3bdc67f8c9f064248fc419877d06122ecc62e80ed19a905a600382450a6e0e3c3a286bf005a00140078d29168605a467f937f1dee1eac1ab8c9e848b00140078d350eca33fc0b4c1b5000d003e00381691c46001c0d6800702d214dc1c787450d7e1d8c002800f048a497c6448b2d073e0d0a122cb21079631f41ab87aa801f1d8c0038005005a003a0b4c763000e00140da89d8801f06d467b4007800a001c007851f0ec62b0a007c007000a00b43b187651a52) (q (ReplayFast.packedGroup 6 0xccc25a42cf8d4e1aa4306856a84f300b42ea863f131d07de0fb8005015e00e42ae81f704f20b3c17c87651a4d0be625d87631a510b3e5988cf7141a340213cc1f7005908f620f84cc83ef157401c856503ee175411e87650ec635542ea828f19c908f62ea8d0f111a34043f387ab0f3e08f43c88ab0847b02fc1478ba30c420cd4046827901f507de2b2855d007202bc11e856105f207da11ec23d1c9615a427882f914861f9c946879684f327d4354423d847a0b3c0fbc7630eca3704725839b0ac2173c6a48237053a035c3f3866d0f5e19dc3e7827903ee18842fe856b0d410b3e725856909e21f9c3d588930b9e08dc28c8535070e05d41cd81730abe18ac05f856d0e560dec3ed84e70c420a9c167832922190b3e1bd8e4b076a0b3c2699123089d15b668e8ec509ce188436d89aa8ad3370441f83cd0ad6159e342805703e115962ae80af1c961594598876516a1159672589950ac3139c12b42eb86aa0d2496b423d817e0e1c315866125ae09d4134823d1ae6139c31082eb09461c8a2aec55d1a1a1d941238d508abb00b41c485d50b660c941c4855b8b66331a2a2cb350eca2d6a29cc51d1161149e3f38d048a232cd414e8afe84c718f47504039815e098c288803918621d7c6178c330c7e074c61240398072098c28893e3185d00e628883b704c602bc01c8c288a23098c61387630eca30bc6198c3106bb087c061426384c60d743f5875f0bc2310a1aec263048e1784620426384c6001c2ea82e51255098e131835d0eca12ec1478c4086bb0a3c61a4263989a091c13142578de620fc1e686210d0a285438e40af815e095c1ae81b118990d761ae81b104ae02bc6138c51000e17543af8c4e84af06c412b4507800a326a12bc257015e324405782570a0e00146444507861606c412b80af192206c412b80af000e275c32e8ea116fd140637d85ec89fb32ec3af8cb889df08bc47792a089db2e343af8b8a899f139c4f044b589ce160a115c22b27a61d7212bc257015e12d225cc6191ba512d672a81b106ba331a245c30b00890f8e33f8d0487132744299838884af02bc12b81b1000e06b42ea8a4284af02bc12b83e30a7e06c44e8851f0abe001c17c928d09160e743af867f0c42045c747879d0f42227441687530db612d468784e7099e1c9225ad42919921afc25c448b8362274428f81710abe3474395848b0ace188408b8e8f0f3a1e843d3882d113612d444684e709a61afc140873e89a71c9c267c3350dc912d641a853f08f650a419d86bf08aa12d436d8ccb09730ca438f448b8a7e147c43b43e3836213c2141c1f705050b3e2888d9a84ef12c461140af815e09dc61780c306160f8a13bc0af059e1d9413b800519390b3e1f18395015e122c0d685330c8a087c54b851f1caa0b3a245c3e3015e1d941858cb889031ca465e43e3800e02bc3b18765197632f432e8ea117190e2677b89d085cb1d8c3b28c78815f0b941f180af07c612ec1c486d30e861354776883c88a314e435a43e386ba0edc2af8765035633ba1e7c29d14f1039e07380e303f6243a1aec30b068b06b4022430b8546185c32c86aa85cb095c17242f9870a198496b94530d5608f4306869c85cb1d8c1db82e5035a2312172c7650ec605b41db89d10abe147c5158d551d2a045c3d0882d28521afc1db82c599e60a7e0c286e484ff0cd40f0806c84ef0114779800684c71d9463a42578baa001a123c6d31dee1f64121c5330089080e3308ea083d3030433088f9098d0776959922a820f0e5c49940e984020ea419786f50dfa4a9ca0d8959229e212407280e9020e187447780248357395440141a187364d7a0c2c32f0c463a84349871e829b1f34385414b8c7a37da038c34b268d009e038927d004d040e6cf93828097022404280248047012c23980228173040496e40af9c92098a011c023009602bc7248bc6815f008c02586d3066a161445789e7055e02f405c8122808f17c40f840238096008c50b84508047012c0578023154e06f43aa8277008e22a411c838d02ee1c3c07583af12321a1c1488a130406077426040238206012c0578343004608e40de81770e1e03ac1d78919052217d40f4814b035613e447240238096008c46b4103815e012c0818ce8815f012c50b80af19d103560468232815f012c50b8d1301aa02bc3a582f9196631bc56b8321022a04945e3832f0d3234fc33f90c881ab344c0578195037a0e7c2a7872d009602f41d2810d1a5632cc6378d3f0642106433f80d70fce1eac3d787d90fc21f3c3bc86bf24a211ac31b834522660a0a057c0af1ab239545aa40af80960e340578d171896323c67c85b31c520e6c68583c31a061afc290813301ae48fc49781a0815f35642d98d4b26fe1eac3cf80af1d2a2b5a057c6f5029a012c05e83a5021a0e341d686f50b6638a43f988e5002e4c246a586bf264a17d49bf8185063a1eac18f82a70fc219e492886ba809702bc02583891c2a035402580af058a2faa06ac04b015e0354057804b058a333c121872d015e012c287863d1c460b146628aa51d2a095c0b887a7187a33642a583e31b822162121c0af009612ec1628cec843f14cc32e87410d9638541a48fef0dc20d7474c81f083930394a1e404b8392012c5f54127a6f23cca025c0af00964f8c0e48ccf03622c941c18127154a21fc3ce821f207a) (ReplayFast.packedGroup 6 0x146491f832110661df418442c98eca1384067853d04f604cc64281b9864206e213dc7651651007e06180ff019e07a40d68535017e06d4253855f0a32007c13d87f30dea060c28185051bee112c31e856b07a6166435f82c90686313c26b8c9286870794987847b13390b2659b81e5162109ee07f81b5035a2c7c28c80cf186a31ec08c839b08f905d63788e988223146c16440ff8afe04440d7827b27f21f642e3838f07621ccc0ba8e2312de0d0c36583d90e7a4afc9ee9309228a0e9407a80fe84f70e3c13d4111835a06d408887650b06151405484df1972161619081190cf1052e23080c2822315fc0d681b50b06001408880a9017e324468c897303ca052c3f94583893215fe2c1857f000e06d41c487290b0a1d7c0548c948b0b02a46494389871232422bfc1b50b0a27442bf88092549161615d8583000e02fc0d681b5094e0e3c39484730fb24fe41d28a4d145e1afc3688651021a037c1b9801725fa331c1d485a5041e0c6418e831f054e1e6c4da457f8576160c00381b50abe274468e8cc90afe18222c1c0070152160c240c7650ec61204a154583800e02fc0d681b50642160c00384df0a7a1ca41d28a4d021a24022c1c32109be14f44ca8133037107a63308ea103d115fe2c8862304020cbc11784ef0faa51322b2c3a92829149e2928e8c8597163416545118a46197a238c39708e111b62a1846c8787150c1e141838b26060a0c3c589030d12ee01c8c2c819f0aec06740d38576034a002c4230009044e1d48112897305e44cc42618aca0982008c38300223fbc3a386510c22133a238c39f07363142230c68d08e21bac16744378a4e313220ec913189103963468d6b01ca16fc4ad43f3888e03ea1f5c51116110f3e1d6831c848f43bc8d084ab232d065e88591f3095647a20b6c5890971047e1e78a88823b136c5a740e58d1a1a9a062c19708c212da059c3b10ca502a606280c309c2031472580a90576033c10280b30b0e04340728995023e04743b28763072e12ec1f5411d8576033c05482050b0e04340728e4b132a047c2a181730572146423d847d073e05b408e8ccb106e264419483f31056105c1da849d0d260f4c994411f9c96129c08f82470eca1d8c6794247840a392c12343eb9c9603946aa42478cf6332c1f58cc282f733cc1f58ce482db0e1c0ba8ccb0652047c1f983a90b1e344411f8133112e15fc10686db02f504762ea8d1c81cb0ec43468db3059d0316123816d048e02a415d80cf01660314072834513a2161ca11811d083a02740128973041a143220ec2bb019e157c2708d191aa20e5c09986690db623ec21b8104868b06d405940e5836a1512059c2bb019e02a410293de813b08fc072841d01660272115c0bb0112113446a840e815308ac15d80cf01520aec067822b075e001c329816c84570d1415d80cf01d608ac2c185850576033c2af822b0cfa17540d886e4857b141427c80bb0579163e15682c300020bba2c1c0eb1b8215f416780bb0d1603ec2b58f2e845706b42ea81b101d60ebc2af81ab0712150411184d51b66163c42482530c364ab470f80eb044606b412992ad04560ebc785858325a116d64628763148513c627887650ec635221f9c3f30daa1b3436c85a30ad6169c870458f8daa212426a4569a66e15a22c2c3350c4602341199451070a3a8202bc6cd00ad142e27d850a8b0720e420780f911d915f607583af1d7a04fc09c882f03f607da0efc08703bd15ee9a88dbc8adb045c5644569809a0bd21c2c627011a2f5c52f4249875e05dc11c8a83070a092400d40578c1e15ac02b897e80830104999413182623c0a120c241052d12ce88284b323c5159630a861f03e115761ad896c815303ac1d7817704720e1400d80c11b1202a2279d3b7099b4f4c48642d9a63607f215ec0fb0086112a115c079045507de11f92a8833f0af40d040cf83ee178406981f7015e00e42668793072613cc2db87ab11261e7c1a9824702da06d416c87eb06660dfc2ae842309be14f428c92a50c7a3b3435f819f0ebe2aa40678bee833f067c5f88aab06f21cfa2aec33301a913ce26687eb048e0ccc4f280d58c461aa44f185f501a9134e595875f165113363f58247131e06d426681ce893f127c67744cd873616dc3d5879f0f2233ba24fc75f19e10be634b8f9485b30dfc3c9835525ad07de0fb80d3007202bc17c855f037a0e5416c80c30b0e043425d42d98eca030c72582d913290be62af81bd05f2127c06144bb8a3211f62db87ad0f321eac41589370db611f224fc3870a320e6c2db87ad0f321eac41589370db618ac086847d936a50a418f86bf076b188438f42f98186392c4ca828f163d0aae04682598c4e08d20fbc0af03ee4f7c4e88105070e05d4154850d25aa4c2410493ac83ef02bc2af87fc838b2d443af8b5281a7071406981f704b217843f5827999ca1d7c6734277916e2b4a12cd3e3018507160fb80d3048e0dfc6a8875f0fca354a069c1f704f20be4069419f84ee2b82069c039005a06d431f869901a61ce44f781cf14221f9a069c3331b8217544f78add0fce1eac3cf8d5d1d8a12c427386db183e1c9444189a4819f0de411b839b02e6045c258879d0f461e8490687cb105a067c0ce84a1093e033c069812f09e611f43f4876705560714403876f007600d412c427983ee02bc13c82f9805a))))) (q (q (q (ReplayFast.packedGroup 6 0xe8c3c9804500da007c08e8a970a0e13f423980ac823b007c03680c50362011428c816903b6497c4c793e5023a0e7c3638d5c83b72c9c7a1879d053e33c20b4ca1b039d033e1c48006818b007c0368045014a02a406284850f3a483401c80cf0ec64dfc6788a4d092e2f3a067c01f00da02a402280a5018a12143ce920d0072346c66383cb166a125c5d340c5a8563242052cadf0ec62ad2022c039008a0ec4036801f0a7a033c0d88793152e32942838b190a3e137c0d78cb9011f0df4395813302e211ec08b8e8f27d21e7490688350676031449d4045803e01b401c808f019e01140b4832d26121fcc37a868f0a0602920b4ccef090a1e844168510819f00e400f8045007201b42af80cf01d223ea067c325198d029626d88a50d7e16644d2871e808b06bc022408f807201b400f844101d2298a01cc039019e023c036801f014a02bc54b8c8311ba02b665d8b1902d22f8a052c08f014a497c04780a5070601b400f844109be011429992b51149029601c80cf00da13f4036801f0072073c28f896b011e211c0d8898e80730294047806d003e395446e832d26121fcc37a84f90a0a02b492f8039019e14f454b8b1903ba147c0228133073606743d58be30f3e1d3c22740ad814a023c92f801f00da023c05280ad0a3e395446e86f526120cb40ee87f3019e137c0228485022a1e843cc89fd0faa076c099884702ce2de403f825883b712143d0882d0a222d6a056d3090cee237472a8a8914f2294c564823707361f9c06b87af0c761f3c14140a5819e01b4641806d187e029404783a700da007c056826714b6147c4238b26815b0294036853d164e1104677839b02660b42052c1b1011f033c056806d003e076c3b1822b0a3e023c0038c77285611cc1ca8231145d023e06780a51caa4c2433b808f0357141c01c8b19194a11cc0d5408f811e147c16093e516110b0628f804508e6211c121c08f07d6119a052c243008a11cc0528c3e848702bc7bd84d50de2047435f938504861d02115c0cf15be2a5c1b58045064211cc08f810714a6395422041db819e02b4036801f0a7a324455a8c4d09be011424281710a3e0dd442384730f3a1e8c3d087a7166a2fec3e5882d198e08dc72a8d1b0e5a0e743f4853306ea05c408a847b0a4e127427b86bf05820f4c20b87410936112a0d5c67517c5047626d88a482232a245648a530e9a2afc239811f0cda29e2052c0a50baa2c9c66d87e70f561e7c7a18c82814b14f425380a5023a04446528c0b0792347a088c53d09b60444668411d99b61f9c3d5879f1e85029628c811d014a2cfa0c3c34b274502b6036801f0abe02b428f80cf035631d465c8847030e33ba0d5c51f0abe1d946268c91108e331c0c3c1ab0a8903fe2af880312e633ba056cab50eca2b72036c0ad068a007c056806d27c60112036c01f045602b400f84a7030e01140ed80ff003e011405681b100da0b14872832d06d20b24172875f163605a45f242e58a3e32f45f38621087622643bd84b085930114162851f124a1e7490682c907962792164c51f124a1e9c44d8bd10c4210ea162c4ed0a3e24943ce84d3173a0a7e90683ca81ff007c03680ad030e011425380ff03b70cdc311903d272a3a8435493d309de0a341c24187815a007c253818703b60e841968045053e188c0c28ea10d523d9c2e3814f11a200fc0fa808d04690a7e0c3806d003e279407f851f09da4f94423935c83b7061c03680ad003e06e4269851901fe13b44238b7083730cdc3118ea10d5213bc2fa81b8830f06c4056406d80da007c115406d8932129c056821f030e01b40ed851f094e02b410f81b115d22dc44238b7c829715ac0a541db803e12640ed822b83d201120edc4a7015a087c0c3822b00db0cdc311806d1d421aa427781db091246c407d422b894e02b410f801f14b5087e0d881d2837301b427786cf03ea002c92e414b8ace1a9a07fca670ebe2992056c0ad003e269c02240ad815a157c00f80450b6a02a40f483771d1e1e8441685270d7e03fc3b18765058903fe056801f0b6a02a42af804503d20ddc74787a1105a149c35f89d7053e03fa061c56b0d4d02b6056801f27c102b600f821f01861d9400f814b019e02b4115851f037207a419089250f3e1fdc1858b0b06122c02115c48b14a9030e00f80c3043f087c02240c38296030a0dcc01f0089030e00f80c30a3e033c05689250f4220b407f8e550a222cda07fc511199102b605780ac8187122c52540ad96221d9458d401f836a030c00f87d90d7e0e3c07f80ad000e06b43158a4d021a11c428c8940815b007c05680ff018604160678105071e18ac9fc87d90b8e1b2c2398731075a4c24243848f129a49fc11540ad803e3bcc07f80cf01864fe43ec85c7071e14dc25386cb03724afc46f80ad017a222400b92fd020a0f3c18c835b065e1c020dcd3090209030e00f87290185007e00f81b509be03fc067853d035a151409981b91972046468c895d197106e628e8765189a12bc648401f803e03fc06781b9036a07a42e782c909024c341728321053a041c0d689948593007c0da80ff019e275c28c8119035a2654238847c8373001c00fc0c3035a02fc07f853d019e07a400f876509c20b2498487f30dea060c33b85031bee15ac2cc86bf068604cc0dc8039194e19d45f243438eca033c5858b1b1602) (ReplayFast.packedGroup 6 0x343a074c005022e14941cf80e91a2903fe00280d10eea3452068c0051a0e3454296853119fa2adc0828b370222343c0688d1d1392313c08b839b01fd04460028d07020a2cdc68a811d1a3a272462787e70f561e7c088411d800a34540828b3709c613e427d81110f3a48347998cc9025a4fb2088c0050c4234542988ab709c613e427d80731e863a3c04f8c93251a370413a89c7254a03bc251834e820b00140d98d1481ff001468a851701d324dc4d4894081bf16fc2ba40d1800a345406880d383662cda068c47b0a8e1cb40b9839f0a261ecc2db40cf8e6a1cdc0f840c586de486c74a40bb8c4e188434a8b98816714bc47240af86922202056c00519d902a60028c3d19b207ac5f540a58ec22b7a050c005174901f63b08b5c80e300146a1406d8df6383a02ac6bf0a4d00b637a802c807305cc0cf402d875a4c24154850d1b661a143118dab0981007e19781410a01005619780d08023425484684a92111001e07b80da800b001401c8007002a007c19b802d01520154002801f000e00b419b8011000a007c0da81b1066e00540038039131e073c2a184850f3a483424f86fb07423a940cd834b12d60c5c1cd8e4e80ab004427e401f800a007c1c190e5002a2e6200fc0150072015200ac005000e00b400a833709690056002800713a60014003802d00724f8c4fc40078072001400f8007002a0e0c6718ea51781001e01c800500da4f8c003406d800a00e400f8007036a09dc29c80a903d201f4242837500e21e9c44d8279065a01b43118ea109de10ec1008c6a80db007c01c806c80fb32c43af8cae80e300e400f8005000e06d413b84850f3a483444e8071272607141cd819d025a09e41d0832d21ca23441a582cf062e19dc36d86930ea63a845e2407183620012036cbc50ebe2f0a01cc039000a18fc00f80a9195a01b46348ce301d22f02036c01f000a18fc01c81b515a212143ce920d03622d3c3f38d388073001401c83a70c7e007c2308793043e07a40dc8b9480730284002c03900fa01c400280a928550016038807d0ec600e400280af1a8d001603e803900e20c8403680ad08e628bc3b18005014a12143ce879f241a1fdc1848c7701662934903812d134233c2059c0eb057e33c2057c53f00fa00e4038832100da02b42398a2f0ec600140d6838f0c56293406f810d072e138437b8951025a33c40f586b118ed01c603e800500da00e400f9423079a0f440698677035601b400283d10b66508c03e8039015a11cc038851f04863d0c3ce894919b501c601c806d00fa00141e880ad079a0a641a480df0be619dc00f942301a61bcc2ab85b300e20442056c02d000901f601c80ad00fa033a056c07d000a00e400f942301a6324203ec55f015a06f4036800500fa00e400380ad156a12143ce817108e628bc057857d01d602ec52f8ba6815f1f3444e8af506e6346c626872d073a0f8c11b87530fd21b6c1538cc7057e05041d580cd05060c72056c07d007201b40038473145e3fbc00281ad071e1f649fc862b149a037c328810d09c2331c056820f07521bdc3658af51a360e7c057812d0e0a0c7438c835b07720a4a057c951063e098426740ad8d3211c468d8c4d1a0a10dc1f1823701ae1ebc3e782830bf901f615d800500da508c1e685b307a2155c3798299069200b406f85f300e2146454e811726c61e749068b1f186a1f9c6604071817e24d2002c06d0072007c48b8005195a034c711850f0baa02cc568863d1a4a01f46094005803e00e448b806d00e2001469281af08e631a46098395053a09f43fb879f090a04145684071803e00e4686406d8072157c00f806d0a82200c2d980fe80db05ac3b28d50807300e4038806d08f2001a036c06d0ec61d9400f8071007202b401681db1d42196431180ef0d521a2c1f8817a80db01c400f806d00e200e400f82b9005a076c3118ea10d5203bc32c868b07e21fc2036c479005a01b2038c039018a00b403887630eca02bc63c865d1d422dea057c039003e034c062802d03d201c43b1823b02d204740578b1d153632a44a38e8e823b05a403883950ec6007c06980c5005a07a401c811d0cba3a840ee8a670a3e119a0eec29d16dd04761ca85cf023a16d20b4c071072a00e400f80d3018a00b40f487290902173c14e827d0fea48340d68169132901c606281dd003e034c01681e90abe08ac1188e150b3e10e40de834b0df6050410980710e320842118c0c503ba007c069802d03d200e411881db8072076a115c1dd003e034c062802d03d200e411582318c460cbc75086a909de17d44f1422b8abe00e4062802d0e521b920eec039018a00b43f8865d1d422e3a0edc55f0dc905a63f384f0823b147c11840c5803e031401c80ad0cba3a8408e87631789047600f8ba2818b00e400340ad911a20ea01cc49906ba00e2036c00519ed00e600f80d300da00e42d980ad0eca3212056c5b318f501b600f80d300da00b41e885b3079a07a433b80ad0eca09ec5f78c41053a19b466e40ad963e33046648c350fce1eac4498b8f04c62362036c01f01a600140368765064231ac69381e9182a34ec18487f50fee48343cf87e7090a2d440d68ad280db00146878cf700da2ac4242879d241a10741858b3080db06b405f8b31083a1eac4498cc30fe637dc022c63d11b100e66468765195d007e01c80c50362)) (q (ReplayFast.packedGroup 6 0x67e0cf835d06de0a7a0cfc36b06ea0ae20a5cdb30295049e33b88c88237008c23040c3838a049c06182ad0046122408d83891006395498487f30e660eb42d5850d0dea09dc1dc86770bea142429d88571b6604b41cb8319033a19d43d5821f0f3e085c42482c31b560e1c791810d09bd046e3c58489033e06c40da83b9039e28441e58f3302361072093c4890222049c1dc822d036a003c0e781cb0f3a483426d422d824e0ee408880230712200c2d984f70839049e0d8838909121d8472a819e81870cbc13d400f8376003c36d88a7058e0b440da81b10dde1be437d88dd045a0f641a18373070a11b41cf81330796049c3d88ec9018508b600781b503620b1c11682b705260b3c14b86fb05810b46116827a858f1bd4007422d8656080400788a707460f04163834b069a06c43c6857301ee08cc11685c503ea1bec01f42c1861614ac16042b780460b1410081b1035e38d431d817a841b14bc011400f865a08340dd800f12a609ea106c1bb004606c40078565041e08344a983a9036a229c163875707820d2c1b48317025a1a9c31e82d101860adc35f833b068a0f6414f83430a560e0e3d48f328677008c19d42d185a2049c19dc2c505260b3c14b8115137e0e7c9f4400f875206d445383c1036206ec1a58383062a0c5c100828d001d049e1ec829f06ee0d0c093887e85a30cec0298325070a05a4936839f05a1003e09682c505260c2416781cb0f3a48347998297001e09ea29bc45b04ea109c22042b793360adc0a3453383b62dac3218bcc842f0a1c10b442587521092293c62f03de1a7228fc11702322a3a28ec32108f1146e396872b02f50aa615484848a33154427289b88a2743e47cf8159237d141e5dc90ad15dd127e35b831487af46e48e1842f203501f603e8b5a8737127c0ee839b0791076e0ed83d7037633ea1ebc3d703b6144c59f851903b613944c58d2487af146c69981db07ae15442aa8d25167e13dc283811087af146c69981db13720f5a28dc1db0d2a334228cc1b7157d144e0d981da8a0f4fdc1ebc7611a61059e396937f0f5a1ddc3cc87ab105604cc2a4847b09ba18dc7288521093a12dc0b386df07ae4b12280c11902211226011848889fb0cbc32444d98a5e252a269c3350e490e4e011833a84cf099c2698afe84cf304c26c805304ce262c5fd426786321364133811106fe0ccc27e8393078113f618c84d904ce04449fb8c1f1826047402944f789ba161226cc1b70631134e0d9831884cf014c1ba84d309b213946098133114a1494a2b86c727ca0c845b58c1f0726099c5fd44d380a63d0c3ce920d09a6304c1e584f689a73d0c3ce855109fa04b42698bec89fb483479984f798421a545f642c1873e4f92029c053148e06cc160405394f2014c27482c080a7014c27b8a6f0582261c2978a7b0ec229f42d98a6c80a713dc53782c114ea1524099847b09ba014c53e84fd27ee161453544fd8ec229ea029c2c11392014c1ac8a6914e229cc01c8a7a89ef06ec16042f989ee0be40b181611f0913de7c890fb02be4272278c133164d13b618f81bb03623a741a6826309da033432383e301ae1202276c31f0376098c0d88597036a13b423e846107c618fc0e5854d096a16043ce44ed863e3a741bf81bb08f113862e185c90d55137e3fd81ce89b7087c3f3827685530ae43b082a885631bac3668db305621c7c1a486230af5135e0ee87e704c1133e2c6814a889b0304330844c869f04343de4111869e04440d98b18823b152409988d28223047454b811119220e5c2678cad130616da267c34f09ca0d3c0888c91023a2a5c74a879d241a4dfc6568551099e32ec799812d1906134e37d821c899f0444648811d152e3a543ce920d26fe32b42d98c82800b00146f04023800a008a1a0c005068111be002846e8983001449144b5800a3712258c005259512be00290aa893f00146ca449b800a364224bc00519c1123e0028b06891700146384489800a355a243c0051a5912160028ad888ef001423b4475800a11d2240c005187911f60028aa488f300146404471800a3312230c00519d5112e0028c108883001469b443b800a2d3221cc005159d10de0028d0a883b00146a54417800a35321f8c0051a9d0fae0028a5087c7001459243d9800a2c5a1e4c00516650ee60028b54872b001468a438f800a33e21c4c0051a250e160028be086ef001464c4373800a32aa1aec005191d0d3e0028cb2868b001465a4343800a32da19dc00518350c960028afc863b00145fc4319800a3062185c005177d0c260028b8685cb00145bb42cf800a2bb2164c005172d0b160028bc88583001453b42b9800a2aca154c00515b50a7e0028a94852f00145e54293800a2982141c005175909ee0028bc684f300146a04277800a34fa13ac005158d098e0028cd884c300146814243800a2eda11dc00518ad08c60028a8684570014633421f800a31ba108c00518bd07760028c4a83b7001469541cf800a2b5a0e2c00519d106e60028ca2835f00145ab41ab800a2d620cfc0051ab1066e0028d2e82f700146ad416b800a31ca0b4c0051839047600281b71965044600281bb1965041652b937f15a903fe85b90e902aa460a069c4dd0d01034668c80051a2a034406940e98b4e168c14b40d1800a345406881b7156d034600280ff1a3a034468a80e9130e) (q (ReplayFast.packedGroup 6 0x42e8804f094a214c01b821b01920a2c14383f707f601ec09f82d703ea09744f480b50241007600085d1009e12944298037040203241b0801d01ce21ec262894481cf004c1fd80fa803b174402784a510a600dc009820101920a2c14383fb00f6000401e80fb24b605141b3801d04ba0632064c3f70d4a03240614095887e054a009c04f094a004c14680950d4a030c2e8804f07ee0326977818e812b17ec9e2933700260a141448001009e214c2e885fb01922bcc04a81f504be195204ac2af05ae503a009c04f02764cdc07384a50026025401b8001009e214c99b843d0986086c252808a827717ec9e240e78ba2013c2529337002602541fb85fb278a107c2fd80f50a1637dc22784d108361bfa04ac41f07ee17ec2968443278a199c38181510d561a62009c41f0bf6004c09d93c48027013c429841f033e004c1838785266e00041fb8037043601ec2528025013623a404a87d505ce1c8a064c4c50992069204ac0950192096c1c093890a5a039c0de4013809e174400081010026026c47482d7228e07d20a8c6a5018504fe0a8813e833f0a24186841e831f15bc0bbc5fb00f6071a0a9c6a50186494c2a8899e82a304c417c413f85f204e6465815502b23e22074c0e902c627fa041c151010605540af8f92810f08341c687448107434c85081591f1500361068023071a44c49e18473248a06cc041938305d2282c0068e8a8107008c1c6820d027208940fb81b327861c5c9fb81b7024a146420a80f9253204fc132832f010e020c0a489fa827f008c9d781b727ee4f0c09281390e2e06ec19c81b30166174c07c80f711ae04fc0a985072085054e28390411f6e4814822413f80464fdc0db80688273008c23980b30c2204e2006c00d00164f9c07d4139827217dc135413989d227c2098c15302b6055c7c640ed886237ea075c42d03b503a67d6815b1f2502c69fc824080834edc9e28290807b010407583af1d7a04e409f81b3057e030c273862101da03e4058803d08263c9c4178131252608fc148801b0e460964074942681db297c07d8089026103a636a86cd01d101060d980c30046010423080ed058904f601182a8808304f407581b30082088c0618761052e03b4056413d836606c4061847101da0282084c27b0141027604e82bd0049015e27786aa808306cc06183af0082094c0bb80f900ae236c11c82c91f6a168419a92a12549015e31093b7031e103a020c13d09e6015c0d980c301da04dc310812d035a06c401180eb075e103c0258089047e4ab4148804102120c040cf8103218240fc29b90c280af06cc061805701d6101407d818f85d24a9202bc1b30186188402b817701f2104c9db8079099905de0d980eb14be0b2202bc1b30186188402b820f1b3e06cc061862100ae0c041888723041e221404e80ce80af06cc06183af121a236c345823f1b3e2212020c3af01d6030c0c78057069a1c3c78582910d0e0ca436c82f300820c4409e8177117e1c7a0c7c2ad0ab9015e07583af02ee3c4c0c78f0b06c6015a0c7c3290db24faa02bc177075e0d9c11f81a7035a030c12480eb04a6015c0c78451254a073417a4057856e03ec476805705e90ade310860f254a111c4b288b91af509ee3b0829684ef0f5c809842d202d09069238124847b1984355422189ba045c7568e8e843b0d5c3ce41f789f64caa0c9c5510439014602888b2832306cc0114179971a0c845d5405180a2008a084c0a106420c22081c119022e0a7a067c1031af501462748621254a195c32e80510d9623544f6405189d2014407b862106b214bc3a2871d0e4e0d241a685f127a20a444f14051a54a195c310852f09d215bc2818519275e4fdc2098415276e23543ea86cb21c6158ca3580510671032e9ea80228133412c87b90fd21b643e200dc1090eb610541108099019e173400d84bf08250266180875b0212104c0c8801b098a132420a80770442201492e81790132064c98a925b028a06dc0dd801d04360cd40fb80fb10f6032c17485dd1d42063c92a899f24464bba0fbc51923620a2407a828511920d9c1c88269034a172433592ef0c62267a0c9c1b301330c043ad81090826064400d84c50992105403b822124ba05e404c83dd10f606940c981390b3a1b140fb41938602064403b880524ba496c92c823d0a6a0e940c983bf14be46c43538802847b08f452f419182ee4c54429418f884218d4120409980361d6c084841309921054110830100ee49740bc8099035a496c0a28023036a064407d818f133e1fbc1a88276832346c4144828506ce06444cf84b90c6209da04cc75b0212104c110830100ee497404c80fb01d6280411ec28504790266011801b0eb6042420984c509920884180807724ba00f413d859d01320d9213dc30100ee496c0a2801d019608e411e42778d4a200a11ec1bd077e4d241b342218212006c3ad8f268213006c180822108d21f1c08489150aa2183c0614109860201dc0848145003608843e3858908d21dac3ad89cd1242167404e83de82f3006c18083d10aae01dc0a28109284608f200dd3b70eb6104c3ad830100ee08847348e6508d2052477e81790212006c0d9840b0046030c38786a506c607bc0d381a4845b3d0c91088d8843f14a4415879f1d1e045c26e847b067a10ac3ee421780ea4f4a0e7c341071d07161b8837b0639) (ReplayFast.packedGroup 6 0xa8c0ba84ce8137023420a407984fa0eec1b8834480d7147423840598ec202b2021c5df08b204a2014c55109ca4eca012c197096612b42549102803b00947cb80f3224a00740ac90dc803b00947cb80f3224a058c88e8029223e00749ec91268053007489383f9224200947cb805b01b203cc892815f02c6429c88e81010036443c2f3802910261e1c0358080805300947cb805b25ca0fb422d84a71156414a00ec60b10ce00740128f97005600a402190a6803b0c6c00e8059221e00947cb80f3224a057c0b190a7223a02e40d6940480b30094a1f8f96803b007421180251f2e447c0ab802f0b5e3fc200ec0251f2e03cc89285ff0136447c20881570922124c89690a7003a443c02c939c803b00947cb80f3224a03d403c87831ce20c04a0282e324f6107c0638559075e484c09284c505ba062c00e41578bfe009407984110bae4a4c897409b804a3e5c07991250136028c0af90a6813700947cb80f3224a44b42d6809b01eb058c88e409b804a3e5c079801b221e01640ff406b8052010e9a78fe4804b03cc892815702ba101c1fd912722421764012804300d6026c86e801b060a443c897806707da203c421945d0d5e27ac896409b80d605741fd9121080e449c2ec80f3224a093c0aa8811214e219c0519353225901ae211809b02ba108c1fd9121080e449c2ec80d901e6449486e806b049d026e012815d07f6448420391270bb2055c06c80f30036443c03383ed00d720344128476808705741fd9121080e449c2ec804301b203cc892806b214e071c4068825092a44b49c1842308ed01ae0358025024a02340da833880d700940ae83fb2242101c89385d901e64494171912d0b5a01ac86e9339049d01ae0ae806b24b204040d692dc804b05740799125223a056c0b090dd214e01ac08092dd2792447404d80f3224a0584853815b21ba04040ae8407224e0fec89085d9038e203c96e818b031201ac02192f7269e20444338843004a036415682ef0146108c9c480f50c5e0634897928528b9026e079912502c2429c0ad90dd020205741fd912125ba0624021806b004a1e0c738806700c2443c82981a3013623a492c41c782ae036495d845b01ee414a0aed11f01ee03e48298fe501b21ee41fa91210802449a0abc4a7000d05160fb83468253071c97240f389d203ca07ad12b08b211ba079c12902ae447c0a2912701b203cc4309243222a03d2079c12901e644840a2912702ae447c2d7815d225e12f410b93bf225505760a2912702ae447c2d789f68253055c88f80f322420ffc7cb802f028a449c2d7905324020c6c4338129028a449c38986070bae44ba094c145224e055c88f80f322420ffc7cb80d90252083c88e40f382ae05141f0840f000e055c0a283e1081e02340ab814507c2103c253911f01b2449c079905300c24c7482d40f3894e051489385d901e63f9488a931d0ffe019c95c910f2576117422c912a82af051489383f7080a44847cb821b223a055c0ae90dd214e013410c84e704d9086e2028f9707ee448402d8145224e176438c912d0b5a030c30086ab10ce0ba418d92611fc9086606c90db20a505160a284091f2d05160a280d8841f10bc7f2815d02ae429c9a790dc81eb03d47f2414589d205120e3c80d104a11d20a2c0c307fa4484201911f028a071c89485df0779071e0a291290d3e44ac22c8475258e255a057c0af1a19011e3938725008e1aa20d3c37d0e7e22643bd8790834b22cc27488e3254a18bc02382a0833f0fc40d592c302d506561858107059d00e623d803904c1063e44e87cd24761fa2023c6b3008d06362f8842882a71d8456e4041a4de01020a8c3ad093d01b61d4806c8073153401c4145805e130209cc08d0c4904c6098813881bf1a7c06f413f8b360b2a09dc4d9004504ae9fb80228243148423f411f87620c4a005c00b0789039e1908b7c815f23ac6a8409599c6022e05788cd015e1bcc27280bb0e3a022c1e88695012a18fc0c9931506724e0c064c08d246d02bea118557015e1fcc08d40af8b6602bc1e883e2815f03240738095018616cc1e6829903d219dc1a4835504c6153406b87e70f561ebc3cf88930ef202bc18483770c461064235865b07c23a2c50440af839611f446c80bd015d03a690684d70791039e2ab863f01ce1fcc23840e787a202542d983e308f20c8405440c98b66120204ac561012902fe05482ce812b025406140af8c7a02ba05ac0e90a25025637984e5012a02ec4d5409589ca155c34186f30c7e1394a11825705320d541e8824527ee032404a80bb0e3a1c9436a80bf0aea1e9457180b5036e047c55a40958de6139404a40c985320d541a4835309ca095c12293f701920bd417686d5066a15d43d280e713d614cc85f91ab09264642073c533217e46ac0af8f9c8193139437980bf01761c9205fc2e101761c7205ac6f304ae065405d871d27ee0ca418f85570ade064c296812d262a4e0c20a807f19de025e08b8e74812b02ec269407b825612ac25490f4806f43b409584ad233d007631c851480270ae41ca838f04c210dc3958865043a1232000c04f0ba20f7c000804f10a6004c2fd83fb01f6007420f807b094a02fc06081fb088e11143ea8095012e13ac01b848324a500de2fd807b10f605dc10c9252803b17440278013003a0f7c1fd83f2803b004c1fd80fb003a)))) (q (q (ReplayFast.packedGroup 6 0x46a016c5a509c2231a007c00f27fa007e01e8015802a0edc002801e802b0054016800500b100b60168335002a046c750863d0c4606d4152837f040a1e4c02286cf01de0d4c036871f05e2128c08687fb0f3e1eac00984b5033e3ccc1f1406d823614ac35f81a6805b005401681b5008a046c75080578c7a08b423c402d88e20056750863d00da00540168057065e3a84311800f11ba13bc35480ef0412053c38f86f50d3900b600a806d0c46165409f802d13c5015e022802301a208b41ae401580ae0ab41978015015a368c03840ad80da004c1bf81bc802b078403882e70c4603bc00a4071855a01b40228ea10c7a000c009802321ca034403881170ff603a43ce407187523c4c27e406d865e3a8431e80030c4601b4156838700e20ea409f82011e262bec27e4071804601b41978227051e0e1c75086230d52278c2938209030a18ac6f4822e80db06d4750863d06ba008c068806d03ca10da036c023065e3a84311808b0df601b4354871f245a0952036c6fb065e01b410092a7056623f4579401f817a0164038801f02d6030c14b8201065e188c09f8ea1045e1aa42e585a6803f004c0d5801f06e21f9c06187ab11260a5c056816900b2007c750865b0406188c31e864f033622d400a40ad8fce1ebc3e780c301ae02b414e8127260502f63b0801e80b3057400f405786521bbc36683b4803f015c00f8045004609e40bd8013035e034408d82c5040e0e4c12883230915015e08d802300ae030c162832f01a9015e00f804500460b14197820101860e2c02b401f81c2004e0618013003e06c4238801f00b2046a056c4b1003e12ba054c5c91415028623d84dd03e501e679f873e80ab14b420384090ade03e4282924a808f03bc023403d81860144372401f818606c40d6803d003e01541ae8045050208b202ac03d035a011400f80050ec204241a1832f06421b1c7a38079054e084c1f8403d800a007c0d88109000a00f41d58055064e39fc104862313c5015619382ad1cb606b40a081370c46077c07181231c3e023409c8a5f041207ec1ef9253081d007e0c881b1072a02840d680451d2a1e84416801f135a115c02a8416803f064405081ad008a00140bd81b1072a3a5401e851b068a049419082c503d20cbc31184870152105c00f89e28153045c2a384dd0242430a050c393036206b40228379032214940b8803d091608dc002817b073a146c1d58395053a3a5423380c50f3a0d1418f89ad082e151c1ea818e80f306cc26e88a5035a011201cc4dd0a4a045c23d854702e20e7c1e593e5126e25043d586dd0f3e20ac039849d043e16e401a92bd0ee21b2200bc39f023900169528005051e00e4002801705620b243118d6b0d5203bc3678ac4807300140098333007206f2035c11f0c66039201cc005066a0ca4199831f0c7a000c1c3806b00720ec478980e48073004c00b803880d7001400b833306520c7c009833506b6047c01cc0bf0141001600b8079005a06d40e2808b002601ac1d686f527fa4c2433b80a9000a1cac2918039064a10ec1ec848f053a137419081190a221b1c11b8195105213d4197814c807302b419084f70072112c0f58440815b0e140dc84bb02c219b2054c3c9086e0d7413081dd0266148c363923f125e0682035c02d036a01ac00b8013093211c405483e2807308ac27b848e805b022c0098039015a040c0928337005900e600981bd0116004c0e982c8805b074c25a814909da427200bc017005a00e418f806b059207640a5403981e2004c04580790e561f14063802d017a005c1cd84b500720f8a05ec0bd03b900e6079843700720e3a079c86f008a1cac1e18951023203cc113830b048618dc14140f38e56098c1b9863706ed03c600b808b09ba125a05ec22b091e08ec31b8210815b004c0de402d8026005c04584b500f20e9c0da879309da082c02281030386264a00bc01700f21cac04580130f8a1fcc01688dd018e098427c853b01e60f2421b835d071e106444481730a461b1c1a740178116004c1db80f3071602f40c187f30dea00b427c8889002e484c97e80f1254a297c3268215056a0f3a03cc08b002601e401180ad035e105c08d83b701e60e2c011802d09ee0d1203cc08b002601e4056c02302360e543c581d280f3022c0118417002606bc1c9811b00f24ff4984827912e2122a03cc39702360a7424582c509ee24dc51183448027008c0d881ad07a201140b880ad154601e40e7801280f32a8c0d8803d07a206b402280f30046046c151861b09aa1a2474a879f0fee058c03c827f059101e624d806b02c201e20b1ce950f4220b4288849682c312ec14e838480f715a41ef403780f600da073c0e7171d057602c847082b713a4393415780ce0fba0a5c08d27f503b61eb80ed04ed04f61b7836d00a5040608b8a9881eb13e427d84e527d903ce72a81bc808b011407a40c785d6031a022c02301e6014c02280c315460aa2079c045027a030c022847d020208c401180f28203030c23e8101053e09bc016c3290059040623e804505720db408085b30872052c118829d1caa0c8408383ea8297030c23e93fd0203011409e40f5808a06f202bc62300ad011623e80c307421e4c0d8800f07d608c413a82930fce1eac4498ea1053e0144022848481e74ff415440c7889a131c0ba820302962252056c3b30186) (q (ReplayFast.packedGroup 6 0x420940638b5e018a029c071018501467d88fad09523e9a023d1a5235e467486d907280830fd48c340378006076a014c7250de2033a00cd18b095643aa003c5e900ae189c30d80bb0c42011400c93a9003e00540038739041a04ac08d811f010e1b2c92280b1238e038438b87090b460d241b480410052039c0168187025a00fc4db807f14ba08845d14029802a00a4034402d8642230452c817900722b9a014c50104ce42a412690b88043011400f800f072e00849bc8f33033a15346a340198bd202cc003c0450c4202ec31389108007000c081829b0116188402b92a51b3e1efc6bd4003800e006419792a50c7a000c4598677002a007c003803700ae049c028831f065200b435f85c70e1a011c09b802902c6048497a83e109fe145c0c1812d05fe0c0411c811305220da4066805300d6034455c8383149501ae53287610e7e2b0c52b8acd112210642a689d480a7014c035810103021e743d0920d0fc601bc166833f03322bc2037cb1b1e6632f2035c76100e61cfc6548b1d112215341cb915480a7034428f817d0e7d011e01686bf000e0ca4952863d006e0144023805300d6034464a837d00e501ae0298047005a1c3495286bf000e0ca418f863d003e0dbc0378b1d196201ac9bf852b0f5101be1b792a50c7a007c028807500e62d7c2a4839700dd01d66aa80738a5601e2029c047254a00b435f8007065218f400f803700a2014c3b08bc3000e007c18f8329254a00b402880370c7a1afc02380530ec201ac1cc870d0a8e2bc4037c1151166001c310805702664f940b2851700fe01b420981390306085c1b0842480d701445c5405381a214ac1be873f11222264906877b039632341e58b10808f4a9400383290c7a005400f803700a2011c029876114aa2a6427b8ad280a72b5457081e51535011e0688a8f03ca2ac2016c0070c4203bc02b80e50df600b201bc32d00334a9408485c7027d001e00c816300d6145c003862100a2015c02292a5003e22cc33b80530b92171c20a80e5011a1b6c01b87d1173a1d8402387531366152c5a440539166007c952813700a2014c97a404791421e7c9ac8aa88033001c02b862100a201bc36d801f002a22cc33b80190a76231c1e980470fa201cc03a8ad5126e295a03ac0a119cd01ce3b08753155222843cf8072808f015c4598677002a007c0228051006f03440238cca8033005400f8057018600dc00c406f803e039435f800700de01d402880150ec22aa4594803919c901d60288045254a0054068863d1cee2a72037c0e50d7e001c0378051008a4a9400a80d10c7a39dc55c406f81ca1afc0038051254a005431e89bd00de1eac0828e7716be4dfc6aa406f8f3e224c037807315c101be291873e800f0054003801f006d014e02b83c70c4208f407788b3254a0114093885b01ca008c09085f3262a28541ef809b067100de02b88b30cee01140288037008e332c5958aab0fa2014c08e8ce680a74a9402b885b0242337c08b812d0a9a4fa2023c761163e2a741cf854f0aee483444e83cb033a26cc0bd8cc2806f015c0688b29155233cc3e8836f006e1e7474740378a9e483444e83cb033a26cc0bd8ce4800f014403a8007008a023401b8053008e2e6a029cbf1014e2aaa023c0470ec22a72023c0a70ec22fa201bccbf19aa1d84669401980a24a9445981ef266a4bd438385c701c9001e02b813700ea027c0a08505017a0fec037814902da01fc3108051008a03dc04680851166011c41c831f000e00dc1258053251a034c00c8cc2806f01bc07d8247006e4cf42f8809d061e0434083813d08ca04cc3b08b28827b43b487990db2091041e08380d108ca39d455c4107827a041c0698a5681f7330c673876119c901d604f862100ae104c07d88b3030a01d409b93d2830b015c3108413082a014495288b309c24cd446a41838c422814459417b825a1b6c090411b80ae046a0bbd1f123ca12ac88340638bae180c964806282eb13c46714087810e4ea4065416b815e05a6099800e820304640804163815a01f4036416188b602444bc406980d2431a0aed16123e9054615981508033006460a415b80b237dc036414f83f240ea097c14f025e0b620a7c1c1029505368f891a1211a45448bd414b8eda1f040fe403b88ee4c0401d40018466000411a40558b961cea002c055000903d607a8004828b056c0024143828a00120a0c929000904fe0d28004805300a4002413982ee001209bc93f0009049e0fb80048243064c002411f8a32001205dc0bb0009046e4dc8004816702cc002410991c60012081c775000903ce466800481e34aac00240e983520012072c8cf0009038e34a800481c3242400240d786b2001206ac4350009031e9ff800481871a0c00240bfa5de001205ed24b000902b62a8800480fb138c00240718aa60012037c555000901b62b7800480d714c400240598a5a001202bc4e9000901160dd8004807b11642ef920a80470d7c002401f8366001200ac1b70009004e03793d2801f01f459a40058186001400f88b3002a0b2401e800f002a0e84872832d0bc206d402b8621008a003c00a801300461aac34982c5059e0c2c172830910ca211a02bc34b030e242c18a403d801e005401e83a121ca0cb437d834b030e0c540a1888e807b0054164400fa54a003c00a806b00b208140da804500ae) (ReplayFast.packedGroup 6 0x92c01292ad003643548be85e704e21cbc0f687c124e2043c0e84025800a001c07c8009205e00048e091e52346102c044910702ee009438e93d122fa057413881f8804b092c01980610b9a1c348fb85e307da202c3c4911302dd00260038005081603dc0448085011a049c0008009004a478c8df91a10bb219c497380d922f61744224889510724a64169801b02160b6c05b807a804b00240038005081603dc0448085011a049c0008025232e46f4973917700364f448f485d70ce2006406c4025800a102c04480610bb20094253816307da02fc40885a9252100960308009000e001420580f7024e00940218031005212ac12392e721cd00a62ec8089010a023401440318bb201840488015003e022404292ad028e052407e8305008e46a48b390bd095207040188984808f1764030809125ce42d48c0803109520fb409a880b0c0215e43b6404380024624973916a804b0014046802500361e5439240258bb201840048007000a102c07b808501aa023400080252312026425583ed176a202c2319271238a4d142fa86c301b100962ec8007000a102c07b8089010a023409393d1004a00a61f6881110ce00647f180da8033112444a883905a64cdc08580b68013001c07c8001205a405c812900b00c24b9c7fe93d111fe40ca003c00501ee03e40038009204e40d486d8fc8801303e407b8005000e00247e58fc500023f0400c81e31f7900669e8801b1f9e3ee403288fe8013023407c80f7000a001c004840b000200648149009202a4b9c7fd93d100363f840aa8fdb01461c7200cc08d011203e407b8005000e002400a801f008a0004030845b0006436c80c80190252050c2f3856d255a006c7ea4009884604dc23b88212572010c813903507ce3f22003c005081603dc07c8015003e0234022807f000e108c09b80c300e237dc23b88210d36002401480430006004422d8331123e498c8a885f522f1010e00184dd178100a60038137003e000c046800100fe2bbc5e084dd005100466a38d391a0a2b245a3876100710026003842301ee0014061807108ee209c433860b08ee20849d8919b20e2018401e809108b6037402380032645001e00380050816000c01b80f9002a02340049337015209a2004ca63014e099a003c005081603e400a8089011a000403f81630286083405f9337015204b401b84e104d2298c0538097183d001600280110012001c2178036800f004400280f701f2005400f8089011a01140008007000600640a1806f255a15b47ec400780863f1422c80071f99010e22d845f000e40aa00cc003176a34145648b4703b64dfc29493a480130044002840701ee03e400c8049001240747e180610086001c8114049800246cc83a80610086001c8dd4019a39641fc0308043000e476a004c08d00de0044002840701ee0054044808500924cc495680db024603f400c82e3001204ec83d904d006e019421880432106037c8424019802a0492004c01905760b8c004401980c2017487f4009812200cc0df80090ee6204c039918b00320fa2039c8210f6a00cc125847503ae116c2dd91ce809301bc00a801f0092012c039909f219a12ac22d8bb480e7055487f845b000615b2025d04102aa4132024c14702921d6c18280fd009241ec820908709520272024c0910096462c85d9165232a018422d8031038212a4024815680970244025916d219a47440e0805f04e21794018814a8097116c0b080030ada42ca008c40701ee03e400f8085000200448e991c920fa463480f91b500c20244037804b219e00c40aa9101028e05243ad830501fa45bc04981c104e21db4039404b880e03dc83e91d3000a0054044808d255a44042558bb508c6001c8eb401181f200540008011205a405c24984911fba4dc4818401181ee005400f80890002021c025908d20ee026c8218155209e05241828011013b25d4438409b800203dc0259077211a0054248812505c6424a025c08d011200d4043800501ee005400f80850002024404d804b23c646f404e910302aa4344248812505c6479a04ec14702921d6c18280fd22ee47a40e0805f0bca052a043c0150002050c03792ad013a46fa025c08d000a00540448001009646fc04392ad013b124c8614087a1f212ac5da8463000e4712025c01f011a011402581490672000c09580bb0e220094057404b811a021407b80050136024401a80d5010e02743eb887527a20bf406d8025037e001c03081c9009603f43b6878f101603741f684630bc647ea04ec091006a001c04e917b21ce10cc2558bb4813b01842f3812f21de44242318978813709bc43a800704e5021e03080f7002a007c0448085255a051c3ad82ff060a03f40748087012601cc137827300061a62049c5e70bc64602043c76d038201e68bd8075892642d2039c7c1101607f41f6917b09524602037c1270e22008a027c40d0826013c1148839126226da035d3d102424eda034c5f324a6022c049402d826e1054009840a805339ec49d4001800601a418f8045005a015c0148911011a48dc31380008053015c18f80f3017600a40a2402d863e00b4006805702560aac3ea80c8805b083439c8069008a015c078812b003e00540168bab17462bac01c8a5c80d3047c001808b063e015c03480c90006022c022891080d3011402b80ad01864cdc15589108003))) (q (ReplayFast.packedGroup 6 0x2400385230006005456e80c707a600240038523026e007400180cb02561afc013937f09ba008a013c01515a1008e3d5882b0a02128200ec045002a007c52580d11562035c26e8ab907961eac41580cb02561afc28f84a0800f04dc0048003002a2b44011801d005215340b98009018e0f6c0018423002a007c9bf847b09ba13dc09987ab0f5a1ddc25b83e107ca001c01e845b08aa1f743968f5b1cbe38140a4802711562b7c0888329157a0a340a84029801200960018015003e294a011c00900060054564401d802a0114004801b80062ad2004c15b0006002408b80530a4a027c0bf879d241a011400f8b351a360f2c09b8d0c80333444009c16b084d0026063800300b201b46fb80c107a6058c036807100120e5c29d8005000201140508e95022e0314057879d0f42143c3a080b1241a20b43ea86bf033a12840ac8f871f1e09346094009803e02845a740078012001c0028012800f015c00380050825001e00280570012001c7d6840d0b8600640418f93009a4cc403284ab01b206fc00a82d5024e006c7cd87170bde1c447d78fb10d7a16ec2f188450d5e07c440886291081006e7c980650bce4d0a00cc0570032001c004805700363e6c03385e7060a01449a1401380023e7a004c013001201fc00380570826103409385c3003e0074012801b05fe0c1417d8023007e02fc036802b276a00a2015c509082608a40e6804e80533ddc8bd88f52301009603f910501064cc49da88f51eee442c18190e6803b01fc02b8413002600240038019220a020c99893b511ea1c448854019803e052498a8137136d004e004807f000e0064207840d0026000487c401380fa007c00a803f255a000402d8ee9218646d401580810efe1a6c434916b00ee22fc08c80128033000400490f900ae46fc0af90c3002a02e2004c07f025a002402b80b4802700bc06c94450b7a1eda004c12d00fe00249da805708264cc40414009800e016c040877f2572211403f815900ae47cc3888412800f015c00a80051f4e478c206815902be440c05c90d0800b015c000808d011203e407b800508020fec0038009203247048db9079085e00d401d8477226a208c9218789257a4c640b74009800e00141fd840101ee03e400f808d0052004c838800900321aa414a850680330fec2008024802703e407b80050052001c1fd8401002640bc8108fff1f9609c400e802d00321aac0759036803b3f2c81786a920720a5444f4019810a00c40024013810a03dc0028029000e0fec2008019003a42048b9809100be09c401980130862117c8ee803123bd00ce003800508020fec07b908121be117c8ef8025805a00da00ec01901ee00140148007080200542178035007611dc411882124861a6c95e85710b7200cc02080250e5e0072012c025024a0b8c8af404181fe009488c4033806a490c95e85710f12001c002840101ee005404492ad003a024439780ab022e42da00ed0970926411200cc08901ee0014014800708020fec00a91d523e2423c00c9107255a124c86a4019a2fa09c48ea801502aa4354012814f01b1004e2178475210245cc410809100be09c49d880dc8013468c807842f231d001e04280f901ee001400c802900120fec0038401002600cc1fa801d005a00dc218803123210076354801c8067401c80684931fad004e04680f901ee001400c80290012001c1fd8401003e004c3548295003a0fd42838fbe803b0a548b2906d1d02464a009c08901f2001400c8029001200541fd8025003a16c49568007080200b40098121024a1c3401b82bb008210bc019916524e2176c9904041a00e40342489010806700cc0ea40298ed601aa004c00507f603dc07c80150112002401485af00823f247de85db092618147db885f255a1a6c17b8fb8808303e407b800507f60024014845301f2001c00280850c16218c412847708ea10b422f9001200600c6001806880533fe49738fc280130064003800508020fec07b8015003e0fd4014907f20ce176c33890572532009402580090e3900a6305800507f6001c1fa92e722e2006400a886124e24d148889299004a45d424a90b28033001c00283fb01ee03e40008019006200a41fa907525ce45a2018c041200900a68098fc108a63fda00cc00507f603dc07c808d000204e49c687d3018601b4106803701da079c001858a800f00141fd808501aa03dc07c8089011a000400390772312405c02181390bf61f4c061826f249a00dc06c80551bf5001e002801900d6006407c8015000e45ec8b38ffd21ce055485a80251abe0362012c2df0249001e00c800508020fec07b80f9011a176c0038025005246348d0870d0922469a014c5db25ce3f1c83e908d0ce2124406c93a12125009607b802525ce41f482780632129009600a918d2342124409282e3234d001e00390ef2342055485e4019800a0fec20080f7002a0224956801b0032176c003918d2342124c85e401980f245ba004c4cb2735001e003800923a6455c0a64009a5ce01d48b74007a0fa42342499042800b03dc07c801f01120214046812700020014205800700123f1c8379089211e41dc2ec8671003100260038005081603dc00f8089010a0234093800100124704012801981b2174444a80bf02c625d400c4025800a001c07c8009205e024400091c123ca468c00a80890066) (q (ReplayFast.packedGroup 4 0x1c0ed8117004204b407a8cf080030004002836f0012002c6a98133084d002e000836f003e038c0ba8427012900163a5800703b6001408f876102c6045c010812d01ea33ba002c74b000e076c00481171d2a059c3ce920d1e66007c0ba8057008a0054057800502560494098832f178100260038045003e00940b8852500123a543ce800303b6002c5ae800f0e5a047c5a78357168d002e001801f01c62c9a004c045003e000c59a4007801204dc022801f00222cc4005800701a20df402c8001084e015c00180f102d1004609b800b0012011400380d1000600443a58017015d0046001813700160024022800701a20df400f800101e60062003c137000e197400480451a1a001c32e8009008a007c59a80570266035c006873900160024022803909ba2ffc1bc800128ad002e0048045002a006a004c0030012005400f8a5300b2015c0788adf001604dc568400b89ee044409581528013001c0228015003e0024006865d01e6047c095826702220c84008800b169e07ac6348ce306462f02005c0090256001c02b865d002a1404092800b09ba434a005c009000e197400a8057023e04ac0928501001a198c002800b03ea028402b842300761374857400981e601640b1800106de011400f8003002602ba003c0570012000c00a801f14a6) (ReplayFast.packedGroup 3 0x6000400a8045156a002c56f8005023e054a002c0150002011455a80050222001c004400b800a04440008015008a2ad4004808b000f13dc5684005800a001c0008015008a2ad40958add0e56076c0048ad10c6e2b22002c001002a011455a812b15ba022c05240018012001c0228001000a002c0ed8d1b073e0f2c3d5879f10fe2fec006811d01a1002e038800703b614a402280011a0a0024002854909ba023c08d80d0800b000402280050ab63432002c001001201146828d0d1a3615340b1839f041a034408b93e9198e04b407a40018002022c0b1820d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39909 : (runProg 6 (evenMask 217) (s39909,get4 s39909 0) p39909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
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
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 39] [12] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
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
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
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
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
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
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h27 h42 h56 h64 h72 h80 h88 h100 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u106 := (R u42 Z2136 42)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39909 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,Z6966,(R u1 Z3 1)⟩,⟨Z967,Z4619,Z7844,Z967⟩,⟨(R u100 Z1854 100),(R Z5473 u103 103),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),(R Z6140 u104 104),(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3852,Z7131,(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1173,Z5104,Z1173,Z1173⟩,⟨(R u109 Z2121 109),(R Z5593 u27 27),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2808 u56 56),(R Z6370 u104 104),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4210,(R Z7354 u104 104),(R u65 Z434 65)⟩,⟨Z1394,Z5220,Z1394,Z1394⟩,⟨(R u109 Z2317 109),(R Z5726 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3043,Z6536,Z3043,Z3043⟩⟩,⟨⟨(R Z694 u16 16),(R Z4407 u56 56),(R Z7610 u104 104),(R Z694 u16 16)⟩,⟨(R u93 Z1528 93),(R Z5343 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2499 49),(R Z5982 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3352,Z6696,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,Z6995,(R u65 Z31 65)⟩,⟨Z1023,Z4687,Z1023,Z1023⟩,⟨(R Z1920 u103 103),(R Z5505 u56 56),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 (R u100 Z2671 100) 124),(R Z6188 u88 88),(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩⟩,⟨⟨Z255,Z3882,(R Z7180 u104 104),Z255⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z5130 u27 27) u103 103),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u42 Z2160 42),(R Z5626 u103 103),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R (R Z2887 u104 104) u128 128),Z6422,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R Z506 u76 76),Z4252,(R Z7503 u88 88),(R Z506 u76 76)⟩,⟨(R u12 Z1425 12),(R Z5249 u27 27),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 (R u42 Z2334 42) 45),(R Z5794 u103 103),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z6572 u104 104),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z750,Z4464,(R (R Z7660 u88 88) u104 104),Z750⟩,⟨(R u93 Z1580 93),(R (R Z5365 u20 20) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2518 113),Z6016,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3454,Z6832,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,Z7043,(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),Z4731,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1960,(R Z5530 u27 27),Z1960,Z1960⟩,⟨Z2743,Z6218,Z2743,Z2743⟩⟩,⟨⟨(R u72 Z289 72),Z4147,Z7239,(R u72 Z289 72)⟩,⟨Z1316,Z5163,Z1316,Z1316⟩,⟨Z2225,(R (R Z5655 u27 27) u103 103),Z2225,Z2225⟩,⟨(R u42 Z2952 42),(R Z6458 u88 88),(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨Z557,(R Z4292 u20 20),(R Z7531 u104 104),Z557⟩,⟨(R u29 Z1474 29),Z5283,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2385 45),(R Z5830 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3205 u128 128),(R Z6608 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4499 u27 27) u56 56),(R Z7706 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5404 u20 20) u56 56),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2550 113),Z6058,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3500,Z6890,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3794,Z7091,(R u1 Z101 1)⟩,⟨Z1140,(R Z5083 u20 20),Z1140,Z1140⟩,⟨Z1990,(R (R Z5562 u56 56) u103 103),Z1990,Z1990⟩,⟨Z2776,Z6270,Z2776,Z2776⟩⟩,⟨⟨(R Z325 u8 8),Z4182,Z7311,(R Z325 u8 8)⟩,⟨Z1348,Z5192,Z1348,Z1348⟩,⟨(R u42 (R u12 Z2255 12) 42),(R Z5693 u27 27),(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨(R Z3020 u60 60),Z6494,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u12 Z581 12),Z4336,Z7555,(R u12 Z581 12)⟩,⟨(R u93 Z1496 93),(R Z5313 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u64 Z2441 64),Z5886,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨(R u64 Z3268 64),Z6656,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z924,(R Z4540 u56 56),Z7761,Z924⟩,⟨Z1765,Z5438,Z1765,Z1765⟩,⟨(R u49 Z2588 49),Z6090,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3564,Z6923,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R Z6973 u88 88),(R u1 Z18 1)⟩,⟨Z971,(R Z4631 u103 103),Z971,Z971⟩,⟨(R u100 Z1864 100),(R Z5483 u103 103),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),Z6148,(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z3857,(R Z7137 u104 104),(R u100 (R u72 Z180 72) 100)⟩,⟨Z1191,(R Z5111 u56 56),Z1191,Z1191⟩,⟨(R u42 Z2138 42),Z5599,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2818,Z6382,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z447 65),Z4220,(R Z7373 u104 104),(R u65 Z447 65)⟩,⟨Z1401,(R Z5231 u56 56),Z1401,Z1401⟩,⟨(R u109 Z2321 109),(R Z5731 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3080 124),Z6544,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4423 u27 27),(R (R Z7635 u88 88) u104 104),(R u80 Z709 80)⟩,⟨(R u93 Z1533 93),(R (R Z5348 u20 20) u56 56),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),Z5990,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3373,Z6753,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,Z7003,(R u1 Z36 1)⟩,⟨Z1030,Z4692,Z1030,Z1030⟩,⟨Z1930,Z5512,Z1930,Z1930⟩,⟨Z2681,Z6194,Z2681,Z2681⟩⟩,⟨⟨(R Z268 u8 8),(R Z4126 u20 20),Z7204,(R Z268 u8 8)⟩,⟨(R u29 Z1261 29),(R Z5136 u27 27),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2197,(R Z5631 u103 103),Z2197,Z2197⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6430,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4262 u20 20),(R Z7507 u88 88),(R Z510 u106 106)⟩,⟨(R u124 Z1443 124),(R Z5256 u27 27),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2338 45),Z5806,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3105,Z6580,Z3105,Z3105⟩⟩,⟨⟨Z767,(R Z4470 u27 27),(R (R Z7665 u88 88) u104 104),Z767⟩,⟨(R u93 Z1590 93),(R Z5371 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,Z6024,Z2522,Z2522⟩,⟨Z3460,Z6849,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R Z7056 u88 88),(R u65 Z68 65)⟩,⟨Z1101,(R Z5061 u27 27),Z1101,Z1101⟩,⟨(R Z1971 u104 104),Z5536,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2757 u56 56),Z6238,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z293,Z4156,Z7244,Z293⟩,⟨Z1327,(R (R Z5168 u56 56) u103 103),Z1327,Z1327⟩,⟨Z2233,(R Z5661 u27 27),Z2233,Z2233⟩,⟨(R Z2968 u60 60),(R Z6466 u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4297 u20 20) u56 56),Z7535,(R Z561 u76 76)⟩,⟨(R u93 Z1484 93),(R Z5290 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),(R Z5837 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3209,(R Z6616 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4508 u27 27),(R Z7733 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5410 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),Z6066,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3528,Z6894,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R Z7099 u104 104),(R u65 Z115 65)⟩,⟨(R Z1144 u88 88),Z5088,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2001,(R Z5573 u56 56),Z2001,Z2001⟩,⟨Z2780,Z6278,Z2780,Z2780⟩⟩,⟨⟨(R u72 Z332 72),Z4186,Z7326,(R u72 Z332 72)⟩,⟨Z1352,(R (R Z5196 u20 20) u27 27),Z1352,Z1352⟩,⟨(R u124 (R u100 Z2285 100) 124),(R (R Z5698 u27 27) u56 56),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨(R (R Z3024 u27 27) u60 60),(R Z6502 u104 104),(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4354 u56 56),Z7578,(R (R u12 Z588 12) u16 16)⟩,⟨Z1500,(R Z5322 u20 20),Z1500,Z1500⟩,⟨(R Z2457 u16 16),Z5942,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3318,Z6664,Z3318,Z3318⟩⟩,⟨⟨Z928,Z4551,(R Z7774 u104 104),Z928⟩,⟨(R Z1787 u36 36),(R Z5443 u27 27),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2602 113),Z6106,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3589,Z6949,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R Z6979 u88 88),(R u65 Z22 65)⟩,⟨Z983,(R Z4643 u103 103),Z983,Z983⟩,⟨(R u100 Z1868 100),Z5494,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u124 (R u100 Z2662 100) 124),Z6156,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3873,(R Z7148 u104 104),(R u1 Z195 1)⟩,⟨(R Z1195 u88 88),(R Z5119 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u42 Z2150 42),(R Z5604 u56 56),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2831,(R Z6404 u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z4232,Z7491,(R u42 (R u12 Z463 12) 42)⟩,⟨Z1406,Z5236,Z1406,Z1406⟩,⟨(R u109 Z2325 109),Z5742,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3087 124),Z6552,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u80 Z713 80),Z4428,(R Z7647 u88 88),(R u80 Z713 80)⟩,⟨Z1552,(R (R Z5354 u20 20) u27 27),Z1552,Z1552⟩,⟨(R u113 Z2510 113),(R Z5998 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3385,Z6768,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,(R Z7013 u104 104),(R u1 Z40 1)⟩,⟨(R Z1038 u88 88),Z4703,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1940,Z5519,Z1940,Z1940⟩,⟨(R u113 Z2713 113),(R Z6202 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z276 72),Z4135,Z7213,(R u72 Z276 72)⟩,⟨(R u93 Z1287 93),Z5142,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2205,Z5642,Z2205,Z2205⟩,⟨(R u49 Z2907 49),Z6438,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z517 12),(R Z4270 u20 20),Z7513,(R u12 Z517 12)⟩,⟨Z1450,Z5262,Z1450,Z1450⟩,⟨(R u109 Z2359 109),(R Z5812 u56 56),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6588,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4482 u27 27) u103 103),(R Z7680 u88 88),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1594 93),(R Z5388 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2526 49),Z6036,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3465,(R Z6861 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z87,Z3762,Z7082,Z87⟩,⟨Z1111,Z5068,Z1111,Z1111⟩,⟨Z1975,Z5541,Z1975,Z1975⟩,⟨Z2768,Z6254,Z2768,Z2768⟩⟩,⟨⟨Z315,Z4166,(R Z7257 u104 104),Z315⟩,⟨Z1333,(R Z5179 u56 56),Z1333,Z1333⟩,⟨Z2238,(R (R Z5676 u27 27) u56 56),Z2238,Z2238⟩,⟨(R u124 Z2983 124),(R Z6474 u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4308 u20 20),(R Z7541 u104 104),(R u12 Z567 12)⟩,⟨(R u93 Z1488 93),Z5301,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),(R Z5858 u56 56),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3229,Z6630,Z3229,Z3229⟩⟩,⟨⟨(R Z904 u20 20),(R Z4523 u103 103),Z7739,(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5417 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),Z6074,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3542,Z6901,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3816,(R Z7112 u88 88),(R u65 Z125 65)⟩,⟨Z1154,Z5093,Z1154,Z1154⟩,⟨(R (R Z2052 u8 8) u36 36),Z5579,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2784,(R Z6354 u88 88),Z2784,Z2784⟩⟩,⟨⟨(R Z352 u103 103),Z4194,(R Z7336 u88 88),(R Z352 u103 103)⟩,⟨Z1356,(R Z5206 u20 20),Z1356,Z1356⟩,⟨(R u45 Z2306 45),(R (R Z5704 u27 27) u56 56),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3030 124),Z6512,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4379,Z7590,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1504 29),(R (R Z5328 u20 20) u27 27),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2490 49),Z5960,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3326,Z6678,Z3326,Z3326⟩⟩,⟨⟨Z932,Z4599,(R Z7797 u104 104),Z932⟩,⟨(R u100 Z1799 100),(R Z5453 u27 27),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2612 113),Z6120,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3596,Z6953,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,Z6986,(R u65 Z26 65)⟩,⟨Z988,Z4675,Z988,Z988⟩,⟨(R u45 Z1873 45),(R Z5499 u56 56),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u100 Z2666 100),Z6178,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3878,Z7154,(R u65 Z227 65)⟩,⟨(R Z1199 u88 88),Z5125,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u42 Z2156 42),Z5620,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z2837 u103 103),Z6414,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z4246,Z7495,(R u42 (R u12 Z475 12) 42)⟩,⟨Z1410,(R Z5243 u56 56),Z1410,Z1410⟩,⟨(R u45 (R u42 Z2330 42) 45),(R Z5748 u56 56),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨(R u124 Z3094 124),Z6560,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4451,(R Z7653 u88 88),(R Z745 u16 16)⟩,⟨(R u29 Z1557 29),(R (R (R Z5359 u20 20) u27 27) u56 56),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),Z6008,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3434,(R Z6798 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,Z7023,(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),(R Z4716 u56 56),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1948,(R (R Z5524 u27 27) u103 103),Z1948,Z1948⟩,⟨(R u113 Z2726 113),Z6210,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4142 u27 27),(R Z7227 u88 88),(R u72 Z285 72)⟩,⟨Z1304,Z5147,Z1304,Z1304⟩,⟨Z2212,(R Z5648 u56 56),Z2212,Z2212⟩,⟨(R u113 Z2933 113),(R Z6450 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z551,(R (R Z4281 u20 20) u103 103),(R Z7523 u104 104),Z551⟩,⟨(R Z1460 u76 76),Z5267,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R Z2381 u106 106),(R (R Z5824 u56 56) u103 103),(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3158,Z6596,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z819 80),(R Z4492 u27 27),Z7692,(R u80 Z819 80)⟩,⟨(R u64 Z1624 64),(R (R (R Z5393 u20 20) u56 56) u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2530 49),Z6050,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3491,Z6885,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,Z7086,(R u1 Z91 1)⟩,⟨Z1120,(R Z5075 u20 20),Z1120,Z1120⟩,⟨Z1983,(R Z5555 u56 56),Z1983,Z1983⟩,⟨Z2772,(R Z6261 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R Z321 u8 8),Z4171,Z7285,(R Z321 u8 8)⟩,⟨Z1343,Z5185,Z1343,Z1343⟩,⟨Z2242,(R (R Z5682 u27 27) u103 103),Z2242,Z2242⟩,⟨(R Z2997 u106 106),(R Z6482 u88 88),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u12 Z574 12),Z4316,Z7546,(R u12 Z574 12)⟩,⟨(R u93 Z1492 93),Z5306,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),(R Z5865 u56 56),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3260 u128 128),Z6638,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z920,Z4532,Z7748,Z920⟩,⟨(R Z1735 u36 36),(R Z5423 u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2578 49),Z6082,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3550,Z6906,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,Z7122,(R u65 Z129 65)⟩,⟨Z1169,(R Z5098 u56 56),Z1169,Z1169⟩,⟨Z2083,Z5586,Z2083,Z2083⟩,⟨Z2801,Z6365,Z2801,Z2801⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4202,(R Z7345 u104 104),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1388,Z5211,Z1388,Z1388⟩,⟨(R u109 Z2313 109),Z5720,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3034 124),Z6520,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4390 u103 103),Z7598,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z5336 u20 20) u56 56),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2494 49),Z5968,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3335,Z6683,Z3335,Z3335⟩⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R Z4607 u56 56),(R Z7810 u104 104),(R (R Z957 u20 20) u27 27)⟩,⟨(R u100 Z1847 100),Z5459,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2616 113),Z6132,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3618,Z6961,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,Z6967,(R u1 Z4 1)⟩,⟨Z968,Z4620,Z7846,Z968⟩,⟨(R u100 Z1858 100),Z5476,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6142,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u72 Z173 72),Z3854,Z7132,(R u72 Z173 72)⟩,⟨Z1174,(R Z5107 u103 103),Z1174,Z1174⟩,⟨(R u109 Z2122 109),(R (R Z5594 u27 27) u56 56),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2810 u56 56),(R Z6372 u104 104),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4211,(R Z7362 u104 104),(R u65 Z440 65)⟩,⟨Z1395,Z5221,Z1395,Z1395⟩,⟨(R u109 Z2318 109),(R Z5727 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3044,(R Z6538 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R Z695 u16 16),(R Z4408 u56 56),Z7612,(R Z695 u16 16)⟩,⟨(R u93 Z1530 93),(R (R Z5344 u20 20) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2502 49),(R Z5984 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3353,Z6704,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,Z6997,(R u65 Z32 65)⟩,⟨Z1024,Z4688,Z1024,Z1024⟩,⟨Z1924,Z5508,Z1924,Z1924⟩,⟨(R u124 Z2672 124),Z6190,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z265,Z3885,Z7181,Z265⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z5132 u27 27),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u42 Z2161 42),(R Z5627 u103 103),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6424,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4254 u20 20),(R (R Z7504 u88 88) u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R (R Z1435 u20 20) u27 27) u60 60),(R (R Z5250 u27 27) u103 103),(R (R (R Z1435 u20 20) u27 27) u60 60),(R (R (R Z1435 u20 20) u27 27) u60 60)⟩,⟨(R u45 (R u42 Z2335 42) 45),(R Z5795 u103 103),(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨(R u124 Z3102 124),Z6574,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u80 Z755 80),Z4466,(R (R Z7661 u88 88) u104 104),(R u80 Z755 80)⟩,⟨(R u93 Z1581 93),(R Z5367 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),Z6018,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3455,Z6841,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3738,(R Z7045 u104 104),(R u65 Z65 65)⟩,⟨Z1091,Z4732,Z1091,Z1091⟩,⟨Z1967,(R Z5531 u27 27),Z1967,Z1967⟩,⟨Z2754,Z6220,Z2754,Z2754⟩⟩,⟨⟨Z290,Z4148,(R Z7240 u104 104),Z290⟩,⟨Z1321,Z5164,Z1321,Z1321⟩,⟨Z2229,(R Z5657 u27 27),Z2229,Z2229⟩,⟨Z2953,(R Z6460 u88 88),Z2953,Z2953⟩⟩,⟨⟨Z558,(R Z4294 u20 20),Z7532,Z558⟩,⟨(R u29 Z1476 29),Z5284,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2386 45),(R Z5831 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3206 u128 128),(R Z6610 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4500 u27 27) u56 56),(R Z7707 u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5406 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),Z6060,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3501,Z6891,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3795,Z7092,(R u1 Z102 1)⟩,⟨Z1141,(R (R Z5084 u20 20) u56 56),Z1141,Z1141⟩,⟨Z1996,(R Z5564 u103 103),Z1996,Z1996⟩,⟨Z2777,Z6272,Z2777,Z2777⟩⟩,⟨⟨(R u72 Z328 72),Z4183,(R Z7312 u104 104),(R u72 Z328 72)⟩,⟨Z1349,(R Z5193 u20 20),Z1349,Z1349⟩,⟨(R u100 Z2273 100),(R (R Z5694 u27 27) u56 56),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R Z3021 u27 27) u60 60),Z6496,(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4338 u103 103),Z7559,(R u12 Z585 12)⟩,⟨(R u93 Z1497 93),(R Z5318 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u64 Z2443 64),(R Z5922 u104 104),(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨(R u64 Z3274 64),Z6658,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z925,Z4546,(R Z7769 u104 104),Z925⟩,⟨Z1782,(R Z5439 u56 56),Z1782,Z1782⟩,⟨(R u49 Z2589 49),Z6092,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3566,Z6946,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R (R Z6974 u88 88) u104 104),(R u65 Z19 65)⟩,⟨Z972,(R (R Z4635 u56 56) u103 103),Z972,Z972⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R Z5484 u56 56) u103 103),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z6150,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u100 Z183 100),Z3861,Z7138,(R u100 Z183 100)⟩,⟨Z1192,Z5114,Z1192,Z1192⟩,⟨(R u42 Z2144 42),(R Z5600 u103 103),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z2820,Z6386,Z2820,Z2820⟩⟩,⟨⟨Z455,(R Z4223 u103 103),(R Z7375 u104 104),Z455⟩,⟨Z1402,Z5233,Z1402,Z1402⟩,⟨(R u109 Z2322 109),Z5738,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3081 124),Z6546,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4424 u27 27),(R Z7643 u88 88),(R u80 Z710 80)⟩,⟨(R u93 Z1534 93),(R Z5350 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),Z5992,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3375,(R Z6756 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,Z7005,(R u1 Z37 1)⟩,⟨Z1031,(R Z4694 u56 56),Z1031,Z1031⟩,⟨Z1931,Z5515,Z1931,Z1931⟩,⟨(R u49 Z2682 49),Z6196,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4128 u20 20),Z7206,(R Z269 u8 8)⟩,⟨(R Z1278 u27 27),(R Z5137 u27 27),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2198,Z5638,Z2198,Z2198⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6432,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4264 u20 20),(R Z7508 u88 88),(R (R Z511 u76 76) u106 106)⟩,⟨Z1444,(R Z5257 u27 27),Z1444,Z1444⟩,⟨(R u45 Z2339 45),(R Z5807 u56 56),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6582,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z776,(R Z4471 u27 27),(R Z7668 u88 88),Z776⟩,⟨(R u93 Z1591 93),(R Z5372 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2523 49),Z6030,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3462,Z6850,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,Z7057,(R u65 Z69 65)⟩,⟨Z1107,Z5062,Z1107,Z1107⟩,⟨(R Z1972 u104 104),Z5537,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2762,Z6242,Z2762,Z2762⟩⟩,⟨⟨Z298,(R Z4158 u103 103),Z7245,Z298⟩,⟨Z1328,(R Z5170 u103 103),Z1328,Z1328⟩,⟨Z2235,(R Z5662 u27 27),Z2235,Z2235⟩,⟨(R u124 Z2973 124),(R Z6468 u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4300 u20 20) u56 56),Z7537,(R Z562 u76 76)⟩,⟨(R u93 Z1485 93),(R Z5291 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2396 45),(R Z5853 u56 56),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3211,(R Z6620 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4510 u27 27),Z7734,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5411 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),Z6068,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3531,Z6895,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3803,Z7103,(R u65 Z116 65)⟩,⟨(R Z1145 u88 88),Z5089,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2003,Z5575,Z2003,Z2003⟩,⟨Z2781,Z6280,Z2781,Z2781⟩⟩,⟨⟨(R u72 Z334 72),Z4187,(R Z7333 u88 88),(R u72 Z334 72)⟩,⟨Z1353,(R Z5197 u20 20),Z1353,Z1353⟩,⟨(R u45 Z2298 45),(R Z5700 u27 27),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3026 124),(R Z6504 u104 104),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4367,(R Z7580 u104 104),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5323 u20 20) u56 56),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2468 80),Z5954,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3319,Z6668,Z3319,Z3319⟩⟩,⟨⟨Z929,Z4552,Z7776,Z929⟩,⟨(R Z1788 u36 36),(R Z5449 u27 27),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2603 113),Z6114,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3591,Z6950,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,Z6982,(R u65 Z23 65)⟩,⟨Z984,(R Z4644 u103 103),Z984,Z984⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z5495 u56 56),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u124 Z2663 124),Z6162,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u1 Z201 1),Z3874,(R Z7149 u104 104),(R u1 Z201 1)⟩,⟨(R Z1196 u88 88),Z5121,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u42 Z2151 42),Z5606,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z2834 u103 103),Z6408,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u42 Z466 42),Z4235,Z7492,(R u42 Z466 42)⟩,⟨Z1407,(R Z5239 u103 103),Z1407,Z1407⟩,⟨(R u109 Z2326 109),(R Z5743 u56 56),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3088 124),Z6554,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z722,Z4436,(R Z7648 u88 88),Z722⟩,⟨Z1553,(R (R (R Z5355 u20 20) u27 27) u103 103),Z1553,Z1553⟩,⟨(R u113 Z2511 113),(R Z6000 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3386,(R Z6771 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,(R Z7014 u104 104),(R u1 Z41 1)⟩,⟨(R Z1040 u88 88),Z4707,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1941,Z5520,Z1941,Z1941⟩,⟨(R u113 Z2714 113),(R Z6204 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4136,Z7217,(R u72 Z277 72)⟩,⟨(R u93 Z1292 93),Z5143,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2209,(R Z5643 u56 56),Z2209,Z2209⟩,⟨(R u113 Z2921 113),Z6440,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4272 u20 20),(R Z7514 u104 104),(R u12 Z519 12)⟩,⟨(R u124 Z1452 124),Z5263,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2363 109),(R Z5813 u56 56),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6590,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4484 u27 27) u103 103),Z7688,(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1595 93),(R Z5389 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2527 49),Z6038,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3467,Z6863,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3763,(R Z7083 u88 88),Z88⟩,⟨Z1114,(R Z5069 u56 56),Z1114,Z1114⟩,⟨(R Z1976 u104 104),(R Z5551 u103 103),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2769,Z6256,Z2769,Z2769⟩⟩,⟨⟨Z317,Z4167,(R Z7265 u104 104),Z317⟩,⟨Z1335,Z5181,Z1335,Z1335⟩,⟨Z2239,(R Z5678 u27 27),Z2239,Z2239⟩,⟨(R u124 Z2985 124),(R Z6476 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4310 u20 20),(R Z7542 u104 104),(R u12 Z568 12)⟩,⟨(R u93 Z1489 93),Z5302,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),(R Z5859 u56 56),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3237,Z6632,Z3237,Z3237⟩⟩,⟨⟨(R Z906 u20 20),(R Z4524 u103 103),(R Z7741 u104 104),(R Z906 u20 20)⟩,⟨Z1712,Z5418,Z1712,Z1712⟩,⟨Z2575,Z6076,Z2575,Z2575⟩,⟨Z3545,Z6903,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3818,(R Z7114 u88 88),(R u65 Z126 65)⟩,⟨Z1155,(R Z5094 u103 103),Z1155,Z1155⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),Z5580,(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,⟨Z2785,(R Z6356 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u72 Z380 72),Z4195,(R Z7337 u88 88),(R u72 Z380 72)⟩,⟨Z1357,(R Z5207 u20 20),Z1357,Z1357⟩,⟨(R u45 Z2307 45),(R Z5707 u27 27),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z3031 124),Z6514,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4380,Z7591,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),(R Z5331 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2491 49),Z5962,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3327,Z6680,Z3327,Z3327⟩⟩,⟨⟨Z933,Z4600,(R Z7801 u104 104),Z933⟩,⟨(R u100 Z1800 100),Z5455,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2613 113),(R Z6122 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3613,Z6956,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,Z6987,(R u65 Z27 65)⟩,⟨Z1017,(R Z4678 u56 56),Z1017,Z1017⟩,⟨(R u109 Z1905 109),Z5501,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 (R u100 Z2668 100) 124),Z6182,(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3879,Z7165,(R u65 Z232 65)⟩,⟨Z1200,Z5126,Z1200,Z1200⟩,⟨(R u42 Z2157 42),(R Z5621 u56 56),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R Z2838 u103 103),Z6416,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u42 Z478 42),Z4247,Z7497,(R u42 Z478 42)⟩,⟨Z1411,Z5245,Z1411,Z1411⟩,⟨(R u45 Z2331 45),(R Z5749 u56 56),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3098 124),Z6562,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4455 u56 56),(R Z7654 u88 88),(R Z746 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5361 u20 20) u27 27),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),Z6010,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3437,(R Z6810 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,Z7029,(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),(R Z4718 u56 56),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1949,(R Z5526 u27 27),Z1949,Z1949⟩,⟨Z2731,Z6212,Z2731,Z2731⟩⟩,⟨⟨(R u72 Z286 72),(R Z4143 u27 27),(R Z7228 u88 88),(R u72 Z286 72)⟩,⟨Z1307,Z5159,Z1307,Z1307⟩,⟨Z2215,(R Z5649 u56 56),Z2215,Z2215⟩,⟨(R u113 Z2934 113),(R Z6452 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z554,(R (R Z4282 u20 20) u103 103),Z7524,Z554⟩,⟨(R u29 Z1468 29),(R Z5277 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,(R Z5826 u103 103),Z2382,Z2382⟩,⟨(R u64 Z3169 64),(R Z6602 u104 104),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4494 u27 27),Z7693,(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1627 u16 16),(R (R Z5395 u20 20) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2531 49),Z6052,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3495,Z6887,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R Z7087 u104 104),(R u1 Z92 1)⟩,⟨Z1128,(R (R Z5076 u20 20) u27 27),Z1128,Z1128⟩,⟨Z1984,Z5557,Z1984,Z1984⟩,⟨Z2773,(R Z6262 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R Z322 u8 8),(R Z4174 u56 56),Z7307,(R Z322 u8 8)⟩,⟨Z1344,Z5186,Z1344,Z1344⟩,⟨(R u42 Z2243 42),(R (R (R Z5683 u27 27) u56 56) u103 103),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z2999,(R Z6484 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z575 12),Z4319,Z7550,(R u12 Z575 12)⟩,⟨(R u93 Z1493 93),(R Z5308 u56 56),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2424 109),Z5868,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3261 u128 128),Z6639,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z921,Z4535,Z7750,Z921⟩,⟨(R u100 Z1750 100),(R Z5431 u27 27),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2579 49),Z6084,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3560,Z6908,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3843,Z7128,(R u65 Z130 65)⟩,⟨Z1170,Z5100,Z1170,Z1170⟩,⟨(R u45 (R u42 Z2084 42) 45),(R Z5587 u27 27),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z2802,Z6366,Z2802,Z2802⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4204,Z7346,(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1389,Z5213,Z1389,Z1389⟩,⟨(R u109 Z2314 109),(R Z5721 u56 56),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3035 124),Z6524,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4392 u103 103),(R Z7605 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),(R Z5339 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2496 49),Z5974,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3337,Z6684,Z3337,Z3337⟩⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R Z4608 u56 56),(R Z7813 u104 104),(R (R Z958 u20 20) u27 27)⟩,⟨(R u100 Z1848 100),(R Z5460 u56 56),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2617 113),Z6134,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3619,Z6962,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R Z6971 u88 88),(R u1 Z8 1)⟩,⟨Z969,(R Z4626 u103 103),Z969,Z969⟩,⟨(R u100 Z1859 100),(R Z5477 u56 56),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),Z6143,(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z3855,Z7133,(R u100 (R u72 Z174 72) 100)⟩,⟨Z1186,Z5109,Z1186,Z1186⟩,⟨(R u109 Z2128 109),(R Z5596 u27 27),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2815,Z6374,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z441 65),Z4212,(R Z7370 u104 104),(R u65 Z441 65)⟩,⟨Z1396,Z5224,Z1396,Z1396⟩,⟨(R u109 Z2319 109),(R (R Z5728 u56 56) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3045,(R Z6540 u104 104),Z3045,Z3045⟩⟩,⟨⟨Z696,Z4415,Z7625,Z696⟩,⟨(R u93 Z1531 93),(R Z5346 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2503 49),Z5986,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3357,Z6748,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R Z7001 u104 104),(R u65 Z34 65)⟩,⟨Z1025,Z4690,Z1025,Z1025⟩,⟨Z1925,(R Z5509 u27 27),Z1925,Z1925⟩,⟨(R u100 Z2673 100),Z6192,(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨Z266,Z4122,Z7202,Z266⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z5133 u27 27),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u42 Z2162 42),(R (R Z5628 u56 56) u103 103),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6426,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4256 u20 20),(R Z7505 u88 88),(R (R Z508 u76 76) u106 106)⟩,⟨Z1440,(R Z5253 u27 27),Z1440,Z1440⟩,⟨(R u45 (R u42 Z2336 42) 45),(R Z5803 u56 56),(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6576,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u80 Z756 80),Z4467,(R (R Z7663 u88 88) u104 104),(R u80 Z756 80)⟩,⟨(R u93 Z1582 93),(R Z5368 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2520 113),Z6020,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3456,Z6842,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,Z7047,(R u65 Z66 65)⟩,⟨Z1095,(R Z5057 u20 20),Z1095,Z1095⟩,⟨Z1968,Z5533,Z1968,Z1968⟩,⟨(R Z2755 u56 56),Z6224,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z291,Z4154,Z7241,Z291⟩,⟨Z1322,(R Z5166 u103 103),Z1322,Z1322⟩,⟨Z2230,(R Z5658 u27 27),Z2230,Z2230⟩,⟨Z2964,(R (R Z6462 u88 88) u104 104),Z2964,Z2964⟩⟩,⟨⟨(R Z559 u76 76),(R Z4295 u20 20),Z7533,(R Z559 u76 76)⟩,⟨(R u29 Z1477 29),(R Z5286 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2393 45),(R (R Z5833 u56 56) u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3207 u128 128),(R Z6612 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4506 u27 27),(R Z7708 u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5407 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),Z6062,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3505,Z6892,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3797,Z7093,(R u1 Z103 1)⟩,⟨(R Z1142 u88 88),(R Z5086 u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1998,(R Z5565 u103 103),Z1998,Z1998⟩,⟨Z2778,Z6274,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z329 72),Z4184,Z7314,(R u72 Z329 72)⟩,⟨Z1350,(R Z5194 u20 20),Z1350,Z1350⟩,⟨(R u124 Z2274 124),(R Z5696 u27 27),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R Z3022 u27 27) u60 60),Z6498,(R (R Z3022 u27 27) u60 60),(R (R Z3022 u27 27) u60 60)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4340 u103 103),(R Z7568 u88 88),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z5319 u20 20) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u64 Z2449 64),Z5935,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u64 Z3280 64),Z6660,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z926,Z4547,(R Z7770 u104 104),Z926⟩,⟨Z1783,Z5441,Z1783,Z1783⟩,⟨(R u49 Z2590 49),Z6094,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3569,(R Z6947 u88 88),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R Z6975 u88 88),(R u65 Z20 65)⟩,⟨Z979,(R (R Z4636 u56 56) u103 103),Z979,Z979⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5486 u103 103),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u124 Z2659 124),Z6152,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u100 (R u72 Z186 72) 100),Z3866,(R Z7145 u104 104),(R u100 (R u72 Z186 72) 100)⟩,⟨Z1193,(R Z5115 u27 27),Z1193,Z1193⟩,⟨(R u42 Z2145 42),Z5602,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2822,Z6394,Z2822,Z2822⟩⟩,⟨⟨Z459,Z4230,Z7390,Z459⟩,⟨Z1403,Z5234,Z1403,Z1403⟩,⟨(R u109 Z2323 109),(R Z5739 u56 56),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3082 124),Z6548,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u80 Z711 80),Z4426,(R (R Z7644 u88 88) u104 104),(R u80 Z711 80)⟩,⟨(R u93 Z1535 93),(R Z5351 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),Z5994,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3382,Z6757,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R Z7009 u104 104),(R u1 Z38 1)⟩,⟨(R Z1036 u88 88),(R Z4695 u56 56),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1936,Z5516,Z1936,Z1936⟩,⟨Z2705,Z6198,Z2705,Z2705⟩⟩,⟨⟨(R Z270 u8 8),Z4132,(R Z7207 u104 104),(R Z270 u8 8)⟩,⟨(R u93 Z1281 93),Z5139,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2199,(R Z5639 u56 56),Z2199,Z2199⟩,⟨Z2893,Z6434,Z2893,Z2893⟩⟩,⟨⟨Z512,(R (R Z4266 u20 20) u27 27),(R Z7509 u88 88),Z512⟩,⟨(R u124 Z1446 124),Z5259,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2357 109),Z5809,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6584,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4472 u27 27),(R Z7671 u88 88),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1592 93),(R Z5385 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2524 49),Z6032,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3463,(R Z6856 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,Z7058,(R u65 Z70 65)⟩,⟨Z1108,(R Z5065 u103 103),Z1108,Z1108⟩,⟨(R Z1973 u104 104),(R Z5538 u56 56),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2763,Z6244,Z2763,Z2763⟩⟩,⟨⟨Z300,(R Z4159 u103 103),Z7248,Z300⟩,⟨Z1330,(R Z5171 u103 103),Z1330,Z1330⟩,⟨Z2236,(R Z5674 u27 27),Z2236,Z2236⟩,⟨(R u124 Z2976 124),(R Z6470 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4306 u20 20),(R Z7539 u104 104),(R Z563 u76 76)⟩,⟨(R u93 Z1486 93),Z5298,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2397 45),Z5855,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3216 64),(R Z6622 u104 104),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4520,Z7735,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5413 u20 20) u56 56),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6070 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3536,Z6897,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3811,(R Z7108 u88 88),(R u65 Z117 65)⟩,⟨(R Z1147 u88 88),(R Z5090 u27 27),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2032,Z5576,Z2032,Z2032⟩,⟨Z2782,Z6282,Z2782,Z2782⟩⟩,⟨⟨Z340,Z4188,(R Z7334 u88 88),Z340⟩,⟨Z1354,(R Z5203 u20 20),Z1354,Z1354⟩,⟨(R u45 Z2299 45),(R Z5701 u27 27),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3028 124),Z6506,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4374 u27 27),Z7588,(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1502 29),(R Z5325 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2474 80),Z5956,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3320,Z6674,Z3320,Z3320⟩⟩,⟨⟨Z930,(R Z4590 u103 103),Z7778,Z930⟩,⟨(R Z1789 u36 36),(R (R Z5450 u27 27) u56 56),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2604 113),Z6116,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3594,(R Z6951 u104 104),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,Z6983,(R u65 Z24 65)⟩,⟨Z985,(R Z4647 u103 103),Z985,Z985⟩,⟨(R (R u100 Z1870 100) u104 104),Z5497,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u100 Z2664 100),Z6170,(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R Z7150 u104 104),(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),Z5122,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u42 Z2152 42),Z5607,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z2835,Z6410,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z471 12),(R Z4238 u56 56),(R Z7493 u104 104),(R u12 Z471 12)⟩,⟨Z1408,Z5241,Z1408,Z1408⟩,⟨(R u109 Z2328 109),Z5745,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3092 124),Z6556,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z724,Z4446,(R Z7650 u88 88),Z724⟩,⟨(R u29 Z1555 29),(R (R Z5357 u20 20) u27 27),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),Z6002,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3425,Z6772,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,Z7016,(R u1 Z42 1)⟩,⟨(R Z1041 u88 88),(R Z4714 u56 56),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1943,(R Z5521 u27 27),Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z6206,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z281,Z4138,(R Z7219 u104 104),Z281⟩,⟨(R u93 Z1293 93),(R Z5144 u56 56),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2210,Z5645,Z2210,Z2210⟩,⟨(R u113 Z2927 113),Z6442,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z538 u27 27),(R Z4278 u20 20),Z7516,(R Z538 u27 27)⟩,⟨(R u124 Z1454 124),(R Z5264 u56 56),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2364 109),Z5816,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6592,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4490 u27 27),(R Z7689 u104 104),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1604,(R (R Z5391 u20 20) u103 103),Z1604,Z1604⟩,⟨(R u49 Z2528 49),Z6040,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3488,Z6876,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,Z7084,(R u1 Z89 1)⟩,⟨Z1116,Z5071,Z1116,Z1116⟩,⟨Z1978,Z5553,Z1978,Z1978⟩,⟨Z2770,Z6258,Z2770,Z2770⟩⟩,⟨⟨Z318,Z4168,(R Z7266 u104 104),Z318⟩,⟨Z1336,Z5182,Z1336,Z1336⟩,⟨Z2240,(R Z5679 u27 27),Z2240,Z2240⟩,⟨(R u124 Z2987 124),(R Z6478 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4312 u20 20),(R Z7543 u104 104),(R u12 Z569 12)⟩,⟨(R u93 Z1490 93),(R Z5303 u56 56),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),Z5862,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3258 u128 128),Z6634,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z907 u20 20),Z4530,(R Z7742 u104 104),(R Z907 u20 20)⟩,⟨(R u42 Z1729 42),Z5420,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u49 Z2576 49),Z6078,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3546,Z6904,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3821,Z7118,(R u65 Z127 65)⟩,⟨Z1158,Z5096,Z1158,Z1158⟩,⟨(R (R (R Z2055 u8 8) u36 36) u56 56),(R Z5582 u56 56),(R (R (R Z2055 u8 8) u36 36) u56 56),(R (R (R Z2055 u8 8) u36 36) u56 56)⟩,⟨Z2786,Z6358,Z2786,Z2786⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4196,(R Z7341 u88 88),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1358,Z5209,Z1358,Z1358⟩,⟨(R u45 Z2308 45),(R Z5717 u103 103),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3032 124),Z6516,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4386,Z7594,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z5332 u20 20) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2492 49),Z5964,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3328,Z6681,Z3328,Z3328⟩⟩,⟨⟨Z934,Z4603,(R Z7805 u104 104),Z934⟩,⟨(R Z1817 u103 103),(R Z5456 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),Z6126,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3614,Z6957,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,Z6992,(R u65 Z28 65)⟩,⟨Z1018,(R Z4679 u56 56),Z1018,Z1018⟩,⟨(R u109 Z1906 109),Z5502,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2669 124),Z6184,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z244,Z3880,Z7177,Z244⟩,⟨Z1203,(R Z5127 u27 27),Z1203,Z1203⟩,⟨(R u42 Z2158 42),Z5623,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R Z2839 u103 103),(R Z6418 u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z491,Z4248,(R Z7501 u88 88),Z491⟩,⟨Z1412,Z5246,Z1412,Z1412⟩,⟨(R u45 Z2332 45),Z5752,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6564,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4462,(R Z7656 u88 88),(R Z747 u16 16)⟩,⟨(R u29 Z1568 29),(R (R Z5362 u20 20) u27 27),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),Z6012,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3451,(R Z6824 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,Z7039,(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),(R Z4719 u56 56),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1956,(R Z5527 u27 27),Z1956,Z1956⟩,⟨Z2734,Z6214,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z287 72),(R Z4144 u27 27),(R (R Z7230 u88 88) u104 104),(R u72 Z287 72)⟩,⟨Z1309,Z5160,Z1309,Z1309⟩,⟨Z2223,Z5652,Z2223,Z2223⟩,⟨Z2942,(R Z6454 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z555,(R (R Z4284 u20 20) u103 103),Z7525,Z555⟩,⟨(R u29 Z1472 29),Z5279,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2383 45),(R Z5827 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3176,(R Z6604 u104 104),Z3176,Z3176⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4495 u27 27),(R Z7697 u104 104),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u80 Z1638 80),(R (R Z5396 u20 20) u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2532 49),(R Z6054 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3496,Z6888,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3774,Z7088,(R u1 Z99 1)⟩,⟨Z1138,(R Z5077 u20 20),Z1138,Z1138⟩,⟨Z1986,Z5558,Z1986,Z1986⟩,⟨Z2774,(R Z6264 u104 104),Z2774,Z2774⟩⟩,⟨⟨(R Z323 u8 8),(R Z4175 u56 56),(R Z7308 u88 88),(R Z323 u8 8)⟩,⟨Z1345,(R Z5188 u56 56),Z1345,Z1345⟩,⟨(R u42 (R u12 Z2246 12) 42),(R (R Z5685 u27 27) u103 103),(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨Z3011,(R Z6486 u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z579 12),Z4328,Z7553,(R u12 Z579 12)⟩,⟨(R u93 Z1494 93),(R Z5309 u56 56),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2433 u103 103),(R Z5871 u56 56),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3263,Z6640,Z3263,Z3263⟩⟩,⟨⟨Z922,(R Z4538 u56 56),Z7754,Z922⟩,⟨(R u100 Z1751 100),Z5432,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2586 49),Z6086,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3561,(R Z6909 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z139,Z3848,(R Z7129 u104 104),Z139⟩,⟨Z1171,Z5101,Z1171,Z1171⟩,⟨(R u45 (R u42 Z2089 42) 45),(R Z5589 u27 27),(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,⟨Z2805,Z6367,Z2805,Z2805⟩⟩,⟨⟨Z406,(R Z4206 u27 27),Z7347,Z406⟩,⟨Z1391,Z5217,Z1391,Z1391⟩,⟨(R u109 Z2315 109),Z5723,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3038,Z6534,Z3038,Z3038⟩⟩,⟨⟨Z671,Z4398,(R Z7606 u104 104),Z671⟩,⟨(R u29 Z1510 29),(R (R Z5340 u20 20) u27 27),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2497 49),Z5978,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3339,Z6690,Z3339,Z3339⟩⟩,⟨⟨(R Z959 u20 20),Z4615,Z7825,(R Z959 u20 20)⟩,⟨(R u100 Z1852 100),Z5462,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2626,Z6136,Z2626,Z2626⟩,⟨Z3620,(R Z6963 u104 104),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R Z6972 u88 88),(R u1 Z11 1)⟩,⟨Z970,(R Z4627 u103 103),Z970,Z970⟩,⟨(R u100 Z1860 100),Z5480,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z6146,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨(R u72 Z179 72),Z3856,Z7135,(R u72 Z179 72)⟩,⟨Z1187,Z5110,Z1187,Z1187⟩,⟨(R Z2133 u106 106),(R Z5597 u27 27),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2817,Z6378,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z446 65),Z4219,(R Z7371 u104 104),(R u65 Z446 65)⟩,⟨Z1400,Z5230,Z1400,Z1400⟩,⟨(R u109 Z2320 109),(R Z5730 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3051,Z6542,Z3051,Z3051⟩⟩,⟨⟨(R u80 Z708 80),(R Z4422 u27 27),(R Z7633 u88 88),(R u80 Z708 80)⟩,⟨(R u93 Z1532 93),(R Z5347 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2505 49),Z5988,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3359,Z6750,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3694,Z7002,Z35⟩,⟨Z1029,Z4691,Z1029,Z1029⟩,⟨Z1928,Z5510,Z1928,Z1928⟩,⟨(R u124 (R u100 Z2674 100) 124),Z6193,(R u124 (R u100 Z2674 100) 124),(R u124 (R u100 Z2674 100) 124)⟩⟩,⟨⟨Z267,Z4123,(R Z7203 u88 88),Z267⟩,⟨Z1254,(R (R Z5134 u27 27) u56 56),Z1254,Z1254⟩,⟨Z2189,(R Z5630 u103 103),Z2189,Z2189⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6428,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4258 u20 20),(R Z7506 u88 88),(R (R Z509 u76 76) u106 106)⟩,⟨Z1441,(R (R Z5254 u27 27) u56 56),Z1441,Z1441⟩,⟨(R u45 Z2337 45),Z5805,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6578,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u80 Z757 80),Z4468,(R (R Z7664 u88 88) u104 104),(R u80 Z757 80)⟩,⟨(R u93 Z1583 93),(R (R Z5369 u20 20) u56 56),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2521 113),Z6022,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3458,(R Z6848 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,Z7054,(R u65 Z67 65)⟩,⟨Z1096,Z5058,Z1096,Z1096⟩,⟨Z1969,(R Z5534 u103 103),Z1969,Z1969⟩,⟨(R Z2756 u56 56),Z6228,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z292,Z4155,Z7243,Z292⟩,⟨Z1323,(R Z5167 u103 103),Z1323,Z1323⟩,⟨Z2232,(R (R Z5659 u27 27) u56 56),Z2232,Z2232⟩,⟨(R u42 Z2965 42),(R (R Z6464 u88 88) u104 104),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4296 u20 20),Z7534,(R Z560 u76 76)⟩,⟨(R u29 Z1483 29),(R (R Z5288 u56 56) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),(R (R Z5834 u56 56) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3208 u128 128),(R Z6614 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4507 u27 27),Z7725,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5408 u20 20) u56 56),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),Z6064,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3506,(R Z6893 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,Z7097,(R u1 Z104 1)⟩,⟨(R Z1143 u88 88),(R Z5087 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1999,Z5572,Z1999,Z1999⟩,⟨Z2779,Z6276,Z2779,Z2779⟩⟩,⟨⟨(R u72 Z331 72),Z4185,(R Z7324 u104 104),(R u72 Z331 72)⟩,⟨Z1351,(R Z5195 u20 20),Z1351,Z1351⟩,⟨(R u124 (R u100 Z2276 100) 124),(R Z5697 u27 27),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R (R Z3023 u27 27) u60 60),Z6500,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4351,(R (R Z7570 u88 88) u104 104),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1499 93),(R Z5321 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u64 Z2452 64),Z5938,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3317,Z6662,Z3317,Z3317⟩⟩,⟨⟨Z927,Z4548,(R Z7773 u104 104),Z927⟩,⟨(R Z1786 u36 36),Z5442,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2591 49),Z6102,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3585,Z6948,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R Z6976 u88 88),(R u65 Z21 65)⟩,⟨Z980,(R Z4641 u103 103),Z980,Z980⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5487 u103 103),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u100 Z2660 100),Z6154,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z194,Z3868,(R Z7146 u104 104),Z194⟩,⟨Z1194,Z5116,Z1194,Z1194⟩,⟨(R u42 Z2147 42),Z5603,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2828,(R Z6402 u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u12 Z462 12),Z4231,(R Z7489 u88 88),(R u12 Z462 12)⟩,⟨Z1404,(R Z5235 u27 27),Z1404,Z1404⟩,⟨(R u109 Z2324 109),Z5741,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3086 124),Z6550,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u80 Z712 80),Z4427,(R Z7646 u88 88),(R u80 Z712 80)⟩,⟨(R u93 Z1536 93),(R (R Z5352 u20 20) u27 27),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2509 113),Z5996,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3384,Z6759,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,(R Z7010 u104 104),(R u1 Z39 1)⟩,⟨(R Z1037 u88 88),(R Z4696 u56 56),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1937,(R Z5517 u56 56),Z1937,Z1937⟩,⟨(R u113 Z2708 113),Z6200,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z275 72),Z4134,Z7208,(R u72 Z275 72)⟩,⟨(R u93 Z1286 93),(R Z5140 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2203,Z5641,Z2203,Z2203⟩,⟨(R u49 Z2895 49),Z6436,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4268 u20 20) u27 27),(R Z7510 u88 88),(R u12 Z513 12)⟩,⟨(R u124 Z1448 124),(R Z5260 u103 103),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2358 109),Z5810,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6586,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4480 u27 27),(R Z7674 u88 88),(R u80 Z806 80)⟩,⟨(R u93 Z1593 93),(R (R Z5386 u20 20) u56 56),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2525 49),Z6034,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3464,(R Z6860 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R Z7060 u104 104),(R u65 Z71 65)⟩,⟨Z1109,Z5067,Z1109,Z1109⟩,⟨(R Z1974 u104 104),Z5540,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2764,(R Z6246 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z314,(R Z4160 u103 103),(R Z7249 u104 104),Z314⟩,⟨Z1332,Z5178,Z1332,Z1332⟩,⟨Z2237,(R Z5675 u27 27),Z2237,Z2237⟩,⟨Z2979,(R Z6472 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z564,(R Z4307 u20 20),(R Z7540 u104 104),Z564⟩,⟨(R u93 Z1487 93),(R Z5299 u56 56),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2398 45),Z5856,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3228,(R Z6624 u104 104),Z3228,Z3228⟩⟩,⟨⟨Z883,(R Z4521 u103 103),Z7738,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5414 u20 20) u56 56),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6072 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3540,Z6899,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R (R Z7110 u88 88) u104 104),(R u65 Z118 65)⟩,⟨Z1148,Z5091,Z1148,Z1148⟩,⟨(R (R Z2051 u36 36) u56 56),(R Z5577 u56 56),(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,⟨Z2783,Z6350,Z2783,Z2783⟩⟩,⟨⟨Z343,(R Z4190 u20 20),(R (R Z7335 u88 88) u104 104),Z343⟩,⟨Z1355,(R (R Z5204 u20 20) u56 56),Z1355,Z1355⟩,⟨(R u45 Z2302 45),(R (R Z5703 u27 27) u56 56),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3029 124),Z6510,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z618,(R Z4376 u27 27),(R Z7589 u104 104),Z618⟩,⟨(R u29 Z1503 29),(R Z5326 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z5958,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3325,Z6676,Z3325,Z3325⟩⟩,⟨⟨Z931,(R Z4592 u103 103),Z7789,Z931⟩,⟨Z1791,(R Z5452 u27 27),Z1791,Z1791⟩,⟨(R u113 Z2605 113),Z6118,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3595,Z6952,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,(R Z6984 u104 104),(R u65 Z25 65)⟩,⟨Z986,(R Z4648 u103 103),Z986,Z986⟩,⟨Z1871,Z5498,Z1871,Z1871⟩,⟨(R u124 Z2665 124),Z6172,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3876,Z7152,(R u65 Z226 65)⟩,⟨(R Z1198 u88 88),(R Z5123 u56 56),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u42 Z2154 42),Z5619,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z2836 u103 103),Z6412,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),(R Z4239 u56 56),Z7494,(R u42 (R u12 Z472 12) 42)⟩,⟨Z1409,Z5242,Z1409,Z1409⟩,⟨Z2329,Z5746,Z2329,Z2329⟩,⟨(R u124 Z3093 124),Z6558,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z741,Z4447,(R (R Z7652 u88 88) u104 104),Z741⟩,⟨(R u29 Z1556 29),(R (R Z5358 u20 20) u27 27),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),Z6006,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3433,(R Z6794 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,Z7022,(R u1 Z43 1)⟩,⟨(R u29 Z1044 29),(R Z4715 u56 56),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1945,(R Z5523 u27 27),Z1945,Z1945⟩,⟨(R u113 Z2720 113),Z6208,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z283,Z4139,Z7221,Z283⟩,⟨(R u93 Z1299 93),Z5146,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2211,Z5646,Z2211,Z2211⟩,⟨(R u113 Z2928 113),Z6444,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z550,(R Z4280 u20 20),Z7522,Z550⟩,⟨(R u124 Z1457 124),Z5266,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2365 109),(R Z5823 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6594,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4491 u27 27),Z7691,(R u80 (R u72 Z818 72) 80)⟩,⟨Z1606,(R (R Z5392 u20 20) u103 103),Z1606,Z1606⟩,⟨(R u49 Z2529 49),Z6046,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3489,Z6884,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,Z7085,(R u1 Z90 1)⟩,⟨Z1119,Z5072,Z1119,Z1119⟩,⟨Z1981,Z5554,Z1981,Z1981⟩,⟨Z2771,Z6260,Z2771,Z2771⟩⟩,⟨⟨Z320,Z4170,Z7272,Z320⟩,⟨Z1341,(R Z5183 u56 56),Z1341,Z1341⟩,⟨Z2241,(R (R Z5681 u27 27) u103 103),Z2241,Z2241⟩,⟨Z2990,(R Z6480 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z573 12),Z4314,(R Z7544 u104 104),(R u12 Z573 12)⟩,⟨(R u93 Z1491 93),Z5305,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2420 109),(R Z5864 u56 56),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3259 u128 128),Z6636,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z908,Z4531,(R Z7744 u104 104),Z908⟩,⟨(R u42 Z1730 42),Z5422,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u49 Z2577 49),Z6080,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3547,(R Z6905 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R Z7120 u104 104),(R u65 Z128 65)⟩,⟨Z1167,Z5097,Z1167,Z1167⟩,⟨(R (R (R Z2056 u8 8) u36 36) u56 56),(R Z5583 u56 56),(R (R (R Z2056 u8 8) u36 36) u56 56),(R (R (R Z2056 u8 8) u36 36) u56 56)⟩,⟨Z2787,Z6362,Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4199,Z7344,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1359,(R Z5210 u27 27),Z1359,Z1359⟩,⟨(R u45 Z2312 45),Z5719,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3033 124),Z6518,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4388,(R Z7597 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5335 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2493 49),Z5966,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3333,Z6682,Z3333,Z3333⟩⟩,⟨⟨Z936,Z4604,(R Z7806 u104 104),Z936⟩,⟨(R u100 Z1846 100),Z5458,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2615 113),Z6130,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3615,Z6960,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3684,(R Z6993 u104 104),(R u65 Z30 65)⟩,⟨Z1019,Z4686,Z1019,Z1019⟩,⟨(R u109 Z1917 109),(R Z5504 u56 56),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u100 Z2670 100),(R Z6186 u88 88),(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨Z247,Z3881,Z7178,Z247⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z5129 u27 27),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u42 Z2159 42),Z5624,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z2867,(R Z6420 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z502,Z4251,(R Z7502 u88 88),Z502⟩,⟨Z1413,(R Z5247 u27 27),Z1413,Z1413⟩,⟨(R u45 Z2333 45),(R (R Z5792 u56 56) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6570 u104 104),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4463,(R Z7658 u88 88),(R Z748 u16 16)⟩,⟨(R u29 Z1569 29),(R Z5364 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2517 113),Z6014,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3452,(R Z6831 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,Z7042,(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),(R Z4720 u56 56),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1957,(R (R Z5528 u27 27) u56 56),Z1957,Z1957⟩,⟨Z2742,Z6216,Z2742,Z2742⟩⟩,⟨⟨(R u72 Z288 72),Z4146,(R Z7233 u88 88),(R u72 Z288 72)⟩,⟨Z1310,(R Z5161 u56 56),Z1310,Z1310⟩,⟨Z2224,(R Z5654 u27 27),Z2224,Z2224⟩,⟨Z2946,(R Z6456 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z556,(R Z4290 u20 20),Z7529,Z556⟩,⟨(R u29 Z1473 29),(R Z5281 u56 56),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2384 45),(R (R Z5828 u56 56) u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3183,(R Z6606 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4498 u27 27) u56 56),(R Z7705 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1644 80),(R Z5403 u20 20),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2549 113),(R Z6056 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3498,(R Z6889 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,Z7089,(R u1 Z100 1)⟩,⟨Z1139,(R Z5079 u20 20),Z1139,Z1139⟩,⟨Z1987,(R Z5561 u103 103),Z1987,Z1987⟩,⟨Z2775,Z6267,Z2775,Z2775⟩⟩,⟨⟨(R Z324 u8 8),(R Z4176 u56 56),Z7310,(R Z324 u8 8)⟩,⟨Z1347,(R Z5189 u56 56),Z1347,Z1347⟩,⟨(R u12 Z2249 12),(R (R Z5686 u27 27) u103 103),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3016,(R Z6488 u88 88),Z3016,Z3016⟩⟩,⟨⟨(R u12 Z580 12),Z4334,Z7554,(R u12 Z580 12)⟩,⟨(R u93 Z1495 93),Z5312,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,Z5875,Z2435,Z2435⟩,⟨(R u64 Z3267 64),Z6654,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z923,(R Z4539 u56 56),Z7755,Z923⟩,⟨(R Z1763 u106 106),Z5434,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2587 49),Z6088,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3563,Z6918,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3850,Z7130,Z141⟩,⟨Z1172,(R Z5103 u27 27),Z1172,Z1172⟩,⟨(R u45 Z2096 45),(R (R Z5590 u27 27) u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2807,Z6368,Z2807,Z2807⟩⟩,⟨⟨(R u1 Z408 1),(R Z4208 u27 27),Z7353,(R u1 Z408 1)⟩,⟨Z1392,(R Z5218 u56 56),Z1392,Z1392⟩,⟨(R u109 Z2316 109),Z5724,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3041,Z6535,Z3041,Z3041⟩⟩,⟨⟨(R Z693 u16 16),Z4403,(R Z7608 u104 104),(R Z693 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5341 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2498 49),Z5980,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3351,Z6694,Z3351,Z3351⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),Z4616,Z7835,(R (R Z960 u20 20) u27 27)⟩,⟨(R u100 Z1853 100),Z5463,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2628,(R Z6138 u104 104),Z2628,Z2628⟩,⟨Z3632,Z6965,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39909 ok39909)
